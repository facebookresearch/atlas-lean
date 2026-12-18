/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientationCircularReduction
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A machine for the INDEPENDENT-SET to circular-genome OOS reduction

One `TM2` component machine computing `CircularReduction.reduceCircOOS` on raw bits, and the
polynomial-time computability of that map (`CircularReduction.isPolyTime_reduceCircOOS`).

The input `x` lies on stack `X` as `Sym.bit`s, and the output is built on the copy `un O` of the
output stack of the unary-to-binary conversion `PolynomialEncoding.UnaryNat`, which reads top first.
Writing `T(a, b, c₁, c₂)` for the canonical encoding of the code `(a, b, c₁, c₂)` and `E` for that
of a weighted code, the machine:

1. reads `k` and `n` in unary onto the counters `Kc` (two units per unit of `k`) and `N`; if the
   input ends inside them it halts with `un O` empty;
2. walks the pair bits row by row, the row `i` (counter `I`) having `n - 1 - i` bits (counter
   `R`, with `j = i + R`), and for each true bit writes the self-delimiting frames of the three
   weighted codes of the edge `(i, j)`, reversed, onto the accumulator `ZR`, and adds `2` to `Kc`;
   it halts with `un O` empty if the input runs out early or has bits left over;
3. writes the frames of the vertex codes onto `ZR` and those of the codes of the circular genome,
   the points `(i, i + 1)` for `i < n + 2` and then `(0, n + 2)`, onto the accumulator `ZA`;
4. writes the binary representation of `Kc` on `un O` and prepends the frames of the contents of
   `ZR` and of `ZA`.

A weighted code `((a, b, c₁, c₂), w)` is built on `un O`: the constant tail
`delimit (encodeNat c₁) ++ encodeNat c₂`, then the frames of `b` and `a`, each written by an
embedded copy of `UnaryNat.prog true` or, for a scaffold `0`, as a constant; its frame goes,
reversed, onto the scratch stack `D`; the constant weight `w` is written; `D` is moved back onto
`un O`, which then holds the encoding of the weighted code; and its frame goes, reversed, onto
`ZR`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation.CircularMachine

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
  MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.SatVerifier
  Cslib.Complexity.PolynomialEncoding Cslib.CookLevin

/-! ### The machine -/

/-- **Stacks.** The input `X`; the counters `Kc` (the bound), `N` (the number of vertices), `Rows`
(rows left), `R` (bits left in the row), `I` (the current row, vertex or point), `Vl` (vertices
left), `Gl` (points left) and the scratch counter `Tmp`; the accumulators `ZR` and `ZA` and the
scratch stacks `D` and `W`; and, for every stack `k` of the SUBSET-SUM emitter, the copy `un k`
on which the embedded unary-to-binary conversions run. -/
inductive K | X | Kc | N | Rows | R | I | Vl | Gl | Tmp | ZR | ZA | D | W | un (k : EmitSS.K)
  deriving DecidableEq, Fintype

/-- **Stack alphabets.** The accumulators and scratch stacks hold booleans, the copy `un k` has
the alphabet of `k`, and every other stack holds token symbols. -/
@[reducible] def Γ : K → Type
  | .ZR | .ZA | .D | .W => Bool
  | .un k => EmitSS.Γ k
  | _ => Sym

/-- **Edge variants.** The three weighted codes of an edge `(i, j)`: `(→(i + 1), ←(j + 1))`,
`(→0, →(i + 1))` and `(→0, →(j + 1))`. -/
inductive Var | v0 | v1 | v2
  deriving DecidableEq

/-- The edge variants, listed. -/
instance Var.instFintype : Fintype Var where
  elems := ⟨↑[Var.v0, .v1, .v2], by decide⟩
  complete := fun x => by cases x <;> decide

/-- The orientation codes of an edge variant. -/
def Var.codes : Var → ℕ × ℕ
  | .v0 => (1, 2)
  | .v1 => (1, 1)
  | .v2 => (1, 1)

/-- Whether the second scaffold of an edge variant is that of the second vertex `j = i + R`
(otherwise it is that of the first vertex `i`). -/
def Var.useR : Var → Bool
  | .v0 => true
  | .v1 => false
  | .v2 => true

/-- Whether the first scaffold of an edge variant is the reference `0` (otherwise it is that of
the first vertex `i`). -/
def Var.fstZero : Var → Bool
  | .v0 => false
  | .v1 => true
  | .v2 => true

/-- The second scaffold of the code of an edge variant for the counters `i` and `r`. -/
def Var.sec (e : Var) (i r : ℕ) : ℕ := bif e.useR then i + r + 1 else i + 1

/-- The first scaffold of the code of an edge variant for the counter `i`. -/
def Var.fst (e : Var) (i : ℕ) : ℕ := bif e.fstZero then 0 else i + 1

theorem Var.sec_le (e : Var) (i r : ℕ) : e.sec i r ≤ i + r + 1 := by
  cases e <;> simp [Var.sec, Var.useR]

theorem Var.fst_le (e : Var) (i : ℕ) : e.fst i ≤ i + 1 := by
  cases e <;> simp [Var.fst, Var.fstZero]

/-- **Contexts of the embedded conversions.** The second and first scaffolds of an edge variant;
the second scaffold of a vertex code; the second and first scaffolds of a point; the second
scaffold of the closing point; and the bound. -/
inductive Ctx | j (e : Var) | i (e : Var) | v | g1 | g0 | gc | k
  deriving DecidableEq

/-- The contexts, listed. -/
instance Ctx.instFintype : Fintype Ctx where
  elems := ⟨↑[Ctx.j .v0, .j .v1, .j .v2, .i .v0, .i .v1, .i .v2, .v, .g1, .g0, .gc, .k],
    by decide⟩
  complete := fun x => by
    rcases x with e | e | _ | _ | _ | _ | _ <;> (try cases e) <;> decide

/-- Whether the conversion of a context writes a framed number. -/
def Ctx.framed : Ctx → Bool
  | .k => false
  | _ => true

/-- **Labels.** -/
inductive Lab
  | rdK | rdN | s0 | s1 | rh | rc0 | rc1 | bl | rb | dR | re | se
  | e0 (e : Var) | e1 (e : Var) | e2 (e : Var) | e3 (e : Var) | e4 (e : Var) | e5 (e : Var)
  | e6 (e : Var) | e7 (e : Var) | e8 (e : Var) | e9 (e : Var) | e10 (e : Var) | e11 (e : Var)
  | e12 (e : Var)
  | k0 | k1
  | vi0 | vi1 | vi2 | vh | vt0 | vt1 | vt2 | vt3 | vt4 | vt5 | vt6 | vt7 | vt8 | vt9
  | gi0 | gi1 | gi2 | gi3 | gi4 | gh | g0 | g1 | g2 | g3 | g4 | g5 | g6 | g7
  | gc0 | gc1 | gc2 | gc3 | gc4
  | fin0 | fin1 | fin2 | fin3 | fin4 | fin5 | fin6
  | bin (c : Ctx) (l : UnaryNat.Lab)
  | done
  deriving DecidableEq

/-- **Enumeration of the labels.** The labels outside the edge routine and the conversions are
numbered by `Fin 55`, the labels of the edge routine by a step and an edge variant, and the labels
of the conversions by a context and a label of the unary-to-binary conversion. -/
def labEquiv : Lab ≃ Fin 55 ⊕ (Fin 13 × Var) ⊕ (Ctx × UnaryNat.Lab) where
  toFun
    | .rdK => .inl 0
    | .rdN => .inl 1
    | .s0 => .inl 2
    | .s1 => .inl 3
    | .rh => .inl 4
    | .rc0 => .inl 5
    | .rc1 => .inl 6
    | .bl => .inl 7
    | .rb => .inl 8
    | .dR => .inl 9
    | .re => .inl 10
    | .se => .inl 11
    | .k0 => .inl 12
    | .k1 => .inl 13
    | .vi0 => .inl 14
    | .vi1 => .inl 15
    | .vi2 => .inl 16
    | .vh => .inl 17
    | .vt0 => .inl 18
    | .vt1 => .inl 19
    | .vt2 => .inl 20
    | .vt3 => .inl 21
    | .vt4 => .inl 22
    | .vt5 => .inl 23
    | .vt6 => .inl 24
    | .vt7 => .inl 25
    | .vt8 => .inl 26
    | .vt9 => .inl 27
    | .gi0 => .inl 28
    | .gi1 => .inl 29
    | .gi2 => .inl 30
    | .gi3 => .inl 31
    | .gi4 => .inl 32
    | .gh => .inl 33
    | .g0 => .inl 34
    | .g1 => .inl 35
    | .g2 => .inl 36
    | .g3 => .inl 37
    | .g4 => .inl 38
    | .g5 => .inl 39
    | .g6 => .inl 40
    | .g7 => .inl 41
    | .gc0 => .inl 42
    | .gc1 => .inl 43
    | .gc2 => .inl 44
    | .gc3 => .inl 45
    | .gc4 => .inl 46
    | .fin0 => .inl 47
    | .fin1 => .inl 48
    | .fin2 => .inl 49
    | .fin3 => .inl 50
    | .fin4 => .inl 51
    | .fin5 => .inl 52
    | .fin6 => .inl 53
    | .done => .inl 54
    | .e0 e => .inr (.inl (0, e))
    | .e1 e => .inr (.inl (1, e))
    | .e2 e => .inr (.inl (2, e))
    | .e3 e => .inr (.inl (3, e))
    | .e4 e => .inr (.inl (4, e))
    | .e5 e => .inr (.inl (5, e))
    | .e6 e => .inr (.inl (6, e))
    | .e7 e => .inr (.inl (7, e))
    | .e8 e => .inr (.inl (8, e))
    | .e9 e => .inr (.inl (9, e))
    | .e10 e => .inr (.inl (10, e))
    | .e11 e => .inr (.inl (11, e))
    | .e12 e => .inr (.inl (12, e))
    | .bin c l => .inr (.inr (c, l))
  invFun
    | .inl i => match i.val with
      | 0 => .rdK
      | 1 => .rdN
      | 2 => .s0
      | 3 => .s1
      | 4 => .rh
      | 5 => .rc0
      | 6 => .rc1
      | 7 => .bl
      | 8 => .rb
      | 9 => .dR
      | 10 => .re
      | 11 => .se
      | 12 => .k0
      | 13 => .k1
      | 14 => .vi0
      | 15 => .vi1
      | 16 => .vi2
      | 17 => .vh
      | 18 => .vt0
      | 19 => .vt1
      | 20 => .vt2
      | 21 => .vt3
      | 22 => .vt4
      | 23 => .vt5
      | 24 => .vt6
      | 25 => .vt7
      | 26 => .vt8
      | 27 => .vt9
      | 28 => .gi0
      | 29 => .gi1
      | 30 => .gi2
      | 31 => .gi3
      | 32 => .gi4
      | 33 => .gh
      | 34 => .g0
      | 35 => .g1
      | 36 => .g2
      | 37 => .g3
      | 38 => .g4
      | 39 => .g5
      | 40 => .g6
      | 41 => .g7
      | 42 => .gc0
      | 43 => .gc1
      | 44 => .gc2
      | 45 => .gc3
      | 46 => .gc4
      | 47 => .fin0
      | 48 => .fin1
      | 49 => .fin2
      | 50 => .fin3
      | 51 => .fin4
      | 52 => .fin5
      | 53 => .fin6
      | _ => .done
    | .inr (.inl (j, e)) => match j.val with
      | 0 => .e0 e
      | 1 => .e1 e
      | 2 => .e2 e
      | 3 => .e3 e
      | 4 => .e4 e
      | 5 => .e5 e
      | 6 => .e6 e
      | 7 => .e7 e
      | 8 => .e8 e
      | 9 => .e9 e
      | 10 => .e10 e
      | 11 => .e11 e
      | _ => .e12 e
    | .inr (.inr (c, l)) => .bin c l
  left_inv l := by
    cases l <;> rfl
  right_inv l := by
    rcases l with i | ⟨j, e⟩ | ⟨c, l⟩
    · revert i
      decide
    · revert j e
      decide
    · rfl

/-- The labels, listed through `labEquiv`. -/
instance Lab.instFintype : Fintype Lab := Fintype.ofEquiv _ labEquiv.symm

/-- The next edge variant, or the update of the bound after the last one. -/
def Var.next : Var → Lab
  | .v0 => .e0 .v1
  | .v1 => .e0 .v2
  | .v2 => .k0

/-- Where an embedded conversion continues when it halts. -/
def Ctx.cont : Ctx → Lab
  | .j e => .e6 e
  | .i e => .e9 e
  | .v => .vt4
  | .g1 => .g4
  | .g0 => .g6
  | .gc => .gc3
  | .k => .fin1

/-- The label map of the conversion of a context. -/
def binLabel (c : Ctx) : UnaryNat.Lab → Lab
  | .done => c.cont
  | l => .bin c l

/-- The stack embedding of the conversions into the copies `un k`. -/
def unEmb : SEmb EmitSS.Γ Γ := ⟨K.un, fun _ _ h => K.un.inj h, fun _ => Equiv.refl _⟩

/-- The constant tail `delimit (encodeNat c₁) ++ encodeNat c₂` of the tuple of a code. -/
def tail (c : ℕ × ℕ) : List Bool := delimit (encodeNat c.1) ++ encodeNat c.2

/-- Reading a unary number onto the counter `c`: halt (with no output) at the end of the input. -/
def readU (c : K) (u : Γ c) (self next : Lab) : TM2.Stmt Γ Lab Bool :=
  .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .done) <|
    .pop .X (fun _ o => EmitSS.isT o) <| .branch id
      (.push c (fun _ => u) (.goto fun _ => self)) (.goto fun _ => next)

/-- Reading a unary number onto the counter `c` with two units per unit read: halt (with no
output) at the end of the input. -/
def readU2 (c : K) (u : Γ c) (self next : Lab) : TM2.Stmt Γ Lab Bool :=
  .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .done) <|
    .pop .X (fun _ o => EmitSS.isT o) <| .branch id
      (.push c (fun _ => u) (.push c (fun _ => u) (.goto fun _ => self))) (.goto fun _ => next)

/-- **The machine.** -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .rdK => readU2 .Kc EmitSS.U .rdK .rdN
  | .rdN => readU .N EmitSS.U .rdN .s0
  | .s0 => xfer .N [⟨.Rows, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] .s0 .s1
  | .s1 => xfer .Tmp [⟨.N, EmitSS.U⟩] .s1 .rh
  | .rh => decr .Rows .se .rc0
  | .rc0 => xfer .Rows [⟨.R, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] .rc0 .rc1
  | .rc1 => xfer .Tmp [⟨.Rows, EmitSS.U⟩] .rc1 .bl
  | .bl => .peek .R (fun _ o => o.isNone) <| .branch id (.goto fun _ => .re)
      (.goto fun _ => .rb)
  | .rb => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .done) <|
      .pop .X (fun _ o => EmitSS.isT o) <| .branch id (.goto fun _ => .e0 .v0)
        (.goto fun _ => .dR)
  | .dR => decr .R .bl .bl
  | .re => incr .I EmitSS.U .rh
  | .se => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .vi0)
      (.goto fun _ => .done)
  | .e0 e => emitR (.un .O) (tail e.codes) (.e1 e)
  | .e1 e => xfer .I [⟨.un .A, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] (.e1 e) (.e2 e)
  | .e2 e => xfer .Tmp [⟨.I, EmitSS.U⟩] (.e2 e) (.e3 e)
  | .e3 e => bif e.useR then xfer .R [⟨.un .A, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] (.e3 e) (.e4 e)
      else .goto fun _ => .e5 e
  | .e4 e => xfer .Tmp [⟨.R, EmitSS.U⟩] (.e4 e) (.e5 e)
  | .e5 e => incr (.un .A) EmitSS.U (.bin (.j e) (.emit .hv))
  | .e6 e => bif e.fstZero then emitR (.un .O) (delimit (encodeNat 0)) (.e9 e)
      else xfer .I [⟨.un .A, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] (.e6 e) (.e7 e)
  | .e7 e => xfer .Tmp [⟨.I, EmitSS.U⟩] (.e7 e) (.e8 e)
  | .e8 e => incr (.un .A) EmitSS.U (.bin (.i e) (.emit .hv))
  | .e9 e => emitFrame (.un .O) .D some id (.e9 e) (.e10 e)
  | .e10 e => emitR (.un .O) (encodeNat 1) (.e11 e)
  | .e11 e => moveB .D (.un .O) some id (.e11 e) (.e12 e)
  | .e12 e => emitFrame (.un .O) .ZR some id (.e12 e) e.next
  | .k0 => incr .Kc EmitSS.U .k1
  | .k1 => incr .Kc EmitSS.U .dR
  | .vi0 => xfer .I [] .vi0 .vi1
  | .vi1 => xfer .N [⟨.Vl, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] .vi1 .vi2
  | .vi2 => xfer .Tmp [⟨.N, EmitSS.U⟩] .vi2 .vh
  | .vh => decr .Vl .gi0 .vt0
  | .vt0 => emitR (.un .O) (tail (1, 2)) .vt1
  | .vt1 => xfer .I [⟨.un .A, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] .vt1 .vt2
  | .vt2 => xfer .Tmp [⟨.I, EmitSS.U⟩] .vt2 .vt3
  | .vt3 => incr (.un .A) EmitSS.U (.bin .v (.emit .hv))
  | .vt4 => emitR (.un .O) (delimit (encodeNat 0)) .vt5
  | .vt5 => emitFrame (.un .O) .D some id .vt5 .vt6
  | .vt6 => emitR (.un .O) (encodeNat 2) .vt7
  | .vt7 => moveB .D (.un .O) some id .vt7 .vt8
  | .vt8 => emitFrame (.un .O) .ZR some id .vt8 .vt9
  | .vt9 => incr .I EmitSS.U .vh
  | .gi0 => xfer .I [] .gi0 .gi1
  | .gi1 => xfer .N [⟨.Gl, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] .gi1 .gi2
  | .gi2 => xfer .Tmp [⟨.N, EmitSS.U⟩] .gi2 .gi3
  | .gi3 => incr .Gl EmitSS.U .gi4
  | .gi4 => incr .Gl EmitSS.U .gh
  | .gh => decr .Gl .gc0 .g0
  | .g0 => emitR (.un .O) (tail (0, 0)) .g1
  | .g1 => xfer .I [⟨.un .A, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] .g1 .g2
  | .g2 => xfer .Tmp [⟨.I, EmitSS.U⟩] .g2 .g3
  | .g3 => incr (.un .A) EmitSS.U (.bin .g1 (.emit .hv))
  | .g4 => xfer .I [⟨.un .A, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] .g4 .g5
  | .g5 => xfer .Tmp [⟨.I, EmitSS.U⟩] .g5 (.bin .g0 (.emit .hv))
  | .g6 => emitFrame (.un .O) .ZA some id .g6 .g7
  | .g7 => incr .I EmitSS.U .gh
  | .gc0 => emitR (.un .O) (tail (0, 0)) .gc1
  | .gc1 => xfer .I [⟨.un .A, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] .gc1 .gc2
  | .gc2 => xfer .Tmp [⟨.I, EmitSS.U⟩] .gc2 (.bin .gc (.emit .hv))
  | .gc3 => emitR (.un .O) (delimit (encodeNat 0)) .gc4
  | .gc4 => emitFrame (.un .O) .ZA some id .gc4 .fin0
  | .fin0 => xfer .Kc [⟨.un .A, EmitSS.U⟩] .fin0 (.bin .k (.emit .hv))
  | .fin1 => moveB .ZR .W some id .fin1 .fin2
  | .fin2 => emitFrame .W .D some id .fin2 .fin3
  | .fin3 => moveB .D (.un .O) some id .fin3 .fin4
  | .fin4 => moveB .ZA .W some id .fin4 .fin5
  | .fin5 => emitFrame .W .D some id .fin5 .fin6
  | .fin6 => moveB .D (.un .O) some id .fin6 .done
  | .bin c l => mapS unEmb (binLabel c) (UnaryNat.prog c.framed l)
  | .done => .halt

/-- The start label. -/
def start : Lab := .rdK

theorem embeds_bin (c : Ctx) : Embeds unEmb (binLabel c) (UnaryNat.prog c.framed) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Embedded conversions -/

/-- The embedding map is the identity on embedded stacks. -/
theorem unEmb_map (k : EmitSS.K) (l : List (EmitSS.Γ k)) : l.map (unEmb.ι k) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : (unEmb.ι k) x = x := rfl
    exact (List.map_cons ..).trans (congrArg₂ (· :: ·) h ih)

theorem agree_un (S : ∀ k, List (Γ k)) : Agree unEmb (fun k => S (.un k)) S := by
  intro k
  exact (unEmb_map k (S (.un k))).symm

/- **A framed conversion.** From `.bin c (.emit .hv)` with `n` counter units on `un A`, the
conversion of a framing context prepends the frame of the binary representation of `n` to
`un O`, empties `un A`, `un H` and `un T`, and leaves every other stack unchanged. -/
theorem conv_framed (c : Ctx) (hc : c.framed = true) (n : ℕ) (out : List Bool) (v : Bool)
    (St : ∀ k, List (Γ k)) (hA : St (.un .A) = cnt EmitSS.U n) (hH : St (.un .H) = [])
    (hT : St (.un .T) = []) (hO : St (.un .O) = out) :
    ∃ v' S', RunLe prog (708 * n + 304) ⟨some (.bin c (.emit .hv)), v, St⟩
        ⟨some c.cont, v', S'⟩ ∧
      S' (.un .O) = delimit (encodeNat n) ++ out ∧ S' (.un .A) = [] ∧ S' (.un .H) = [] ∧
      S' (.un .T) = [] ∧
      ∀ j, j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .un .O → S' j = St j := by
  obtain ⟨U, hrun, hUO, hUA, hUH, hUT, hUf⟩ :=
    UnaryNat.run_framed n out v (fun k => St (.un k)) hA hH hT hO
  have hemb := embeds_bin c
  rw [hc] at hemb
  obtain ⟨T', hrunE, hAgree, hFrame⟩ := runLe_embed _ hemb hrun (agree_un St)
  have hT' : ∀ k, T' (.un k) = U k := fun k => (hAgree k).trans (unEmb_map k (U k))
  refine ⟨false, T', hrunE, (hT' .O).trans hUO, (hT' .A).trans hUA, (hT' .H).trans hUH,
    (hT' .T).trans hUT, ?_⟩
  intro j hjA hjH hjT hjO
  cases j
  case un k =>
    exact (hT' k).trans (hUf k (fun h => hjA (congrArg K.un h)) (fun h => hjH (congrArg K.un h))
      (fun h => hjT (congrArg K.un h)) (fun h => hjO (congrArg K.un h)))
  all_goals exact hFrame _ fun k => by simp [unEmb]

/- **A raw conversion.** From `.bin c (.emit .hv)` with `n` counter units on `un A` and `un X`
empty, the conversion of a non-framing context prepends the binary representation of `n` to
`un O`, empties `un A`, `un H`, `un T` and `un X`, and leaves every other stack unchanged. -/
theorem conv_raw (c : Ctx) (hc : c.framed = false) (n : ℕ) (out : List Bool) (v : Bool)
    (St : ∀ k, List (Γ k)) (hA : St (.un .A) = cnt EmitSS.U n) (hH : St (.un .H) = [])
    (hT : St (.un .T) = []) (hO : St (.un .O) = out) (hX : St (.un .X) = []) :
    ∃ v' S', RunLe prog (710 * n + 306) ⟨some (.bin c (.emit .hv)), v, St⟩
        ⟨some c.cont, v', S'⟩ ∧
      S' (.un .O) = encodeNat n ++ out ∧ S' (.un .A) = [] ∧ S' (.un .H) = [] ∧
      S' (.un .T) = [] ∧ S' (.un .X) = [] ∧
      ∀ j, j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .un .O → j ≠ .un .X → S' j = St j := by
  obtain ⟨w, U, hrun, hUO, hUA, hUH, hUT, hUX, hUf⟩ :=
    UnaryNat.run_raw n out v (fun k => St (.un k)) hA hH hT hO hX
  have hemb := embeds_bin c
  rw [hc] at hemb
  obtain ⟨T', hrunE, hAgree, hFrame⟩ := runLe_embed _ hemb hrun (agree_un St)
  have hT' : ∀ k, T' (.un k) = U k := fun k => (hAgree k).trans (unEmb_map k (U k))
  refine ⟨w, T', hrunE, (hT' .O).trans hUO, (hT' .A).trans hUA, (hT' .H).trans hUH,
    (hT' .T).trans hUT, (hT' .X).trans hUX, ?_⟩
  intro j hjA hjH hjT hjO hjX
  cases j
  case un k =>
    exact (hT' k).trans (hUf k (fun h => hjA (congrArg K.un h)) (fun h => hjH (congrArg K.un h))
      (fun h => hjT (congrArg K.un h)) (fun h => hjO (congrArg K.un h))
      (fun h => hjX (congrArg K.un h)))
  all_goals exact hFrame _ fun k => by simp [unEmb]

/-! ### Small steps -/

/- **Copying a counter into `un A`.** -/
theorem copyA_run {a : K} {l₁ l₂ next : Lab} (ua : Γ a)
    (h₁ : prog l₁ = xfer a [⟨.un .A, EmitSS.U⟩, ⟨.Tmp, EmitSS.U⟩] l₁ l₂)
    (h₂ : prog l₂ = xfer .Tmp [⟨a, ua⟩] l₂ next) (haA : a ≠ .un .A) (haT : a ≠ .Tmp)
    (m p : ℕ) (v : Bool) (S : ∀ k, List (Γ k)) (ha : S a = cnt ua m)
    (hA : S (.un .A) = cnt EmitSS.U p) (hT : S .Tmp = []) :
    Run prog (2 * m + 2) ⟨some l₁, v, S⟩
      ⟨some next, false, update S (.un .A) (cnt EmitSS.U (m + p))⟩ :=
  copy_run (uc := EmitSS.U) (ut := EmitSS.U) h₁ h₂ haA haT (by decide) m p v S ha hA hT

/-! ### Writing one weighted code -/

/-- The canonical encoding of a weighted code. -/
theorem bitEncode_wcode (a b c₁ c₂ w : ℕ) :
    bitEncode (((a, b, c₁, c₂), w) : (ℕ × ℕ × ℕ × ℕ) × ℕ) =
      delimit (delimit (encodeNat a) ++ (delimit (encodeNat b) ++ tail (c₁, c₂))) ++
        encodeNat w := rfl

theorem length_tail (c : ℕ × ℕ) : (tail c).length = 2 * (encodeNat c.1).length + 1 +
    (encodeNat c.2).length := by
  simp [tail]


/-- A `goto` statement moves to its label in one step. -/
theorem goto_run {l l' : Lab} (h : prog l = .goto fun _ => l') (v : Bool) (S : ∀ k, List (Γ k)) :
    Run prog 1 ⟨some l, v, S⟩ ⟨some l', v, S⟩ :=
  Run.single (by simp [h, TM2.stepAux])

/- **The second scaffold of an edge code.** From `.e0 e` with the counters `i` and `r` on `I`
and `R` and clean scratch stacks, the machine writes the tail of the code of the variant `e`
and, before it, the frame of its second scaffold on `un O`, and goes to `.e6 e`. -/
theorem sec_run (e : Var) (i r : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hO : S (.un .O) = []) (hA : S (.un .A) = []) (hH : S (.un .H) = []) (hT : S (.un .T) = [])
    (hTmp : S .Tmp = []) (hI : S .I = cnt EmitSS.U i) (hR : S .R = cnt EmitSS.U r) :
    ∃ v' S', RunLe prog (720 * (i + r) + 1100) ⟨some (.e0 e), v, S⟩ ⟨some (.e6 e), v', S'⟩ ∧
      S' (.un .O) = delimit (encodeNat (e.sec i r)) ++ tail e.codes ∧ S' (.un .A) = [] ∧
      S' (.un .H) = [] ∧ S' (.un .T) = [] ∧
      ∀ j, j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → S' j = S j := by
  have r₀ := emitR_run (M := prog) (self := .e0 e) (next := .e1 e) (k := .un .O)
    (ys := tail e.codes) rfl v S
  set S₀ := update S (.un .O) (tail e.codes ++ S (.un .O)) with hS₀
  have r₁ := copyA_run (a := .I) (l₁ := .e1 e) (l₂ := .e2 e) (next := .e3 e) EmitSS.U rfl rfl
    (by decide) (by decide) i 0 v S₀ (by simp [hS₀, hI]) (by simp [hS₀, hA])
    (by simp [hS₀, hTmp])
  set S₁ := update S₀ (.un .A) (cnt EmitSS.U (i + 0)) with hS₁
  -- the counter of the second scaffold, less one, on `un A`
  obtain ⟨a, B₂, S₂, r₂, ha, hB₂, hA₂, hf₂⟩ : ∃ a B₂ S₂,
      RunLe prog B₂ ⟨some (.e3 e), false, S₁⟩ ⟨some (.e5 e), false, S₂⟩ ∧ a + 1 = e.sec i r ∧
        B₂ ≤ 2 * r + 2 ∧ S₂ (.un .A) = cnt EmitSS.U a ∧ ∀ j, j ≠ .un .A → S₂ j = S₁ j := by
    cases hu : e.useR with
    | true =>
      have r₂ := copyA_run (a := .R) (l₁ := .e3 e) (l₂ := .e4 e) (next := .e5 e) EmitSS.U
        (by simp [prog, hu]) rfl (by decide) (by decide) r (i + 0) false S₁
        (by simp [hS₁, hS₀, hR]) (by simp [hS₁]) (by simp [hS₁, hS₀, hTmp])
      refine ⟨r + (i + 0), _, _, r₂.le le_rfl, by simp [Var.sec, hu]; omega, le_rfl, by simp,
        fun j hj => by simp [Function.update_of_ne hj]⟩
    | false =>
      refine ⟨i + 0, 1, S₁, (goto_run (by simp [prog, hu]) false S₁).le le_rfl,
        by simp [Var.sec, hu], by omega, by simp [hS₁], fun _ _ => rfl⟩
  have r₃ := incr_run_cnt (M := prog) (self := .e5 e) (next := .bin (.j e) (.emit .hv))
    (k := .un .A) (u := EmitSS.U) rfl false (S := S₂) (n := a) hA₂
  set S₃ := update S₂ (.un .A) (cnt EmitSS.U (a + 1)) with hS₃
  have h3S : ∀ j, j ≠ .un .A → S₃ j = S₀ j := by
    intro j hj
    rw [hS₃, Function.update_of_ne hj, hf₂ j hj, hS₁, Function.update_of_ne hj]
  obtain ⟨v₄, S₄, r₄, hO₄, hA₄, hH₄, hT₄, hf₄⟩ := conv_framed (.j e) rfl (a + 1) (tail e.codes)
    false S₃ (by simp [hS₃]) (by rw [h3S _ (by decide)]; simp [hS₀, hH])
    (by rw [h3S _ (by decide)]; simp [hS₀, hT]) (by rw [h3S _ (by decide)]; simp [hS₀, hO])
  refine ⟨v₄, S₄, ?_, by rw [hO₄, ha], hA₄, hH₄, hT₄, fun j hO' hA' hH' hT' => ?_⟩
  · have hb := ((((r₀.le le_rfl).trans (r₁.le le_rfl)).trans r₂).trans (r₃.le le_rfl)).trans r₄
    refine hb.mono ?_
    have := Var.sec_le e i r
    omega
  · rw [hf₄ j hA' hH' hT' hO', h3S j hA', hS₀, Function.update_of_ne hO']

/- **The first scaffold of an edge code.** From `.e6 e` with `Tc` on `un O` and the counter `i`
on `I`, the machine prepends the frame of the first scaffold of the code of the variant `e` to
`un O` and goes to `.e9 e`. -/
theorem fst_run (e : Var) (i : ℕ) (Tc : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hO : S (.un .O) = Tc) (hA : S (.un .A) = []) (hH : S (.un .H) = []) (hT : S (.un .T) = [])
    (hTmp : S .Tmp = []) (hI : S .I = cnt EmitSS.U i) :
    ∃ v' S', RunLe prog (720 * i + 1100) ⟨some (.e6 e), v, S⟩ ⟨some (.e9 e), v', S'⟩ ∧
      S' (.un .O) = delimit (encodeNat (e.fst i)) ++ Tc ∧ S' (.un .A) = [] ∧
      S' (.un .H) = [] ∧ S' (.un .T) = [] ∧
      ∀ j, j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → S' j = S j := by
  cases hz : e.fstZero with
  | true =>
    have r₀ := emitR_run (M := prog) (self := .e6 e) (next := .e9 e) (k := .un .O)
      (ys := delimit (encodeNat 0)) (by simp [prog, hz]) v S
    refine ⟨v, _, r₀.le (by omega), by simp [Var.fst, hz, hO], by simp [hA], by simp [hH],
      by simp [hT], fun j hj _ _ _ => by simp [Function.update_of_ne hj]⟩
  | false =>
    have r₁ := copyA_run (a := .I) (l₁ := .e6 e) (l₂ := .e7 e) (next := .e8 e) EmitSS.U
      (by simp [prog, hz]) rfl (by decide) (by decide) i 0 v S hI (by simp [hA]) hTmp
    set S₁ := update S (.un .A) (cnt EmitSS.U (i + 0)) with hS₁
    have r₂ := incr_run_cnt (M := prog) (self := .e8 e) (next := .bin (.i e) (.emit .hv))
      (k := .un .A) (u := EmitSS.U) rfl false (S := S₁) (n := i + 0) (by simp [hS₁])
    set S₂ := update S₁ (.un .A) (cnt EmitSS.U (i + 0 + 1)) with hS₂
    obtain ⟨v₃, S₃, r₃, hO₃, hA₃, hH₃, hT₃, hf₃⟩ := conv_framed (.i e) rfl (i + 0 + 1) Tc false
      S₂ (by simp [hS₂]) (by simp [hS₂, hS₁, hH]) (by simp [hS₂, hS₁, hT])
      (by simp [hS₂, hS₁, hO])
    refine ⟨v₃, S₃, ?_, by rw [hO₃]; simp [Var.fst, hz], hA₃, hH₃, hT₃,
      fun j hO' hA' hH' hT' => ?_⟩
    · have hb := ((r₁.le le_rfl).trans (r₂.le le_rfl)).trans r₃
      refine hb.mono ?_
      omega
    · rw [hf₃ j hA' hH' hT' hO']
      simp only [hS₂, hS₁, Function.update_of_ne hA']

/- **The weight and the frame of an edge code.** From `.e9 e` with the tuple `Tc` on `un O` and
`D` empty, the machine frames `Tc` onto `D`, writes the weight `1` on `un O`, moves `D` back and
frames the encoding of the weighted code, reversed, onto `ZR`. -/
theorem wtail_run (e : Var) (Tc : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hO : S (.un .O) = Tc) (hD : S .D = []) :
    ∃ v' S', RunLe prog (8 * Tc.length + 40) ⟨some (.e9 e), v, S⟩ ⟨some e.next, v', S'⟩ ∧
      S' .ZR = (delimit (delimit Tc ++ encodeNat 1)).reverse ++ S .ZR ∧
      S' (.un .O) = [] ∧ S' .D = [] ∧
      ∀ j, j ≠ .ZR → j ≠ .un .O → j ≠ .D → S' j = S j := by
  obtain ⟨S₁, r₁, hO₁, hD₁, hf₁⟩ := emitFrame_run (M := prog) (a := .un .O) (b := .D)
    (d := some) (g := id) (self := .e9 e) (next := .e10 e) rfl (by decide) id (fun _ => rfl) Tc []
    v S rfl (by simpa using hO)
  have hD₁' : S₁ .D = (delimit Tc).reverse := by simpa [hD] using hD₁
  have r₂ := emitR_run (M := prog) (self := .e10 e) (next := .e11 e) (k := .un .O)
    (ys := encodeNat 1) rfl false S₁
  set S₂ := update S₁ (.un .O) (encodeNat 1 ++ S₁ (.un .O)) with hS₂
  obtain ⟨v₃, S₃, r₃, hD₃, hO₃, hf₃⟩ := moveB_run (M := prog) (a := .D) (b := .un .O)
    (d := some) (g := id) (self := .e11 e) (next := .e12 e) rfl (by decide)
    (delimit Tc).reverse (delimit Tc).reverse [] false S₂ (by simp [hS₂, hD₁'])
    (by simp [IsBitBlock]) rfl
  have hO₃' : S₃ (.un .O) = delimit Tc ++ encodeNat 1 := by
    rw [hO₃, hS₂, Function.update_self, hO₁]
    simp
  obtain ⟨S₄, r₄, hO₄, hZ₄, hf₄⟩ := emitFrame_run (M := prog) (a := .un .O) (b := .ZR)
    (d := some) (g := id) (self := .e12 e) (next := e.next) rfl (by decide) id (fun _ => rfl)
    (delimit Tc ++ encodeNat 1) [] v₃ S₃ rfl (by simpa using hO₃')
  have h3S : ∀ j, j ≠ .un .O → j ≠ .D → S₃ j = S j := by
    intro j hO' hD'
    rw [hf₃ j hD' hO', hS₂, Function.update_of_ne hO', hf₁ j hO' hD']
  refine ⟨false, S₄, ?_, ?_, hO₄, ?_, ?_⟩
  · have hb := (((r₁.le le_rfl).trans (r₂.le le_rfl)).trans (r₃.le le_rfl)).trans (r₄.le le_rfl)
    refine hb.mono ?_
    have h1 : (encodeNat 1).length = 1 := by decide
    simp only [List.length_append, List.length_reverse, length_delimit]
    omega
  · rw [hZ₄, h3S .ZR (by decide) (by decide)]
    simp
  · rw [hf₄ _ (by decide) (by decide)]; exact hD₃
  · intro j hZ hO' hD'
    rw [hf₄ j hO' hZ]
    exact h3S j hO' hD'

theorem length_tail_codes_le (e : Var) : (tail e.codes).length ≤ 7 := by
  cases e <;> decide

/-- The cost bound of one weighted code of an edge. -/
def edgeCost (i r : ℕ) : ℕ := 1500 * (i + r) + 3000

/- **One weighted code of an edge.** From `.e0 e` with the counters `i` and `r` on `I` and `R`
and clean scratch stacks, the machine frames the encoding of the weighted code
`((e.fst i, e.sec i r, c₁, c₂), 1)` of the variant `e`, reversed, onto `ZR`. -/
theorem edge_run (e : Var) (i r : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hO : S (.un .O) = []) (hA : S (.un .A) = []) (hH : S (.un .H) = []) (hT : S (.un .T) = [])
    (hD : S .D = []) (hTmp : S .Tmp = []) (hI : S .I = cnt EmitSS.U i)
    (hR : S .R = cnt EmitSS.U r) :
    ∃ v' S', RunLe prog (edgeCost i r) ⟨some (.e0 e), v, S⟩ ⟨some e.next, v', S'⟩ ∧
      S' .ZR = (delimit (bitEncode (((e.fst i, e.sec i r, e.codes.1, e.codes.2), 1) :
        (ℕ × ℕ × ℕ × ℕ) × ℕ))).reverse ++ S .ZR ∧
      S' (.un .O) = [] ∧ S' (.un .A) = [] ∧ S' (.un .H) = [] ∧ S' (.un .T) = [] ∧
      S' .D = [] ∧
      ∀ j, j ≠ .ZR → j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .D →
        S' j = S j := by
  obtain ⟨v₁, S₁, r₁, hO₁, hA₁, hH₁, hT₁, hf₁⟩ := sec_run e i r v S hO hA hH hT hTmp hI hR
  obtain ⟨v₂, S₂, r₂, hO₂, hA₂, hH₂, hT₂, hf₂⟩ := fst_run e i _ v₁ S₁ hO₁ hA₁ hH₁ hT₁
    (by rw [hf₁ _ (by decide) (by decide) (by decide) (by decide)]; exact hTmp)
    (by rw [hf₁ _ (by decide) (by decide) (by decide) (by decide)]; exact hI)
  have h2S : ∀ j, j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → S₂ j = S j :=
    fun j a b c d => (hf₂ j a b c d).trans (hf₁ j a b c d)
  obtain ⟨v₃, S₃, r₃, hZ₃, hO₃, hD₃, hf₃⟩ := wtail_run e _ v₂ S₂ hO₂
    (by rw [h2S _ (by decide) (by decide) (by decide) (by decide)]; exact hD)
  refine ⟨v₃, S₃, ?_, ?_, hO₃, ?_, ?_, ?_, hD₃, ?_⟩
  · have hb := (r₁.trans r₂).trans r₃
    refine hb.mono ?_
    have h1 : (encodeNat (e.fst i)).length ≤ i + 1 :=
      (EmitSS.encodeNat_length_le _).trans (Var.fst_le e i)
    have h2 : (encodeNat (e.sec i r)).length ≤ i + r + 1 :=
      (EmitSS.encodeNat_length_le _).trans (Var.sec_le e i r)
    have h3 := length_tail_codes_le e
    simp only [List.length_append, length_delimit, edgeCost]
    omega
  · rw [hZ₃, h2S .ZR (by decide) (by decide) (by decide) (by decide), bitEncode_wcode]
  · rw [hf₃ _ (by decide) (by decide) (by decide)]; exact hA₂
  · rw [hf₃ _ (by decide) (by decide) (by decide)]; exact hH₂
  · rw [hf₃ _ (by decide) (by decide) (by decide)]; exact hT₂
  · intro j hZ hO' hA' hH' hT' hD'
    rw [hf₃ j hZ hO' hD']
    exact h2S j hO' hA' hH' hT'

/-! ### One edge -/

/-- The concatenated self-delimiting frames of a list of weighted codes: its canonical
encoding. -/
def frames (l : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) : List Bool :=
  (l.map fun c => delimit (bitEncode c)).flatten

@[simp] theorem frames_nil : frames [] = [] := rfl

theorem frames_append (l l' : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) :
    frames (l ++ l') = frames l ++ frames l' := by
  simp [frames]

theorem bitEncode_list_eq_frames (l : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) : bitEncode l = frames l := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [frames, List.map_map, Function.comp_def]

/-- The scratch stacks that are empty between two codes. -/
def Clean (S : ∀ k, List (Γ k)) : Prop :=
  S (.un .O) = [] ∧ S (.un .A) = [] ∧ S (.un .H) = [] ∧ S (.un .T) = [] ∧ S (.un .X) = [] ∧
    S .D = [] ∧ S .Tmp = []

/-- The stacks a code may use as scratch. -/
def Scratch (j : K) : Prop :=
  j = .un .O ∨ j = .un .A ∨ j = .un .H ∨ j = .un .T ∨ j = .un .X ∨ j = .D ∨ j = .Tmp

instance (j : K) : Decidable (Scratch j) := by unfold Scratch; infer_instance


/- **One weighted code of an edge, between clean states.** -/
theorem edge_clean (e : Var) (i r : ℕ) (v : Bool) (S : ∀ k, List (Γ k)) (hS : Clean S)
    (hI : S .I = cnt EmitSS.U i) (hR : S .R = cnt EmitSS.U r) :
    ∃ v' S', RunLe prog (edgeCost i r) ⟨some (.e0 e), v, S⟩ ⟨some e.next, v', S'⟩ ∧
      S' .ZR = (delimit (bitEncode (((e.fst i, e.sec i r, e.codes.1, e.codes.2), 1) :
        (ℕ × ℕ × ℕ × ℕ) × ℕ))).reverse ++ S .ZR ∧ Clean S' ∧
      ∀ j, j ≠ .ZR → ¬Scratch j → S' j = S j := by
  obtain ⟨hO, hA, hH, hT, hX, hD, hTmp⟩ := hS
  obtain ⟨v₁, S₁, r₁, hZ₁, hO₁, hA₁, hH₁, hT₁, hD₁, hf₁⟩ :=
    edge_run e i r v S hO hA hH hT hD hTmp hI hR
  refine ⟨v₁, S₁, r₁, hZ₁, ⟨hO₁, hA₁, hH₁, hT₁, ?_, hD₁, ?_⟩, fun j hZ hs => ?_⟩
  · rw [hf₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hX
  · rw [hf₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hTmp
  · exact hf₁ j hZ (fun h => hs (Or.inl h)) (fun h => hs (Or.inr (Or.inl h)))
      (fun h => hs (Or.inr (Or.inr (Or.inl h)))) (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/-- The cost bound of an edge. -/
def edge3Cost (n : ℕ) : ℕ := 3 * edgeCost n n + 2

/- **One edge.** From `.e0 .v0` with clean scratch stacks and the counters `i`, `r` and `kc` on
`I`, `R` and `Kc`, the machine frames the three weighted codes of the edge `(i, i + r)`,
reversed, onto `ZR`, adds `2` to `Kc` and goes to `dR`. -/
theorem edge3_run (i r n kc : ℕ) (hi : i ≤ n) (hr : r ≤ n) (v : Bool) (S : ∀ k, List (Γ k))
    (hS : Clean S) (hI : S .I = cnt EmitSS.U i) (hR : S .R = cnt EmitSS.U r)
    (hK : S .Kc = cnt EmitSS.U kc) :
    ∃ v' S', RunLe prog (edge3Cost n) ⟨some (.e0 .v0), v, S⟩ ⟨some .dR, v', S'⟩ ∧
      S' .ZR = (frames (CircularReduction.edgeCodes (i, i + r))).reverse ++ S .ZR ∧
      S' .Kc = cnt EmitSS.U (kc + 2) ∧ Clean S' ∧
      ∀ j, j ≠ .ZR → j ≠ .Kc → ¬Scratch j → S' j = S j := by
  obtain ⟨v₁, S₁, r₁, hZ₁, hc₁, g₁⟩ := edge_clean .v0 i r v S hS hI hR
  obtain ⟨v₂, S₂, r₂, hZ₂, hc₂, f₂⟩ := edge_clean .v1 i r v₁ S₁ hc₁
    (by rw [g₁ .I (by decide) (by decide)]; exact hI)
    (by rw [g₁ .R (by decide) (by decide)]; exact hR)
  have g₂ : ∀ j, j ≠ .ZR → ¬Scratch j → S₂ j = S j := fun j hZ hs =>
    (f₂ j hZ hs).trans (g₁ j hZ hs)
  obtain ⟨v₃, S₃, r₃, hZ₃, hc₃, f₃⟩ := edge_clean .v2 i r v₂ S₂ hc₂
    (by rw [g₂ .I (by decide) (by decide)]; exact hI)
    (by rw [g₂ .R (by decide) (by decide)]; exact hR)
  have g₃ : ∀ j, j ≠ .ZR → ¬Scratch j → S₃ j = S j := fun j hZ hs =>
    (f₃ j hZ hs).trans (g₂ j hZ hs)
  -- add `2` to `Kc`
  have r₄ := incr_run_cnt (M := prog) (self := .k0) (next := .k1) (k := .Kc) (u := EmitSS.U) rfl
    v₃ (S := S₃) (n := kc) (by rw [g₃ .Kc (by decide) (by decide)]; exact hK)
  set S₄ := update S₃ .Kc (cnt EmitSS.U (kc + 1)) with hS₄
  have r₅ := incr_run_cnt (M := prog) (self := .k1) (next := .dR) (k := .Kc) (u := EmitSS.U) rfl
    v₃ (S := S₄) (n := kc + 1) (by simp [hS₄])
  set S₅ := update S₄ .Kc (cnt EmitSS.U (kc + 1 + 1)) with hS₅
  have h5 : ∀ j, j ≠ .Kc → S₅ j = S₃ j := by
    intro j hj
    simp only [hS₅, hS₄, Function.update_of_ne hj]
  refine ⟨v₃, S₅, ?_, ?_, by simp [hS₅], ?_, ?_⟩
  · have hb := (((r₁.trans r₂).trans r₃).trans (r₄.le le_rfl)).trans (r₅.le le_rfl)
    refine hb.mono ?_
    simp only [edge3Cost, edgeCost]
    omega
  · rw [h5 .ZR (by decide), hZ₃, hZ₂, hZ₁]
    simp [frames, CircularReduction.edgeCodes, Var.codes, Var.fst, Var.sec, Var.useR,
      Var.fstZero, List.reverse_append, List.append_assoc]
  · obtain ⟨h1, h2, h3, h4, h5', h6, h7⟩ := hc₃
    exact ⟨by rw [h5 _ (by decide)]; exact h1, by rw [h5 _ (by decide)]; exact h2,
      by rw [h5 _ (by decide)]; exact h3, by rw [h5 _ (by decide)]; exact h4,
      by rw [h5 _ (by decide)]; exact h5', by rw [h5 _ (by decide)]; exact h6,
      by rw [h5 _ (by decide)]; exact h7⟩
  · intro j hZ hK' hs
    rw [h5 j hK']
    exact g₃ j hZ hs

/-! ### The bits of one row -/

/-- The pairs of the row `i` with `r` bits left: `(i, i + r), …, (i, i + 1)`. -/
def rowPairs (i r : ℕ) : List (ℕ × ℕ) := (List.range r).reverse.map fun t => (i, i + t + 1)

theorem rowPairs_succ (i r : ℕ) : rowPairs i (r + 1) = (i, i + r + 1) :: rowPairs i r := by
  simp [rowPairs, List.range_succ]

/-- Selecting the pairs whose bit is true. -/
def sel (pb : (ℕ × ℕ) × Bool) : Option (ℕ × ℕ) := if pb.2 then some pb.1 else none

/-- The pairs of `ps` whose bit in `bs` is true, in order. -/
def scan (ps : List (ℕ × ℕ)) (bs : List Bool) : List (ℕ × ℕ) := (ps.zip bs).filterMap sel

theorem scan_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (b : Bool) (bs : List Bool) :
    scan (p :: ps) (b :: bs) = (if b then [p] else []) ++ scan ps bs := by
  cases b <;> simp [scan, sel]

theorem bl_pos (v : Bool) (S : ∀ k, List (Γ k)) (x : Γ .R) (t : List (Γ .R))
    (hR : S .R = x :: t) : Run prog 1 ⟨some .bl, v, S⟩ ⟨some .rb, false, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, hR])

theorem bl_zero (v : Bool) (S : ∀ k, List (Γ k)) (hR : S .R = []) :
    Run prog 1 ⟨some .bl, v, S⟩ ⟨some .re, true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, hR])

theorem rb_bit (v : Bool) (S : ∀ k, List (Γ k)) (b : Bool) (t : List (Γ .X))
    (hX : S .X = Sym.bit b :: t) :
    Run prog 1 ⟨some .rb, v, S⟩ ⟨some (if b then .e0 .v0 else .dR), b, update S .X t⟩ := by
  apply Run.single
  cases b <;> simp [prog, TM2.stepAux, hX]

theorem rb_nil (v : Bool) (S : ∀ k, List (Γ k)) (hX : S .X = []) :
    Run prog 1 ⟨some .rb, v, S⟩ ⟨some .done, true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, hX])

/- **The bits of a row.** From `bl` with `r` bits left in the row `i` and the bits `bs ++ rest`
on `X`, where `bs` has `r` bits, the machine handles the pairs of `rowPairs i r` with the bits
`bs` and goes to `re`. -/
theorem bits_run (i n : ℕ) (hi : i ≤ n) : ∀ (r : ℕ), r ≤ n → ∀ (bs rest : List Bool),
    bs.length = r → ∀ (kc : ℕ) (v : Bool) (S : ∀ k, List (Γ k)), Clean S →
    S .I = cnt EmitSS.U i → S .R = cnt EmitSS.U r → S .N = cnt EmitSS.U n →
    S .Kc = cnt EmitSS.U kc → S .X = (bs ++ rest).map Sym.bit →
    ∃ v' S', RunLe prog (r * (edge3Cost n + 3) + 1) ⟨some .bl, v, S⟩ ⟨some .re, v', S'⟩ ∧
      S' .X = rest.map Sym.bit ∧ S' .R = [] ∧
      S' .ZR = (frames ((scan (rowPairs i r) bs).flatMap CircularReduction.edgeCodes)).reverse ++
        S .ZR ∧
      S' .Kc = cnt EmitSS.U (kc + 2 * (scan (rowPairs i r) bs).length) ∧ Clean S' ∧
      ∀ j, j ≠ .X → j ≠ .R → j ≠ .ZR → j ≠ .Kc → ¬Scratch j → S' j = S j := by
  intro r
  induction r with
  | zero =>
    intro _ bs rest hbs kc v S hS hI hR hN hK hX
    obtain rfl := List.eq_nil_of_length_eq_zero hbs
    refine ⟨true, S, (bl_zero v S (by simpa using hR)).le (by omega), by simpa using hX,
      by simpa using hR, ?_, ?_, hS, fun _ _ _ _ _ _ => rfl⟩
    · simp [scan, rowPairs, frames]
    · simp [scan, hK]
  | succ r ih =>
    intro hr bs rest hbs kc v S hS hI hR hN hK hX
    obtain ⟨b, bs', rfl⟩ : ∃ b bs', bs = b :: bs' := by
      cases bs with
      | nil => simp at hbs
      | cons b bs' => exact ⟨b, bs', rfl⟩
    have hbs' : bs'.length = r := by simpa using hbs
    have r₁ := bl_pos v S EmitSS.U (cnt EmitSS.U r) (by simpa [cnt_succ] using hR)
    have hX' : S .X = Sym.bit b :: (bs' ++ rest).map Sym.bit := by simpa using hX
    have r₂ := rb_bit false S b _ hX'
    set S₂ := update S .X ((bs' ++ rest).map Sym.bit) with hS₂
    -- the edge, if the bit is true, ends at `dR` with stacks `S₃`
    obtain ⟨v₃, S₃, B₃, r₃, hB₃, hX₃, hR₃, hZ₃, hK₃, hc₃, hf₃⟩ : ∃ v₃ S₃ B₃,
        RunLe prog B₃ ⟨some (if b then .e0 .v0 else .dR), b, S₂⟩ ⟨some .dR, v₃, S₃⟩ ∧
        B₃ ≤ edge3Cost n ∧ S₃ .X = (bs' ++ rest).map Sym.bit ∧ S₃ .R = cnt EmitSS.U (r + 1) ∧
        S₃ .ZR = (frames ((if b then [(i, i + (r + 1))] else []).flatMap
          CircularReduction.edgeCodes)).reverse ++ S .ZR ∧
        S₃ .Kc = cnt EmitSS.U (kc + 2 * (if b then 1 else 0)) ∧ Clean S₃ ∧
        ∀ j, j ≠ .X → j ≠ .ZR → j ≠ .Kc → ¬Scratch j → S₃ j = S j := by
      have hc₂ : Clean S₂ := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
        exact ⟨by simp [hS₂, h1], by simp [hS₂, h2], by simp [hS₂, h3], by simp [hS₂, h4],
          by simp [hS₂, h5], by simp [hS₂, h6], by simp [hS₂, h7]⟩
      cases b with
      | false =>
        refine ⟨false, S₂, 0, RunLe.refl 0 _, by omega, by simp [hS₂], by simp [hS₂, hR],
          by simp [hS₂, frames], by simp [hS₂, hK], hc₂, fun j hj _ _ _ => ?_⟩
        simp [hS₂, Function.update_of_ne hj]
      | true =>
        obtain ⟨v₃, S₃, r₃, hZ₃, hK₃, hc₃, hf₃⟩ := edge3_run i (r + 1) n kc hi hr true S₂ hc₂
          (by simp [hS₂, hI]) (by simp [hS₂, hR]) (by simp [hS₂, hK])
        refine ⟨v₃, S₃, edge3Cost n, r₃, le_rfl, ?_, ?_, ?_, ?_, hc₃, ?_⟩
        · rw [hf₃ .X (by decide) (by decide) (by decide)]; simp [hS₂]
        · rw [hf₃ .R (by decide) (by decide) (by decide)]; simp [hS₂, hR]
        · rw [hZ₃]; simp [hS₂]
        · rw [hK₃]; simp
        · intro j hj hZ hK' hs
          rw [hf₃ j hZ hK' hs]
          simp [hS₂, Function.update_of_ne hj]
    -- decrement `R`
    have r₄ := decr_run_cnt (M := prog) (self := .dR) (ifZero := .bl) (ifPos := .bl) (k := .R)
      (u := EmitSS.U) rfl v₃ (S := S₃) (n := r) hR₃
    set S₄ := update S₃ .R (cnt EmitSS.U r) with hS₄
    have hc₄ : Clean S₄ := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc₃
      exact ⟨by simp [hS₄, h1], by simp [hS₄, h2], by simp [hS₄, h3], by simp [hS₄, h4],
        by simp [hS₄, h5], by simp [hS₄, h6], by simp [hS₄, h7]⟩
    have h4S : ∀ j, j ≠ .X → j ≠ .R → j ≠ .ZR → j ≠ .Kc → ¬Scratch j → S₄ j = S j := by
      intro j hX' hR' hZ hK' hs
      rw [hS₄, Function.update_of_ne hR']
      exact hf₃ j hX' hZ hK' hs
    obtain ⟨v₅, S₅, r₅, hX₅, hR₅, hZ₅, hK₅, hc₅, hf₅⟩ := ih (by omega) bs' rest hbs'
      (kc + 2 * (if b then 1 else 0)) (Flag.tag true) S₄ hc₄
      (by rw [h4S .I (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI)
      (by simp [hS₄])
      (by rw [h4S .N (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hN)
      (by simp [hS₄, hK₃]) (by simp [hS₄, hX₃])
    refine ⟨v₅, S₅, ?_, hX₅, hR₅, ?_, ?_, hc₅, ?_⟩
    · have hb := (((r₁.le le_rfl).trans (r₂.le le_rfl)).trans r₃).trans ((r₄.le le_rfl).trans r₅)
      refine hb.mono ?_
      have := hB₃
      nlinarith
    · rw [hZ₅, rowPairs_succ, scan_cons, hS₄, Function.update_of_ne (by decide), hZ₃]
      cases b <;> simp [frames_nil, frames_append, List.reverse_append, List.append_assoc,
        Nat.add_assoc]
    · rw [hK₅, rowPairs_succ, scan_cons]
      congr 1
      cases b
      · simp
      · simp
        ring
    · intro j hX' hR' hZ hK' hs
      rw [hf₅ j hX' hR' hZ hK' hs]
      exact h4S j hX' hR' hZ hK' hs

/- **The bits of a row run out.** From `bl` with `r` bits left in the row and fewer than `r` bits
on `X`, the machine halts with `un O` empty. -/
theorem bits_bad (i n : ℕ) (hi : i ≤ n) : ∀ (r : ℕ), r ≤ n → ∀ (bs : List Bool),
    bs.length < r → ∀ (kc : ℕ) (v : Bool) (S : ∀ k, List (Γ k)), Clean S →
    S .I = cnt EmitSS.U i → S .R = cnt EmitSS.U r → S .N = cnt EmitSS.U n →
    S .Kc = cnt EmitSS.U kc → S .X = bs.map Sym.bit →
    ∃ v' S', RunLe prog (r * (edge3Cost n + 3) + 1) ⟨some .bl, v, S⟩ ⟨some .done, v', S'⟩ ∧
      S' (.un .O) = [] := by
  intro r
  induction r with
  | zero => intro _ bs hbs; simp at hbs
  | succ r ih =>
    intro hr bs hbs kc v S hS hI hR hN hK hX
    have r₁ := bl_pos v S EmitSS.U (cnt EmitSS.U r) (by simpa [cnt_succ] using hR)
    cases bs with
    | nil =>
      have r₂ := rb_nil false S (by simpa using hX)
      exact ⟨true, S, ((r₁.trans r₂).le (by nlinarith)), hS.1⟩
    | cons b bs' =>
      have hbs' : bs'.length < r := by simpa using hbs
      have hX' : S .X = Sym.bit b :: bs'.map Sym.bit := by simpa using hX
      have r₂ := rb_bit false S b _ hX'
      set S₂ := update S .X (bs'.map Sym.bit) with hS₂
      have hc₂ : Clean S₂ := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
        exact ⟨by simp [hS₂, h1], by simp [hS₂, h2], by simp [hS₂, h3], by simp [hS₂, h4],
          by simp [hS₂, h5], by simp [hS₂, h6], by simp [hS₂, h7]⟩
      obtain ⟨v₃, S₃, B₃, r₃, hB₃, hX₃, hR₃, hK₃, hc₃, hI₃, hN₃⟩ : ∃ v₃ S₃ B₃,
          RunLe prog B₃ ⟨some (if b then .e0 .v0 else .dR), b, S₂⟩ ⟨some .dR, v₃, S₃⟩ ∧
          B₃ ≤ edge3Cost n ∧ S₃ .X = bs'.map Sym.bit ∧ S₃ .R = cnt EmitSS.U (r + 1) ∧
          (∃ kc', S₃ .Kc = cnt EmitSS.U kc') ∧ Clean S₃ ∧ S₃ .I = cnt EmitSS.U i ∧
          S₃ .N = cnt EmitSS.U n := by
        cases b with
        | false =>
          exact ⟨false, S₂, 0, RunLe.refl 0 _, by omega, by simp [hS₂], by simp [hS₂, hR],
            ⟨kc, by simp [hS₂, hK]⟩, hc₂, by simp [hS₂, hI], by simp [hS₂, hN]⟩
        | true =>
          obtain ⟨v₃, S₃, r₃, -, hK₃, hc₃, hf₃⟩ := edge3_run i (r + 1) n kc hi hr true S₂ hc₂
            (by simp [hS₂, hI]) (by simp [hS₂, hR]) (by simp [hS₂, hK])
          refine ⟨v₃, S₃, edge3Cost n, r₃, le_rfl, ?_, ?_, ⟨_, hK₃⟩, hc₃, ?_, ?_⟩
          · rw [hf₃ .X (by decide) (by decide) (by decide)]; simp [hS₂]
          · rw [hf₃ .R (by decide) (by decide) (by decide)]; simp [hS₂, hR]
          · rw [hf₃ .I (by decide) (by decide) (by decide)]; simp [hS₂, hI]
          · rw [hf₃ .N (by decide) (by decide) (by decide)]; simp [hS₂, hN]
      obtain ⟨kc', hK₃'⟩ := hK₃
      have r₄ := decr_run_cnt (M := prog) (self := .dR) (ifZero := .bl) (ifPos := .bl) (k := .R)
        (u := EmitSS.U) rfl v₃ (S := S₃) (n := r) hR₃
      set S₄ := update S₃ .R (cnt EmitSS.U r) with hS₄
      have hc₄ : Clean S₄ := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc₃
        exact ⟨by simp [hS₄, h1], by simp [hS₄, h2], by simp [hS₄, h3], by simp [hS₄, h4],
          by simp [hS₄, h5], by simp [hS₄, h6], by simp [hS₄, h7]⟩
      obtain ⟨v₅, S₅, r₅, hO₅⟩ := ih (by omega) bs' hbs' kc' (Flag.tag true) S₄ hc₄
        (by simp [hS₄, hI₃]) (by simp [hS₄]) (by simp [hS₄, hN₃]) (by simp [hS₄, hK₃'])
        (by simp [hS₄, hX₃])
      refine ⟨v₅, S₅, ?_, hO₅⟩
      have hb := (((r₁.le le_rfl).trans (r₂.le le_rfl)).trans r₃).trans ((r₄.le le_rfl).trans r₅)
      refine hb.mono ?_
      nlinarith

/-! ### The rows -/

/-- The pairs of the rows `i, …, i + rr - 1` of a graph on `i + rr` vertices, in encoding
order. -/
def rowsPairs (i rr : ℕ) : List (ℕ × ℕ) :=
  (List.range rr).flatMap fun t => rowPairs (i + t) (rr - 1 - t)

theorem rowsPairs_succ (i rr : ℕ) :
    rowsPairs i (rr + 1) = rowPairs i rr ++ rowsPairs (i + 1) rr := by
  simp only [rowsPairs, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 1
  exact List.flatMap_congr fun t _ => by congr 1 <;> omega

theorem length_rowPairs (i r : ℕ) : (rowPairs i r).length = r := by simp [rowPairs]

theorem scan_append {ps₁ ps₂ : List (ℕ × ℕ)} {bs₁ bs₂ : List Bool}
    (h : ps₁.length = bs₁.length) :
    scan (ps₁ ++ ps₂) (bs₁ ++ bs₂) = scan ps₁ bs₁ ++ scan ps₂ bs₂ := by
  simp [scan, List.zip_append h]

/-- The cost bound of one row. -/
def rowCost (n : ℕ) : ℕ := n * (edge3Cost n + 3) + 2 * n + 5

theorem re_run (v : Bool) (S : ∀ k, List (Γ k)) (i : ℕ) (hI : S .I = cnt EmitSS.U i) :
    Run prog 1 ⟨some .re, v, S⟩ ⟨some .rh, v, update S .I (cnt EmitSS.U (i + 1))⟩ :=
  incr_run_cnt (M := prog) (k := .I) (u := EmitSS.U) rfl v hI

/- **The rows.** From `rh` with `rr` rows left, starting at the row `i` of a graph on
`n = i + rr` vertices, and the bits `bs ++ rest` on `X`, where `bs` has one bit per pair of these
rows, the machine handles these pairs and goes to `se`. -/
theorem rows_run (n : ℕ) : ∀ (rr i : ℕ), i + rr = n → ∀ (bs rest : List Bool),
    bs.length = (rowsPairs i rr).length → ∀ (kc : ℕ) (v : Bool) (S : ∀ k, List (Γ k)),
    Clean S → S .Rows = cnt EmitSS.U rr → S .I = cnt EmitSS.U i → S .N = cnt EmitSS.U n →
    S .Kc = cnt EmitSS.U kc → S .R = [] → S .X = (bs ++ rest).map Sym.bit →
    ∃ v' S', RunLe prog (rr * rowCost n + 1) ⟨some .rh, v, S⟩ ⟨some .se, v', S'⟩ ∧
      S' .X = rest.map Sym.bit ∧
      S' .ZR = (frames ((scan (rowsPairs i rr) bs).flatMap
        CircularReduction.edgeCodes)).reverse ++ S .ZR ∧
      S' .Kc = cnt EmitSS.U (kc + 2 * (scan (rowsPairs i rr) bs).length) ∧
      S' .I = cnt EmitSS.U (i + rr) ∧ Clean S' ∧
      ∀ j, j ≠ .X → j ≠ .R → j ≠ .ZR → j ≠ .Kc → j ≠ .Rows → j ≠ .I → ¬Scratch j →
        S' j = S j := by
  intro rr
  induction rr with
  | zero =>
    intro i _ bs rest hbs kc v S hS hRows hI hN hK hR hX
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by simpa [rowsPairs] using hbs)
    subst hbs0
    have r₁ := decr_run_zero (M := prog) (self := .rh) (ifZero := .se) (ifPos := .rc0) (k := .Rows)
      rfl v (S := S) (by simpa using hRows)
    refine ⟨_, S, r₁.le (by omega), by simpa using hX, ?_, ?_, by simpa using hI, hS,
      fun _ _ _ _ _ _ _ _ => rfl⟩
    · simp [scan, rowsPairs, frames]
    · simp [scan, rowsPairs, hK]
  | succ rr ih =>
    intro i hn bs rest hbs kc v S hS hRows hI hN hK hR hX
    rw [rowsPairs_succ, List.length_append, length_rowPairs] at hbs
    obtain ⟨bs₁, bs₂, rfl, hbs₁⟩ : ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧ bs₁.length = rr :=
      ⟨bs.take rr, bs.drop rr, (List.take_append_drop _ _).symm, by simp; omega⟩
    have hbs₂ : bs₂.length = (rowsPairs (i + 1) rr).length := by
      simp at hbs; omega
    have r₁ := decr_run_cnt (M := prog) (self := .rh) (ifZero := .se) (ifPos := .rc0) (k := .Rows)
      (u := EmitSS.U) rfl v (S := S) (n := rr) hRows
    set S₁ := update S .Rows (cnt EmitSS.U rr) with hS₁
    have r₂ := copy_run (M := prog) (a := .Rows) (c := .R) (t := .Tmp) (ua := EmitSS.U)
      (uc := EmitSS.U) (ut := EmitSS.U) (l₁ := .rc0) (l₂ := .rc1) (next := .bl) rfl rfl
      (by decide) (by decide) (by decide) rr 0 (Flag.tag true) S₁ (by simp [hS₁])
      (by simp [hS₁, hR])
      (by simp [hS₁, hS.2.2.2.2.2.2])
    set S₂ := update S₁ .R (cnt EmitSS.U (rr + 0)) with hS₂
    have hc₂ : Clean S₂ := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
      exact ⟨by simp [hS₂, hS₁, h1], by simp [hS₂, hS₁, h2], by simp [hS₂, hS₁, h3],
        by simp [hS₂, hS₁, h4], by simp [hS₂, hS₁, h5], by simp [hS₂, hS₁, h6],
        by simp [hS₂, hS₁, h7]⟩
    obtain ⟨v₃, S₃, r₃, hX₃, hR₃, hZ₃, hK₃, hc₃, hf₃⟩ := bits_run i n (by omega) rr (by omega)
      bs₁ (bs₂ ++ rest) hbs₁ kc false S₂ hc₂ (by simp [hS₂, hS₁, hI]) (by simp [hS₂])
      (by simp [hS₂, hS₁, hN]) (by simp [hS₂, hS₁, hK]) (by simp [hS₂, hS₁, hX])
    have hI₃ : S₃ .I = cnt EmitSS.U i := by
      rw [hf₃ .I (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [hS₂, hS₁, hI]
    have r₄ := re_run v₃ S₃ i hI₃
    set S₄ := update S₃ .I (cnt EmitSS.U (i + 1)) with hS₄
    have h4 : ∀ j, j ≠ .X → j ≠ .R → j ≠ .ZR → j ≠ .Kc → j ≠ .Rows → j ≠ .I → ¬Scratch j →
        S₄ j = S j := by
      intro j hX' hR' hZ hK' hRo hI' hs
      rw [hS₄, Function.update_of_ne hI', hf₃ j hX' hR' hZ hK' hs]
      simp [hS₂, hS₁, Function.update_of_ne hR', Function.update_of_ne hRo]
    have hc₄ : Clean S₄ := by
      obtain ⟨h1, h2, h3, h4', h5, h6, h7⟩ := hc₃
      exact ⟨by simp [hS₄, h1], by simp [hS₄, h2], by simp [hS₄, h3], by simp [hS₄, h4'],
        by simp [hS₄, h5], by simp [hS₄, h6], by simp [hS₄, h7]⟩
    obtain ⟨v₅, S₅, r₅, hX₅, hZ₅, hK₅, hI₅, hc₅, hf₅⟩ := ih (i + 1) (by omega) bs₂ rest hbs₂
      (kc + 2 * (scan (rowPairs i rr) bs₁).length) v₃ S₄ hc₄
      (by rw [hS₄, Function.update_of_ne (by decide), hf₃ .Rows (by decide) (by decide)
        (by decide) (by decide) (by decide)]; simp [hS₂, hS₁])
      (by simp [hS₄]) (by rw [h4 .N (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; exact hN)
      (by rw [hS₄, Function.update_of_ne (by decide)]; exact hK₃)
      (by rw [hS₄, Function.update_of_ne (by decide)]; exact hR₃)
      (by rw [hS₄, Function.update_of_ne (by decide)]; exact hX₃)
    refine ⟨v₅, S₅, ?_, hX₅, ?_, ?_, by rw [hI₅]; congr 1; omega, hc₅, ?_⟩
    · have hb := ((((r₁.le le_rfl).trans (r₂.le le_rfl)).trans r₃).trans (r₄.le le_rfl)).trans r₅
      refine hb.mono ?_
      have hrr : rr ≤ n := by omega
      have hmul := Nat.mul_le_mul_right (edge3Cost n + 3) hrr
      simp only [rowCost]
      nlinarith
    · rw [hZ₅, hS₄, Function.update_of_ne (by decide), hZ₃, rowsPairs_succ,
        scan_append (by simp [length_rowPairs, hbs₁])]
      simp [hS₂, hS₁, List.flatMap_append, frames_append, List.reverse_append, List.append_assoc]
    · rw [hK₅, rowsPairs_succ, scan_append (by simp [length_rowPairs, hbs₁])]
      congr 1
      simp only [List.length_append]
      ring
    · intro j hX' hR' hZ hK' hRo hI' hs
      rw [hf₅ j hX' hR' hZ hK' hRo hI' hs]
      exact h4 j hX' hR' hZ hK' hRo hI' hs

/-! ### Vertex codes -/

theorem clean_update {S : ∀ k, List (Γ k)} (hS : Clean S) (j : K) (hj : ¬Scratch j)
    (l : List (Γ j)) : Clean (update S j l) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
  have n1 : (K.un .O) ≠ j := fun h => hj (Or.inl h.symm)
  have n2 : (K.un .A) ≠ j := fun h => hj (Or.inr (Or.inl h.symm))
  have n3 : (K.un .H) ≠ j := fun h => hj (Or.inr (Or.inr (Or.inl h.symm)))
  have n4 : (K.un .T) ≠ j := fun h => hj (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
  have n5 : (K.un .X) ≠ j := fun h => hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))
  have n6 : K.D ≠ j := fun h => hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))))
  have n7 : K.Tmp ≠ j := fun h => hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))))
  exact ⟨by rw [Function.update_of_ne n1]; exact h1, by rw [Function.update_of_ne n2]; exact h2,
    by rw [Function.update_of_ne n3]; exact h3, by rw [Function.update_of_ne n4]; exact h4,
    by rw [Function.update_of_ne n5]; exact h5, by rw [Function.update_of_ne n6]; exact h6,
    by rw [Function.update_of_ne n7]; exact h7⟩

/-- The cost bound of one vertex code. -/
def vtxCost (n : ℕ) : ℕ := 1500 * n + 3000

/- **One vertex code.** From `vt0` with clean scratch stacks and the counter `v` on `I`, the
machine frames the encoding of the weighted code `((0, v + 1, 1, 2), 2)`, reversed, onto `ZR`,
increments `I` and goes to `vh`. -/
theorem vtx_run (v n : ℕ) (hv : v ≤ n) (b : Bool) (S : ∀ k, List (Γ k)) (hS : Clean S)
    (hI : S .I = cnt EmitSS.U v) :
    ∃ b' S', RunLe prog (vtxCost n) ⟨some .vt0, b, S⟩ ⟨some .vh, b', S'⟩ ∧
      S' .ZR = (delimit (bitEncode (((0, v + 1, 1, 2), 2) : (ℕ × ℕ × ℕ × ℕ) × ℕ))).reverse ++
        S .ZR ∧
      S' .I = cnt EmitSS.U (v + 1) ∧ Clean S' ∧
      ∀ j, j ≠ .ZR → j ≠ .I → ¬Scratch j → S' j = S j := by
  obtain ⟨hO, hA, hH, hT, hX, hD, hTmp⟩ := hS
  have r₀ := emitR_run (M := prog) (self := .vt0) (next := .vt1) (k := .un .O)
    (ys := tail (1, 2)) rfl b S
  set S₀ := update S (.un .O) (tail (1, 2) ++ S (.un .O)) with hS₀
  have r₁ := copyA_run (a := .I) (l₁ := .vt1) (l₂ := .vt2) (next := .vt3) EmitSS.U rfl rfl
    (by decide) (by decide) v 0 b S₀ (by simp [hS₀, hI]) (by simp [hS₀, hA])
    (by simp [hS₀, hTmp])
  set S₁ := update S₀ (.un .A) (cnt EmitSS.U (v + 0)) with hS₁
  have r₂ := incr_run_cnt (M := prog) (self := .vt3) (next := .bin .v (.emit .hv))
    (k := .un .A) (u := EmitSS.U) rfl false (S := S₁) (n := v + 0) (by simp [hS₁])
  set S₂ := update S₁ (.un .A) (cnt EmitSS.U (v + 0 + 1)) with hS₂
  obtain ⟨v₃, S₃, r₃, hO₃, hA₃, hH₃, hT₃, hf₃⟩ := conv_framed .v rfl (v + 0 + 1) (tail (1, 2))
    false S₂ (by simp [hS₂]) (by simp [hS₂, hS₁, hS₀, hH]) (by simp [hS₂, hS₁, hS₀, hT])
    (by simp [hS₂, hS₁, hS₀, hO])
  have h3S : ∀ j, j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → S₃ j = S j := by
    intro j hO' hA' hH' hT'
    rw [hf₃ j hA' hH' hT' hO']
    simp only [hS₂, hS₁, hS₀, Function.update_of_ne hA', Function.update_of_ne hO']
  have r₄ := emitR_run (M := prog) (self := .vt4) (next := .vt5) (k := .un .O)
    (ys := delimit (encodeNat 0)) rfl v₃ S₃
  set S₄ := update S₃ (.un .O) (delimit (encodeNat 0) ++ S₃ (.un .O)) with hS₄
  set Tc := delimit (encodeNat 0) ++ (delimit (encodeNat (v + 0 + 1)) ++ tail (1, 2)) with hTc
  obtain ⟨S₅, r₅, hO₅, hD₅, hf₅⟩ := emitFrame_run (M := prog) (a := .un .O) (b := .D)
    (d := some) (g := id) (self := .vt5) (next := .vt6) rfl (by decide) id (fun _ => rfl) Tc []
    v₃ S₄ rfl (by simp [hS₄, hO₃, hTc])
  have hD₅' : S₅ .D = (delimit Tc).reverse := by
    rw [hD₅, hS₄, Function.update_of_ne (by decide),
      h3S .D (by decide) (by decide) (by decide) (by decide), hD]
    simp
  have r₆ := emitR_run (M := prog) (self := .vt6) (next := .vt7) (k := .un .O)
    (ys := encodeNat 2) rfl false S₅
  set S₆ := update S₅ (.un .O) (encodeNat 2 ++ S₅ (.un .O)) with hS₆
  obtain ⟨v₇, S₇, r₇, hD₇, hO₇, hf₇⟩ := moveB_run (M := prog) (a := .D) (b := .un .O)
    (d := some) (g := id) (self := .vt7) (next := .vt8) rfl (by decide)
    (delimit Tc).reverse (delimit Tc).reverse [] false S₆
    (by simp [hS₆, hD₅'])
    (by simp [IsBitBlock]) rfl
  have hO₇' : S₇ (.un .O) = delimit Tc ++ encodeNat 2 := by
    rw [hO₇, hS₆, Function.update_self, hO₅]
    simp
  obtain ⟨S₈, r₈, hO₈, hZ₈, hf₈⟩ := emitFrame_run (M := prog) (a := .un .O) (b := .ZR)
    (d := some) (g := id) (self := .vt8) (next := .vt9) rfl (by decide) id (fun _ => rfl)
    (delimit Tc ++ encodeNat 2) [] v₇ S₇ rfl (by simpa using hO₇')
  have h7S : ∀ j, j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .D → S₇ j = S j := by
    intro j hO' hA' hH' hT' hD'
    rw [hf₇ j hD' hO', hS₆, Function.update_of_ne hO', hf₅ j hO' hD', hS₄,
      Function.update_of_ne hO']
    exact h3S j hO' hA' hH' hT'
  have hI₈ : S₈ .I = cnt EmitSS.U v := by
    rw [hf₈ .I (by decide) (by decide), h7S .I (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact hI
  have r₉ := incr_run_cnt (M := prog) (self := .vt9) (next := .vh) (k := .I) (u := EmitSS.U) rfl
    false (S := S₈) (n := v) hI₈
  set S₉ := update S₈ .I (cnt EmitSS.U (v + 1)) with hS₉
  have h9S : ∀ j, j ≠ .ZR → j ≠ .I → j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T →
      j ≠ .D → S₉ j = S j := by
    intro j hZ hI' hO' hA' hH' hT' hD'
    rw [hS₉, Function.update_of_ne hI', hf₈ j hO' hZ]
    exact h7S j hO' hA' hH' hT' hD'
  refine ⟨false, S₉, ?_, ?_, by simp [hS₉], ?_, ?_⟩
  · have hb := (((((((((r₀.le le_rfl).trans (r₁.le le_rfl)).trans (r₂.le le_rfl)).trans r₃).trans
      (r₄.le le_rfl)).trans (r₅.le le_rfl)).trans (r₆.le le_rfl)).trans (r₇.le le_rfl)).trans
      (r₈.le le_rfl)).trans (r₉.le le_rfl)
    refine hb.mono ?_
    have h1 : (encodeNat (v + 0 + 1)).length ≤ v + 1 := by
      simpa using EmitSS.encodeNat_length_le (v + 1)
    have h2 : (tail (1, 2)).length ≤ 7 := by decide
    have h3 : (encodeNat 2).length = 2 := by decide
    have h4 : (encodeNat 0).length = 0 := by decide
    simp only [hTc, List.length_append, List.length_reverse, length_delimit, vtxCost]
    omega
  · rw [hS₉, Function.update_of_ne (by decide), hZ₈, h7S .ZR (by decide) (by decide) (by decide)
      (by decide) (by decide), bitEncode_wcode]
    simp [hTc]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS₉, Function.update_of_ne (by decide)]; exact hO₈
    · rw [hS₉, Function.update_of_ne (by decide), hf₈ _ (by decide) (by decide),
        hf₇ _ (by decide) (by decide), hS₆, Function.update_of_ne (by decide),
        hf₅ _ (by decide) (by decide), hS₄, Function.update_of_ne (by decide)]; exact hA₃
    · rw [hS₉, Function.update_of_ne (by decide), hf₈ _ (by decide) (by decide),
        hf₇ _ (by decide) (by decide), hS₆, Function.update_of_ne (by decide),
        hf₅ _ (by decide) (by decide), hS₄, Function.update_of_ne (by decide)]; exact hH₃
    · rw [hS₉, Function.update_of_ne (by decide), hf₈ _ (by decide) (by decide),
        hf₇ _ (by decide) (by decide), hS₆, Function.update_of_ne (by decide),
        hf₅ _ (by decide) (by decide), hS₄, Function.update_of_ne (by decide)]; exact hT₃
    · rw [h9S _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact hX
    · rw [hS₉, Function.update_of_ne (by decide), hf₈ _ (by decide) (by decide)]; exact hD₇
    · rw [h9S _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact hTmp
  · intro j hZ hI' hs
    exact h9S j hZ hI' (fun h => hs (Or.inl h)) (fun h => hs (Or.inr (Or.inl h)))
      (fun h => hs (Or.inr (Or.inr (Or.inl h)))) (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/- **The vertex codes.** From `vh` with `vl` vertex codes left and the counter `v` on `I`, the
machine frames the weighted codes of the vertices `v, …, v + vl - 1`, reversed, onto `ZR` and goes
to `gi0`. -/
theorem vtxs_run (n : ℕ) : ∀ (vl v : ℕ), v + vl = n → ∀ (b : Bool) (S : ∀ k, List (Γ k)),
    Clean S → S .Vl = cnt EmitSS.U vl → S .I = cnt EmitSS.U v →
    ∃ b' S', RunLe prog (vl * (vtxCost n + 1) + 1) ⟨some .vh, b, S⟩ ⟨some .gi0, b', S'⟩ ∧
      S' .ZR = (frames ((List.range' v vl).map fun u =>
        (((0, u + 1, 1, 2), 2) : (ℕ × ℕ × ℕ × ℕ) × ℕ))).reverse ++ S .ZR ∧
      S' .I = cnt EmitSS.U (v + vl) ∧ Clean S' ∧
      ∀ j, j ≠ .ZR → j ≠ .I → j ≠ .Vl → ¬Scratch j → S' j = S j := by
  intro vl
  induction vl with
  | zero =>
    intro v _ b S hS hVl hI
    have r₁ := decr_run_zero (M := prog) (self := .vh) (ifZero := .gi0) (ifPos := .vt0) (k := .Vl)
      rfl b (S := S) (by simpa using hVl)
    exact ⟨_, S, r₁.le (by omega), by simp [frames], by simpa using hI, hS,
      fun _ _ _ _ _ => rfl⟩
  | succ vl ih =>
    intro v hv b S hS hVl hI
    have r₁ := decr_run_cnt (M := prog) (self := .vh) (ifZero := .gi0) (ifPos := .vt0) (k := .Vl)
      (u := EmitSS.U) rfl b (S := S) (n := vl) hVl
    set S₁ := update S .Vl (cnt EmitSS.U vl) with hS₁
    obtain ⟨b₂, S₂, r₂, hZ₂, hI₂, hc₂, hf₂⟩ := vtx_run v n (by omega) _ S₁
      (clean_update hS .Vl (by simp [Scratch]) _) (by simp [hS₁, hI])
    obtain ⟨b₃, S₃, r₃, hZ₃, hI₃, hc₃, hf₃⟩ := ih (v + 1) (by omega) b₂ S₂ hc₂
      (by rw [hf₂ .Vl (by decide) (by decide) (by simp [Scratch])]; simp [hS₁]) hI₂
    refine ⟨b₃, S₃, ?_, ?_, by rw [hI₃]; congr 1; omega, hc₃, ?_⟩
    · have hb := ((r₁.le le_rfl).trans r₂).trans r₃
      refine hb.mono ?_
      nlinarith
    · rw [hZ₃, hZ₂, hS₁, Function.update_of_ne (by decide), List.range'_succ]
      simp [frames, List.reverse_append]
    · intro j hZ hI' hVl' hs
      rw [hf₃ j hZ hI' hVl' hs, hf₂ j hZ hI' hs, hS₁, Function.update_of_ne hVl']

/-! ### Points of the circular genome -/

/-- The concatenated self-delimiting frames of a list of codes: its canonical encoding. -/
def framesP (l : List (ℕ × ℕ × ℕ × ℕ)) : List Bool :=
  (l.map fun c => delimit (bitEncode c)).flatten

theorem bitEncode_list_eq_framesP (l : List (ℕ × ℕ × ℕ × ℕ)) : bitEncode l = framesP l := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [framesP, List.map_map, Function.comp_def]

/-- The canonical encoding of a code. -/
theorem bitEncode_code (a b c₁ c₂ : ℕ) :
    bitEncode ((a, b, c₁, c₂) : ℕ × ℕ × ℕ × ℕ) =
      delimit (encodeNat a) ++ (delimit (encodeNat b) ++ tail (c₁, c₂)) := rfl

/-- The cost bound of one point. -/
def ptCost (n : ℕ) : ℕ := 1500 * n + 1500

/- **One point.** From `g0` with clean scratch stacks and the counter `i` on `I`, the machine
frames the encoding of the code `(i, i + 1, 0, 0)`, reversed, onto `ZA`, increments `I` and goes
to `gh`. -/
theorem pt_run (i n : ℕ) (hi : i ≤ n) (b : Bool) (S : ∀ k, List (Γ k)) (hS : Clean S)
    (hI : S .I = cnt EmitSS.U i) :
    ∃ b' S', RunLe prog (ptCost n) ⟨some .g0, b, S⟩ ⟨some .gh, b', S'⟩ ∧
      S' .ZA = (delimit (bitEncode ((i, i + 1, 0, 0) : ℕ × ℕ × ℕ × ℕ))).reverse ++ S .ZA ∧
      S' .I = cnt EmitSS.U (i + 1) ∧ Clean S' ∧
      ∀ j, j ≠ .ZA → j ≠ .I → ¬Scratch j → S' j = S j := by
  obtain ⟨hO, hA, hH, hT, hX, hD, hTmp⟩ := hS
  have r₀ := emitR_run (M := prog) (self := .g0) (next := .g1) (k := .un .O)
    (ys := tail (0, 0)) rfl b S
  set S₀ := update S (.un .O) (tail (0, 0) ++ S (.un .O)) with hS₀
  have r₁ := copyA_run (a := .I) (l₁ := .g1) (l₂ := .g2) (next := .g3) EmitSS.U rfl rfl
    (by decide) (by decide) i 0 b S₀ (by simp [hS₀, hI]) (by simp [hS₀, hA])
    (by simp [hS₀, hTmp])
  set S₁ := update S₀ (.un .A) (cnt EmitSS.U (i + 0)) with hS₁
  have r₂ := incr_run_cnt (M := prog) (self := .g3) (next := .bin .g1 (.emit .hv))
    (k := .un .A) (u := EmitSS.U) rfl false (S := S₁) (n := i + 0) (by simp [hS₁])
  set S₂ := update S₁ (.un .A) (cnt EmitSS.U (i + 0 + 1)) with hS₂
  obtain ⟨v₃, S₃, r₃, hO₃, hA₃, hH₃, hT₃, hf₃⟩ := conv_framed .g1 rfl (i + 0 + 1) (tail (0, 0))
    false S₂ (by simp [hS₂]) (by simp [hS₂, hS₁, hS₀, hH]) (by simp [hS₂, hS₁, hS₀, hT])
    (by simp [hS₂, hS₁, hS₀, hO])
  have h3S : ∀ j, j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → S₃ j = S j := by
    intro j hO' hA' hH' hT'
    rw [hf₃ j hA' hH' hT' hO']
    simp only [hS₂, hS₁, hS₀, Function.update_of_ne hA', Function.update_of_ne hO']
  have r₄ := copyA_run (a := .I) (l₁ := .g4) (l₂ := .g5) (next := .bin .g0 (.emit .hv)) EmitSS.U
    rfl rfl (by decide) (by decide) i 0 v₃ S₃
    (by rw [h3S .I (by decide) (by decide) (by decide) (by decide)]; exact hI)
    (by rw [hA₃]; rfl)
    (by rw [h3S .Tmp (by decide) (by decide) (by decide) (by decide)]; exact hTmp)
  set S₄ := update S₃ (.un .A) (cnt EmitSS.U (i + 0)) with hS₄
  obtain ⟨v₅, S₅, r₅, hO₅, hA₅, hH₅, hT₅, hf₅⟩ := conv_framed .g0 rfl (i + 0)
    (delimit (encodeNat (i + 0 + 1)) ++ tail (0, 0)) false S₄ (by simp [hS₄])
    (by simp [hS₄, hH₃]) (by simp [hS₄, hT₃]) (by simp [hS₄, hO₃])
  have h5S : ∀ j, j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → S₅ j = S j := by
    intro j hO' hA' hH' hT'
    rw [hf₅ j hA' hH' hT' hO']
    simp only [hS₄, Function.update_of_ne hA']
    exact h3S j hO' hA' hH' hT'
  set Tc := delimit (encodeNat (i + 0)) ++ (delimit (encodeNat (i + 0 + 1)) ++ tail (0, 0))
    with hTc
  obtain ⟨S₆, r₆, hO₆, hZ₆, hf₆⟩ := emitFrame_run (M := prog) (a := .un .O) (b := .ZA)
    (d := some) (g := id) (self := .g6) (next := .g7) rfl (by decide) id (fun _ => rfl) Tc []
    v₅ S₅ rfl (by simpa [hTc] using hO₅)
  have hI₆ : S₆ .I = cnt EmitSS.U i := by
    rw [hf₆ .I (by decide) (by decide), h5S .I (by decide) (by decide) (by decide) (by decide)]
    exact hI
  have r₇ := incr_run_cnt (M := prog) (self := .g7) (next := .gh) (k := .I) (u := EmitSS.U) rfl
    false (S := S₆) (n := i) hI₆
  set S₇ := update S₆ .I (cnt EmitSS.U (i + 1)) with hS₇
  have h7S : ∀ j, j ≠ .ZA → j ≠ .I → j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T →
      S₇ j = S j := by
    intro j hZ hI' hO' hA' hH' hT'
    rw [hS₇, Function.update_of_ne hI', hf₆ j hO' hZ]
    exact h5S j hO' hA' hH' hT'
  refine ⟨false, S₇, ?_, ?_, by simp [hS₇], ?_, ?_⟩
  · have hb := ((((((r₀.le le_rfl).trans (r₁.le le_rfl)).trans (r₂.le le_rfl)).trans r₃).trans
      (r₄.le le_rfl)).trans r₅).trans ((r₆.le le_rfl).trans (r₇.le le_rfl))
    refine hb.mono ?_
    have h1 : (encodeNat (i + 0 + 1)).length ≤ i + 1 := by
      simpa using EmitSS.encodeNat_length_le (i + 1)
    have h2 : (encodeNat (i + 0)).length ≤ i := by simpa using EmitSS.encodeNat_length_le i
    have h3 : (tail (0, 0)).length = 1 := by decide
    simp only [hTc, List.length_append, length_delimit, ptCost]
    omega
  · rw [hS₇, Function.update_of_ne (by decide), hZ₆, h5S .ZA (by decide) (by decide) (by decide)
      (by decide), bitEncode_code]
    simp [hTc]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS₇, Function.update_of_ne (by decide)]; exact hO₆
    · rw [hS₇, Function.update_of_ne (by decide), hf₆ _ (by decide) (by decide)]; exact hA₅
    · rw [hS₇, Function.update_of_ne (by decide), hf₆ _ (by decide) (by decide)]; exact hH₅
    · rw [hS₇, Function.update_of_ne (by decide), hf₆ _ (by decide) (by decide)]; exact hT₅
    · rw [h7S _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hX
    · rw [h7S _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD
    · rw [h7S _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hTmp
  · intro j hZ hI' hs
    exact h7S j hZ hI' (fun h => hs (Or.inl h)) (fun h => hs (Or.inr (Or.inl h)))
      (fun h => hs (Or.inr (Or.inr (Or.inl h)))) (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/- **The points.** From `gh` with `gl` points left and the counter `i` on `I`, the machine
frames the codes of the points `i, …, i + gl - 1`, reversed, onto `ZA` and goes to `gc0`. -/
theorem pts_run (n : ℕ) : ∀ (gl i : ℕ), i + gl = n → ∀ (b : Bool) (S : ∀ k, List (Γ k)),
    Clean S → S .Gl = cnt EmitSS.U gl → S .I = cnt EmitSS.U i →
    ∃ b' S', RunLe prog (gl * (ptCost n + 1) + 1) ⟨some .gh, b, S⟩ ⟨some .gc0, b', S'⟩ ∧
      S' .ZA = (framesP ((List.range' i gl).map fun u =>
        ((u, u + 1, 0, 0) : ℕ × ℕ × ℕ × ℕ))).reverse ++ S .ZA ∧
      S' .I = cnt EmitSS.U (i + gl) ∧ Clean S' ∧
      ∀ j, j ≠ .ZA → j ≠ .I → j ≠ .Gl → ¬Scratch j → S' j = S j := by
  intro gl
  induction gl with
  | zero =>
    intro i _ b S hS hGl hI
    have r₁ := decr_run_zero (M := prog) (self := .gh) (ifZero := .gc0) (ifPos := .g0) (k := .Gl)
      rfl b (S := S) (by simpa using hGl)
    exact ⟨_, S, r₁.le (by omega), by simp [framesP], by simpa using hI, hS,
      fun _ _ _ _ _ => rfl⟩
  | succ gl ih =>
    intro i hi b S hS hGl hI
    have r₁ := decr_run_cnt (M := prog) (self := .gh) (ifZero := .gc0) (ifPos := .g0) (k := .Gl)
      (u := EmitSS.U) rfl b (S := S) (n := gl) hGl
    set S₁ := update S .Gl (cnt EmitSS.U gl) with hS₁
    obtain ⟨b₂, S₂, r₂, hZ₂, hI₂, hc₂, hf₂⟩ := pt_run i n (by omega) _ S₁
      (clean_update hS .Gl (by simp [Scratch]) _) (by simp [hS₁, hI])
    obtain ⟨b₃, S₃, r₃, hZ₃, hI₃, hc₃, hf₃⟩ := ih (i + 1) (by omega) b₂ S₂ hc₂
      (by rw [hf₂ .Gl (by decide) (by decide) (by simp [Scratch])]; simp [hS₁]) hI₂
    refine ⟨b₃, S₃, ?_, ?_, by rw [hI₃]; congr 1; omega, hc₃, ?_⟩
    · have hb := ((r₁.le le_rfl).trans r₂).trans r₃
      refine hb.mono ?_
      nlinarith
    · rw [hZ₃, hZ₂, hS₁, Function.update_of_ne (by decide), List.range'_succ]
      simp [framesP, List.reverse_append]
    · intro j hZ hI' hGl' hs
      rw [hf₃ j hZ hI' hGl' hs, hf₂ j hZ hI' hs, hS₁, Function.update_of_ne hGl']


/- **The closing point.** From `gc0` with clean scratch stacks and the counter `n + 2` on `I`,
the machine frames the encoding of the code `(0, n + 2, 0, 0)`, reversed, onto `ZA` and goes to
`fin0`. -/
theorem close_run (n : ℕ) (b : Bool) (S : ∀ k, List (Γ k)) (hS : Clean S)
    (hI : S .I = cnt EmitSS.U (n + 2)) :
    ∃ b' S', RunLe prog (ptCost (n + 2)) ⟨some .gc0, b, S⟩ ⟨some .fin0, b', S'⟩ ∧
      S' .ZA = (delimit (bitEncode ((0, n + 2, 0, 0) : ℕ × ℕ × ℕ × ℕ))).reverse ++ S .ZA ∧
      Clean S' ∧ ∀ j, j ≠ .ZA → ¬Scratch j → S' j = S j := by
  obtain ⟨hO, hA, hH, hT, hX, hD, hTmp⟩ := hS
  have r₀ := emitR_run (M := prog) (self := .gc0) (next := .gc1) (k := .un .O)
    (ys := tail (0, 0)) rfl b S
  set S₀ := update S (.un .O) (tail (0, 0) ++ S (.un .O)) with hS₀
  have r₁ := copyA_run (a := .I) (l₁ := .gc1) (l₂ := .gc2) (next := .bin .gc (.emit .hv))
    EmitSS.U rfl rfl (by decide) (by decide) (n + 2) 0 b S₀ (by simp [hS₀, hI])
    (by simp [hS₀, hA]) (by simp [hS₀, hTmp])
  set S₁ := update S₀ (.un .A) (cnt EmitSS.U (n + 2 + 0)) with hS₁
  obtain ⟨v₂, S₂, r₂, hO₂, hA₂, hH₂, hT₂, hf₂⟩ := conv_framed .gc rfl (n + 2 + 0) (tail (0, 0))
    false S₁ (by simp [hS₁]) (by simp [hS₁, hS₀, hH]) (by simp [hS₁, hS₀, hT])
    (by simp [hS₁, hS₀, hO])
  have h2S : ∀ j, j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → S₂ j = S j := by
    intro j hO' hA' hH' hT'
    rw [hf₂ j hA' hH' hT' hO']
    simp only [hS₁, hS₀, Function.update_of_ne hA', Function.update_of_ne hO']
  have r₃ := emitR_run (M := prog) (self := .gc3) (next := .gc4) (k := .un .O)
    (ys := delimit (encodeNat 0)) rfl v₂ S₂
  set S₃ := update S₂ (.un .O) (delimit (encodeNat 0) ++ S₂ (.un .O)) with hS₃
  set Tc := delimit (encodeNat 0) ++ (delimit (encodeNat (n + 2 + 0)) ++ tail (0, 0)) with hTc
  obtain ⟨S₄, r₄, hO₄, hZ₄, hf₄⟩ := emitFrame_run (M := prog) (a := .un .O) (b := .ZA)
    (d := some) (g := id) (self := .gc4) (next := .fin0) rfl (by decide) id (fun _ => rfl) Tc []
    v₂ S₃ rfl (by simp [hS₃, hO₂, hTc])
  have h4S : ∀ j, j ≠ .ZA → j ≠ .un .O → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → S₄ j = S j := by
    intro j hZ hO' hA' hH' hT'
    rw [hf₄ j hO' hZ, hS₃, Function.update_of_ne hO']
    exact h2S j hO' hA' hH' hT'
  refine ⟨false, S₄, ?_, ?_, ?_, ?_⟩
  · have hb := (((r₀.le le_rfl).trans (r₁.le le_rfl)).trans r₂).trans
      ((r₃.le le_rfl).trans (r₄.le le_rfl))
    refine hb.mono ?_
    have h1 : (encodeNat (n + 2 + 0)).length ≤ n + 2 := by
      simpa using EmitSS.encodeNat_length_le (n + 2)
    have h3 : (tail (0, 0)).length = 1 := by decide
    have h4 : (encodeNat 0).length = 0 := by decide
    simp only [hTc, List.length_append, length_delimit, ptCost]
    omega
  · rw [hZ₄, hS₃, Function.update_of_ne (by decide),
      h2S .ZA (by decide) (by decide) (by decide) (by decide), bitEncode_code]
    simp [hTc]
  · refine ⟨hO₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf₄ _ (by decide) (by decide), hS₃, Function.update_of_ne (by decide)]; exact hA₂
    · rw [hf₄ _ (by decide) (by decide), hS₃, Function.update_of_ne (by decide)]; exact hH₂
    · rw [hf₄ _ (by decide) (by decide), hS₃, Function.update_of_ne (by decide)]; exact hT₂
    · rw [h4S _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hX
    · rw [h4S _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD
    · rw [h4S _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hTmp
  · intro j hZ hs
    exact h4S j hZ (fun h => hs (Or.inl h)) (fun h => hs (Or.inr (Or.inl h)))
      (fun h => hs (Or.inr (Or.inr (Or.inl h)))) (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-! ### The output -/

/-- The cost bound of writing the output. -/
def finCost (K FO FP : ℕ) : ℕ := 711 * K + 4 * FO + 4 * FP + 400

/- **Writing the output.** From `fin0` with the counter `K` on `Kc`, the reversed frames `FO`
on `ZR` and `FP` on `ZA`, and clean scratch stacks with `W` empty, the machine halts with
`delimit FP ++ (delimit FO ++ encodeNat K)` on `un O`. -/
theorem fin_run (K : ℕ) (FO FP : List Bool) (b : Bool) (S : ∀ k, List (Γ k)) (hS : Clean S)
    (hK : S .Kc = cnt EmitSS.U K) (hZR : S .ZR = FO.reverse) (hZA : S .ZA = FP.reverse)
    (hW : S .W = []) :
    ∃ b' S', RunLe prog (finCost K FO.length FP.length) ⟨some .fin0, b, S⟩
        ⟨some .done, b', S'⟩ ∧
      S' (.un .O) = delimit FP ++ (delimit FO ++ encodeNat K) := by
  obtain ⟨hO, hA, hH, hT, hX, hD, hTmp⟩ := hS
  have r₁ := xfer_run (M := prog) (self := .fin0) (next := .bin .k (.emit .hv)) (k := .Kc)
    (ps := [⟨.un .A, EmitSS.U⟩]) rfl (single_nodupKeys EmitSS.U) (by simp) EmitSS.U K b S hK
  set S₁ := addU [⟨.un .A, EmitSS.U⟩] K (update S .Kc []) with hS₁
  have hS₁ne : ∀ j, j ≠ .un .A → j ≠ .Kc → S₁ j = S j := by
    intro j hjA hjK
    rw [hS₁, addU_single_ne _ _ _ hjA, Function.update_of_ne hjK]
  obtain ⟨v₂, S₂, r₂, hO₂, -, -, -, -, hf₂⟩ := conv_raw .k rfl K [] _ S₁
    (by rw [hS₁, addU_single_self, Function.update_of_ne (by decide), hA, List.append_nil])
    (by rw [hS₁ne _ (by decide) (by decide)]; exact hH)
    (by rw [hS₁ne _ (by decide) (by decide)]; exact hT)
    (by rw [hS₁ne _ (by decide) (by decide)]; exact hO)
    (by rw [hS₁ne _ (by decide) (by decide)]; exact hX)
  have h2S : ∀ j, j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .un .O → j ≠ .un .X → j ≠ .Kc →
      S₂ j = S j := fun j hA' hH' hT' hO' hX' hK' =>
    (hf₂ j hA' hH' hT' hO' hX').trans (hS₁ne j hA' hK')
  -- `ZR` onto `W`
  obtain ⟨v₃, S₃, r₃, hZ₃, hW₃, hf₃⟩ := moveB_run (M := prog) (a := .ZR) (b := .W)
    (d := some) (g := id) (self := .fin1) (next := .fin2) rfl (by decide) FO.reverse FO.reverse []
    v₂ S₂ (by rw [h2S .ZR (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hZR, List.append_nil]) (by simp [IsBitBlock]) rfl
  have hW₃' : S₃ .W = FO := by
    rw [hW₃, h2S .W (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hW]
    simp
  -- frame `W` onto `D`
  obtain ⟨S₄, r₄, hW₄, hD₄, hf₄⟩ := emitFrame_run (M := prog) (a := .W) (b := .D) (d := some)
    (g := id) (self := .fin2) (next := .fin3) rfl (by decide) id (fun _ => rfl) FO [] v₃ S₃ rfl
    (by simpa using hW₃')
  have hD₄' : S₄ .D = (delimit FO).reverse := by
    rw [hD₄, hf₃ .D (by decide) (by decide),
      h2S .D (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hD]
    simp
  -- `D` onto `un O`
  obtain ⟨v₅, S₅, r₅, hD₅, hO₅, hf₅⟩ := moveB_run (M := prog) (a := .D) (b := .un .O)
    (d := some) (g := id) (self := .fin3) (next := .fin4) rfl (by decide)
    (delimit FO).reverse (delimit FO).reverse [] false S₄ (by simpa using hD₄')
    (by simp [IsBitBlock]) rfl
  have hO₅' : S₅ (.un .O) = delimit FO ++ encodeNat K := by
    rw [hO₅, hf₄ _ (by decide) (by decide), hf₃ _ (by decide) (by decide), hO₂]
    simp
  -- `ZA` onto `W`
  obtain ⟨v₆, S₆, r₆, hZ₆, hW₆, hf₆⟩ := moveB_run (M := prog) (a := .ZA) (b := .W)
    (d := some) (g := id) (self := .fin4) (next := .fin5) rfl (by decide) FP.reverse FP.reverse []
    v₅ S₅ (by
      rw [hf₅ _ (by decide) (by decide), hf₄ _ (by decide) (by decide),
        hf₃ _ (by decide) (by decide),
        h2S .ZA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZA,
        List.append_nil]) (by simp [IsBitBlock]) rfl
  have hW₆' : S₆ .W = FP := by
    rw [hW₆, hf₅ _ (by decide) (by decide), hW₄]
    simp
  -- frame `W` onto `D`
  obtain ⟨S₇, r₇, hW₇, hD₇, hf₇⟩ := emitFrame_run (M := prog) (a := .W) (b := .D) (d := some)
    (g := id) (self := .fin5) (next := .fin6) rfl (by decide) id (fun _ => rfl) FP [] v₆ S₆ rfl
    (by simpa using hW₆')
  have hD₇' : S₇ .D = (delimit FP).reverse := by
    rw [hD₇, hf₆ .D (by decide) (by decide), hD₅]
    simp
  -- `D` onto `un O`
  obtain ⟨v₈, S₈, r₈, hD₈, hO₈, hf₈⟩ := moveB_run (M := prog) (a := .D) (b := .un .O)
    (d := some) (g := id) (self := .fin6) (next := .done) rfl (by decide)
    (delimit FP).reverse (delimit FP).reverse [] false S₇ (by simpa using hD₇')
    (by simp [IsBitBlock]) rfl
  refine ⟨v₈, S₈, ?_, ?_⟩
  · have hb := (((((((r₁.le le_rfl).trans r₂).trans (r₃.le le_rfl)).trans (r₄.le le_rfl)).trans
      (r₅.le le_rfl)).trans (r₆.le le_rfl)).trans (r₇.le le_rfl)).trans (r₈.le le_rfl)
    refine hb.mono ?_
    simp only [List.length_reverse, length_delimit, finCost]
    omega
  · rw [hO₈, hf₇ _ (by decide) (by decide), hf₆ _ (by decide) (by decide), hO₅']
    simp

/-! ### Reading the input -/

/- **Reading a number in unary.** -/
theorem read_run (c : K) (self next : Lab) (a : Γ c) (hcX : c ≠ .X)
    (hprog : prog self = readU c a self next) :
    ∀ (r : List Bool) (v : Bool) (St : ∀ k, List (Γ k)), St .X = r.map Sym.bit →
      match readUnaryLength r with
      | some (u, r') => ∃ v' S', Run prog (u + 1) ⟨some self, v, St⟩ ⟨some next, v', S'⟩ ∧
          S' .X = r'.map Sym.bit ∧ S' c = cnt a u ++ St c ∧ ∀ j, j ≠ .X → j ≠ c → S' j = St j
      | none => ∃ v' S', Run prog (r.length + 1) ⟨some self, v, St⟩ ⟨some .done, v', S'⟩ ∧
          ∀ j, j ≠ .X → j ≠ c → S' j = St j := by
  intro r
  induction r with
  | nil =>
    intro v St hX
    have hstep : TM2.stepAux (prog self) v St = ⟨some .done, true, St⟩ := by
      simp [hprog, readU, TM2.stepAux, hX]
    exact ⟨true, St, Run.single hstep, fun _ _ _ => rfl⟩
  | cons b r ih =>
    intro v St hX
    cases b with
    | false =>
      have hstep : TM2.stepAux (prog self) v St =
          ⟨some next, false, update St .X (r.map Sym.bit)⟩ := by
        simp [hprog, readU, TM2.stepAux, hX]
      exact ⟨false, update St .X (r.map Sym.bit), Run.single hstep, Function.update_self _ _ _,
        by simp [Function.update_of_ne hcX], fun j hjX _ => Function.update_of_ne hjX _ _⟩
    | true =>
      set S1 := update (update St .X (r.map Sym.bit)) c (a :: St c) with hS1
      have hstep : TM2.stepAux (prog self) v St = ⟨some self, true, S1⟩ := by
        simp [hS1, hprog, readU, TM2.stepAux, hX, Function.update_of_ne hcX]
      have h1 : TM2.step prog ⟨some self, v, St⟩ = some ⟨some self, true, S1⟩ := by
        simp [TM2.step, hstep]
      have hS1X : S1 .X = r.map Sym.bit := by
        simp [hS1, Function.update_of_ne hcX.symm]
      have hframe : ∀ S' : ∀ k, List (Γ k), (∀ j, j ≠ .X → j ≠ c → S' j = S1 j) →
          ∀ j, j ≠ .X → j ≠ c → S' j = St j := by
        intro S' hfr j hjX hjc
        rw [hfr j hjX hjc, hS1, Function.update_of_ne hjc _ _, Function.update_of_ne hjX _ _]
      have hread : readUnaryLength (true :: r) =
          (readUnaryLength r).map fun res => (res.1 + 1, res.2) := rfl
      have ih' := ih true S1 hS1X
      rw [hread]
      rcases hr : readUnaryLength r with _ | ⟨u, r'⟩ <;> rw [hr] at ih'
      · obtain ⟨v', S', hrun, hfr⟩ := ih'
        exact ⟨v', S', Run.head h1 hrun, hframe S' hfr⟩
      · obtain ⟨v', S', hrun, hX', hc', hfr⟩ := ih'
        refine ⟨v', S', Run.head h1 hrun, hX', ?_, hframe S' hfr⟩
        rw [hc', hS1, Function.update_self, cnt_succ]
        simp only [cnt]
        rw [List.append_cons, ← List.replicate_succ', List.replicate_succ, List.cons_append]


/- **Reading a number in unary, two units per unit.** -/
theorem read2_run (c : K) (self next : Lab) (a : Γ c) (hcX : c ≠ .X)
    (hprog : prog self = readU2 c a self next) :
    ∀ (r : List Bool) (v : Bool) (St : ∀ k, List (Γ k)), St .X = r.map Sym.bit →
      match readUnaryLength r with
      | some (u, r') => ∃ v' S', Run prog (u + 1) ⟨some self, v, St⟩ ⟨some next, v', S'⟩ ∧
          S' .X = r'.map Sym.bit ∧ S' c = cnt a (2 * u) ++ St c ∧
          ∀ j, j ≠ .X → j ≠ c → S' j = St j
      | none => ∃ v' S', Run prog (r.length + 1) ⟨some self, v, St⟩ ⟨some .done, v', S'⟩ ∧
          ∀ j, j ≠ .X → j ≠ c → S' j = St j := by
  intro r
  induction r with
  | nil =>
    intro v St hX
    have hstep : TM2.stepAux (prog self) v St = ⟨some .done, true, St⟩ := by
      simp [hprog, readU2, TM2.stepAux, hX]
    exact ⟨true, St, Run.single hstep, fun _ _ _ => rfl⟩
  | cons b r ih =>
    intro v St hX
    cases b with
    | false =>
      have hstep : TM2.stepAux (prog self) v St =
          ⟨some next, false, update St .X (r.map Sym.bit)⟩ := by
        simp [hprog, readU2, TM2.stepAux, hX]
      exact ⟨false, update St .X (r.map Sym.bit), Run.single hstep, Function.update_self _ _ _,
        by simp [Function.update_of_ne hcX], fun j hjX _ => Function.update_of_ne hjX _ _⟩
    | true =>
      set S1 := update (update St .X (r.map Sym.bit)) c (a :: a :: St c) with hS1
      have hstep : TM2.stepAux (prog self) v St = ⟨some self, true, S1⟩ := by
        simp [hS1, hprog, readU2, TM2.stepAux, hX, Function.update_of_ne hcX]
      have h1 : TM2.step prog ⟨some self, v, St⟩ = some ⟨some self, true, S1⟩ := by
        simp [TM2.step, hstep]
      have hS1X : S1 .X = r.map Sym.bit := by
        simp [hS1, Function.update_of_ne hcX.symm]
      have hframe : ∀ S' : ∀ k, List (Γ k), (∀ j, j ≠ .X → j ≠ c → S' j = S1 j) →
          ∀ j, j ≠ .X → j ≠ c → S' j = St j := by
        intro S' hfr j hjX hjc
        rw [hfr j hjX hjc, hS1, Function.update_of_ne hjc _ _, Function.update_of_ne hjX _ _]
      have hread : readUnaryLength (true :: r) =
          (readUnaryLength r).map fun res => (res.1 + 1, res.2) := rfl
      have ih' := ih true S1 hS1X
      rw [hread]
      rcases hr : readUnaryLength r with _ | ⟨u, r'⟩ <;> rw [hr] at ih'
      · obtain ⟨v', S', hrun, hfr⟩ := ih'
        exact ⟨v', S', Run.head h1 hrun, hframe S' hfr⟩
      · obtain ⟨v', S', hrun, hX', hc', hfr⟩ := ih'
        refine ⟨v', S', Run.head h1 hrun, hX', ?_, hframe S' hfr⟩
        rw [hc', hS1, Function.update_self, show 2 * (u + 1) = 2 * u + 1 + 1 by ring]
        simp only [cnt, List.replicate_succ', List.append_assoc, List.singleton_append]
        rfl

theorem se_nil (v : Bool) (S : ∀ k, List (Γ k)) (hX : S .X = []) :
    Run prog 1 ⟨some .se, v, S⟩ ⟨some .vi0, true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, hX])

theorem se_cons (v : Bool) (S : ∀ k, List (Γ k)) (x : Γ .X) (t : List (Γ .X))
    (hX : S .X = x :: t) : Run prog 1 ⟨some .se, v, S⟩ ⟨some .done, false, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, hX])

theorem addU_nil (i : ℕ) (S : ∀ k, List (Γ k)) : addU ([] : List (Σ k, Γ k)) i S = S := by
  funext k
  rfl

/-! ### The scan is the edge list -/

theorem filter_range_reverse (i : ℕ) : ∀ n : ℕ,
    (List.range n).reverse.filter (fun j => decide (i < j)) =
      (List.range (n - 1 - i)).reverse.map fun t => i + t + 1
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filter_cons, filter_range_reverse i n]
    rcases lt_or_ge i n with h | h
    · rw [ite_eq_left (by simpa using h), show n + 1 - 1 - i = (n - 1 - i) + 1 by omega,
        List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
      congr 1
      omega
    · rw [ite_eq_right (by simpa using h), show n + 1 - 1 - i = 0 by omega,
        show n - 1 - i = 0 by omega]

theorem rowsPairs_zero (n : ℕ) : rowsPairs 0 n = pairs n := by
  unfold rowsPairs pairs
  apply List.flatMap_congr
  intro i _
  rw [Nat.zero_add, rowPairs, filter_range_reverse, List.map_map]
  rfl

theorem filter_eq_scan : ∀ (l : List (ℕ × ℕ)) (bs : List Bool), l.Nodup →
    bs.length = l.length → ∀ (f : ℕ × ℕ → Bool),
    (∀ x ∈ l, f x = ((l.zip bs).lookup x).getD false) → l.filter f = scan l bs
  | [], bs, _, h, _, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero (by simpa using h)
    rfl
  | a :: l, bs, hnd, h, f, hf => by
    obtain ⟨b, bs', rfl⟩ : ∃ b bs', bs = b :: bs' := by
      cases bs with
      | nil => simp at h
      | cons b bs' => exact ⟨b, bs', rfl⟩
    rw [List.nodup_cons] at hnd
    have ha : f a = b := by simpa [List.lookup] using hf a List.mem_cons_self
    have ht : ∀ x ∈ l, f x = ((l.zip bs').lookup x).getD false := by
      intro x hx
      have hxa : x ≠ a := fun h' => hnd.1 (h' ▸ hx)
      have := hf x (List.mem_cons_of_mem a hx)
      have hb : (x == a) = false := by simpa using hxa
      simpa [List.lookup, hb] using this
    rw [List.filter_cons, scan_cons, ha,
      filter_eq_scan l bs' hnd.2 (by simpa using h) f ht]
    cases b <;> rfl

/- **The scan of the pair bits is the edge list.** -/
theorem scan_eq_edges {n : ℕ} {bits : List Bool} (h : bits.length = (pairs n).length) :
    scan (rowsPairs 0 n) bits = CircularReduction.edges n bits := by
  rw [rowsPairs_zero, CircularReduction.edges]
  symm
  apply filter_eq_scan _ _ (pairs_nodup n) h
  rintro ⟨i, j⟩ hij
  rw [mem_pairs] at hij
  simp only [adjBits, min_eq_left hij.1.le, max_eq_right hij.1.le]

/-! ### Sizes of the encodings -/

theorem length_bitEncode_wcode_le {n a b c₁ c₂ w : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n + 1)
    (hc₁ : c₁ ≤ 2) (hc₂ : c₂ ≤ 2) (hw : w ≤ n + 2) :
    (bitEncode (((a, b, c₁, c₂), w) : (ℕ × ℕ × ℕ × ℕ) × ℕ)).length ≤ 9 * n + 40 := by
  rw [bitEncode_wcode]
  have h1 := EmitSS.encodeNat_length_le a
  have h2 := EmitSS.encodeNat_length_le b
  have h3 := EmitSS.encodeNat_length_le c₁
  have h4 := EmitSS.encodeNat_length_le c₂
  have h5 := EmitSS.encodeNat_length_le w
  simp only [List.length_append, length_delimit, tail]
  omega

theorem length_frames_le {l : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)} {B : ℕ}
    (h : ∀ c ∈ l, (bitEncode c).length ≤ B) : (frames l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [frames]
  | cons c l ih =>
    have hc := h c List.mem_cons_self
    have ih' := ih fun c' hc' => h c' (List.mem_cons_of_mem c hc')
    simp only [frames, List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons] at ih' ⊢
    nlinarith

theorem length_framesP_le {l : List (ℕ × ℕ × ℕ × ℕ)} {B : ℕ}
    (h : ∀ c ∈ l, (bitEncode c).length ≤ B) : (framesP l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [framesP]
  | cons c l ih =>
    have hc := h c List.mem_cons_self
    have ih' := ih fun c' hc' => h c' (List.mem_cons_of_mem c hc')
    simp only [framesP, List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons] at ih' ⊢
    nlinarith

theorem length_edges_le (n : ℕ) (bits : List Bool) :
    (CircularReduction.edges n bits).length ≤ n * n := by
  have h1 : (CircularReduction.edges n bits).length ≤ (pairs n).length := List.length_filter_le _ _
  have h2 := two_mul_length_pairs n
  have h3 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  omega

/- **The rows run out of bits.** From `rh` with fewer bits on `X` than the pairs of the rows left,
the machine halts with `un O` empty. -/
theorem rows_bad (n : ℕ) : ∀ (rr i : ℕ), i + rr = n → ∀ (bs : List Bool),
    bs.length < (rowsPairs i rr).length → ∀ (kc : ℕ) (v : Bool) (S : ∀ k, List (Γ k)),
    Clean S → S .Rows = cnt EmitSS.U rr → S .I = cnt EmitSS.U i → S .N = cnt EmitSS.U n →
    S .Kc = cnt EmitSS.U kc → S .R = [] → S .X = bs.map Sym.bit →
    ∃ v' S', RunLe prog (rr * rowCost n + 1) ⟨some .rh, v, S⟩ ⟨some .done, v', S'⟩ ∧
      S' (.un .O) = [] := by
  intro rr
  induction rr with
  | zero => intro i _ bs hbs; simp [rowsPairs] at hbs
  | succ rr ih =>
    intro i hn bs hbs kc v S hS hRows hI hN hK hR hX
    rw [rowsPairs_succ, List.length_append, length_rowPairs] at hbs
    have r₁ := decr_run_cnt (M := prog) (self := .rh) (ifZero := .se) (ifPos := .rc0) (k := .Rows)
      (u := EmitSS.U) rfl v (S := S) (n := rr) hRows
    set S₁ := update S .Rows (cnt EmitSS.U rr) with hS₁
    have r₂ := copy_run (M := prog) (a := .Rows) (c := .R) (t := .Tmp) (ua := EmitSS.U)
      (uc := EmitSS.U) (ut := EmitSS.U) (l₁ := .rc0) (l₂ := .rc1) (next := .bl) rfl rfl
      (by decide) (by decide) (by decide) rr 0 (Flag.tag true) S₁ (by simp [hS₁])
      (by simp [hS₁, hR])
      (by simp [hS₁, hS.2.2.2.2.2.2])
    set S₂ := update S₁ .R (cnt EmitSS.U (rr + 0)) with hS₂
    have hc₂ : Clean S₂ :=
      clean_update (clean_update hS .Rows (by simp [Scratch]) _) .R (by simp [Scratch]) _
    have hrr : rr ≤ n := by omega
    rcases lt_or_ge bs.length rr with hlt | hge
    · obtain ⟨v₃, S₃, r₃, hO₃⟩ := bits_bad i n (by omega) rr hrr bs hlt kc false S₂ hc₂
        (by simp [hS₂, hS₁, hI]) (by simp [hS₂]) (by simp [hS₂, hS₁, hN])
        (by simp [hS₂, hS₁, hK]) (by simp [hS₂, hS₁, hX])
      refine ⟨v₃, S₃, ?_, hO₃⟩
      have hb := ((r₁.le le_rfl).trans (r₂.le le_rfl)).trans r₃
      refine hb.mono ?_
      have hmul := Nat.mul_le_mul_right (edge3Cost n + 3) hrr
      have h2 : n * (edge3Cost n + 3) + 2 * n + 5 ≤
          (rr + 1) * (n * (edge3Cost n + 3) + 2 * n + 5) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos rr)
      simp only [rowCost]
      omega
    · obtain ⟨bs₁, bs₂, rfl, hbs₁⟩ : ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧ bs₁.length = rr :=
        ⟨bs.take rr, bs.drop rr, (List.take_append_drop _ _).symm, by simp; omega⟩
      have hbs₂ : bs₂.length < (rowsPairs (i + 1) rr).length := by
        simp at hbs; omega
      obtain ⟨v₃, S₃, r₃, hX₃, hR₃, -, hK₃, hc₃, hf₃⟩ := bits_run i n (by omega) rr hrr
        bs₁ bs₂ hbs₁ kc false S₂ hc₂ (by simp [hS₂, hS₁, hI]) (by simp [hS₂])
        (by simp [hS₂, hS₁, hN]) (by simp [hS₂, hS₁, hK]) (by simp [hS₂, hS₁, hX])
      have hI₃ : S₃ .I = cnt EmitSS.U i := by
        rw [hf₃ .I (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [hS₂, hS₁, hI]
      have r₄ := re_run v₃ S₃ i hI₃
      set S₄ := update S₃ .I (cnt EmitSS.U (i + 1)) with hS₄
      obtain ⟨v₅, S₅, r₅, hO₅⟩ := ih (i + 1) (by omega) bs₂ hbs₂ _ v₃ S₄
        (clean_update hc₃ .I (by simp [Scratch]) _)
        (by rw [hS₄, Function.update_of_ne (by decide), hf₃ .Rows (by decide) (by decide)
          (by decide) (by decide) (by decide)]; simp [hS₂, hS₁])
        (by simp [hS₄])
        (by rw [hS₄, Function.update_of_ne (by decide), hf₃ .N (by decide) (by decide)
          (by decide) (by decide) (by decide)]; simp [hS₂, hS₁, hN])
        (by rw [hS₄, Function.update_of_ne (by decide)]; exact hK₃)
        (by rw [hS₄, Function.update_of_ne (by decide)]; exact hR₃)
        (by rw [hS₄, Function.update_of_ne (by decide)]; exact hX₃)
      refine ⟨v₅, S₅, ?_, hO₅⟩
      have hb := ((((r₁.le le_rfl).trans (r₂.le le_rfl)).trans r₃).trans (r₄.le le_rfl)).trans r₅
      refine hb.mono ?_
      have hmul := Nat.mul_le_mul_right (edge3Cost n + 3) hrr
      simp only [rowCost]
      nlinarith

/-! ### After the scan -/

theorem length_bitEncode_pt_le {n i : ℕ} (hi : i < n) :
    (bitEncode ((i, i + 1, 0, 0) : ℕ × ℕ × ℕ × ℕ)).length ≤ 4 * n + 5 := by
  rw [bitEncode_code]
  have h1 := EmitSS.encodeNat_length_le i
  have h2 := EmitSS.encodeNat_length_le (i + 1)
  have h3 : (tail (0, 0)).length = 1 := by decide
  simp only [List.length_append, length_delimit]
  omega

theorem length_bitEncode_close_le (n : ℕ) :
    (bitEncode ((0, n + 2, 0, 0) : ℕ × ℕ × ℕ × ℕ)).length ≤ 4 * (n + 2) + 5 := by
  rw [bitEncode_code]
  have h1 : (encodeNat 0).length = 0 := by decide
  have h2 := EmitSS.encodeNat_length_le (n + 2)
  have h3 : (tail (0, 0)).length = 1 := by decide
  simp only [List.length_append, length_delimit]
  omega

theorem length_frames_vtx_le (n : ℕ) {Es : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)}
    (hEs : ∀ c ∈ Es, (bitEncode c).length ≤ 9 * n + 40) :
    (frames (Es ++ CircularReduction.vertexCodes n)).length ≤
      (Es.length + n) * (18 * n + 81) := by
  have h := length_frames_le (l := Es ++ CircularReduction.vertexCodes n) (B := 9 * n + 40) (by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hEs c hc
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
      have hv' := List.mem_range.1 hv
      exact length_bitEncode_wcode_le (by omega) (by omega) (by omega) (by omega) (by omega))
  have hl : (Es ++ CircularReduction.vertexCodes n).length = Es.length + n := by
    simp [CircularReduction.vertexCodes]
  rw [hl] at h
  calc _ ≤ (Es.length + n) * (2 * (9 * n + 40) + 1) := h
    _ = (Es.length + n) * (18 * n + 81) := by ring

theorem length_framesP_genome_le (n : ℕ) :
    (framesP (CircularReduction.genomeCodes n)).length ≤ (n + 3) * (8 * n + 27) := by
  have h := length_framesP_le (l := CircularReduction.genomeCodes n) (B := 4 * (n + 2) + 5) (by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      exact length_bitEncode_pt_le (List.mem_range.1 hi)
    · rw [List.mem_singleton.1 hc]
      exact length_bitEncode_close_le n)
  have hl : (CircularReduction.genomeCodes n).length = n + 3 := by
    simp [CircularReduction.genomeCodes]
  rw [hl] at h
  calc _ ≤ (n + 3) * (2 * (4 * (n + 2) + 5) + 1) := h
    _ = (n + 3) * (8 * n + 27) := by ring

/-- The cost bound after the scan. -/
def tailCost (n K E : ℕ) : ℕ :=
  1 + (n + 1) + (2 * n + 2) + (n * (vtxCost n + 1) + 1) + (n + 1) + (2 * n + 2) + 2 +
    ((n + 2) * (ptCost (n + 2) + 1) + 1) + ptCost (n + 2) +
    finCost K ((E + n) * (18 * n + 81)) ((n + 3) * (8 * n + 27))

/- **After the scan.** From `se` with the input used up, the counter `n` on `I` and `N`, the
bound `K` on `Kc` and the reversed frames of the edge codes `Es` on `ZR`, the machine writes the
vertex codes and the points of the circular genome and halts with the output on `un O`. -/
theorem tail_run (n K : ℕ) (Es : List ((ℕ × ℕ × ℕ × ℕ) × ℕ))
    (hEs : ∀ c ∈ Es, (bitEncode c).length ≤ 9 * n + 40) (b : Bool) (S : ∀ k, List (Γ k))
    (hS : Clean S) (hX : S .X = []) (hI : S .I = cnt EmitSS.U n) (hN : S .N = cnt EmitSS.U n)
    (hK : S .Kc = cnt EmitSS.U K) (hZR : S .ZR = (frames Es).reverse) (hZA : S .ZA = [])
    (hW : S .W = []) (hVl : S .Vl = []) (hGl : S .Gl = []) :
    ∃ b' S', RunLe prog (tailCost n K Es.length) ⟨some .se, b, S⟩ ⟨some .done, b', S'⟩ ∧
      S' (.un .O) = delimit (framesP (CircularReduction.genomeCodes n)) ++
        (delimit (frames (Es ++ CircularReduction.vertexCodes n)) ++ encodeNat K) := by
  have r₁ := se_nil b S hX
  -- empty `I`
  have r₂ := xfer_run (M := prog) (self := .vi0) (next := .vi1) (k := .I) (ps := []) rfl
    List.nodupKeys_nil (by simp) EmitSS.U n true S hI
  rw [addU_nil] at r₂
  set S₂ := update S .I [] with hS₂
  -- copy `N` into `Vl`
  have r₃ := copy_run (M := prog) (a := .N) (c := .Vl) (t := .Tmp) (ua := EmitSS.U)
    (uc := EmitSS.U) (ut := EmitSS.U) (l₁ := .vi1) (l₂ := .vi2) (next := .vh) rfl rfl
    (by decide) (by decide) (by decide) n 0 (Flag.tag false) S₂ (by simp [hS₂, hN])
    (by simp [hS₂, hVl])
    (by simp [hS₂, hS.2.2.2.2.2.2])
  set S₃ := update S₂ .Vl (cnt EmitSS.U (n + 0)) with hS₃
  have hc₃ : Clean S₃ :=
    clean_update (clean_update hS .I (by simp [Scratch]) _) .Vl (by simp [Scratch]) _
  obtain ⟨b₄, S₄, r₄, hZ₄, hI₄, hc₄, hf₄⟩ := vtxs_run n n 0 (by omega) false S₃ hc₃
    (by simp [hS₃]) (by simp [hS₃, hS₂])
  have h4 : ∀ j, j ≠ .ZR → j ≠ .I → j ≠ .Vl → ¬Scratch j → S₄ j = S j := by
    intro j hZ hI' hV hs
    rw [hf₄ j hZ hI' hV hs, hS₃, Function.update_of_ne hV, hS₂, Function.update_of_ne hI']
  -- empty `I`
  have r₅ := xfer_run (M := prog) (self := .gi0) (next := .gi1) (k := .I) (ps := []) rfl
    List.nodupKeys_nil (by simp) EmitSS.U (0 + n) b₄ S₄ hI₄
  rw [addU_nil] at r₅
  set S₅ := update S₄ .I [] with hS₅
  -- copy `N` into `Gl` and add `2`
  have r₆ := copy_run (M := prog) (a := .N) (c := .Gl) (t := .Tmp) (ua := EmitSS.U)
    (uc := EmitSS.U) (ut := EmitSS.U) (l₁ := .gi1) (l₂ := .gi2) (next := .gi3) rfl rfl
    (by decide) (by decide) (by decide) n 0 (Flag.tag false) S₅
    (by rw [hS₅, Function.update_of_ne (by decide), h4 .N (by decide) (by decide) (by decide)
      (by simp [Scratch])]; exact hN)
    (by rw [hS₅, Function.update_of_ne (by decide), h4 .Gl (by decide) (by decide) (by decide)
      (by simp [Scratch])]; exact hGl)
    (by simp [hS₅, hc₄.2.2.2.2.2.2])
  set S₆ := update S₅ .Gl (cnt EmitSS.U (n + 0)) with hS₆
  have r₆a := incr_run_cnt (M := prog) (self := .gi3) (next := .gi4) (k := .Gl) (u := EmitSS.U)
    rfl false (S := S₆) (n := n + 0) (by simp [hS₆])
  set S₆a := update S₆ .Gl (cnt EmitSS.U (n + 0 + 1)) with hS₆a
  have r₆b := incr_run_cnt (M := prog) (self := .gi4) (next := .gh) (k := .Gl) (u := EmitSS.U)
    rfl false (S := S₆a) (n := n + 0 + 1) (by simp [hS₆a])
  set S₆b := update S₆a .Gl (cnt EmitSS.U (n + 0 + 1 + 1)) with hS₆b
  have h6 : ∀ j, j ≠ .Gl → j ≠ .I → S₆b j = S₄ j := by
    intro j hG hI'
    rw [hS₆b, Function.update_of_ne hG, hS₆a, Function.update_of_ne hG, hS₆,
      Function.update_of_ne hG, hS₅, Function.update_of_ne hI']
  have hc₆ : Clean S₆b :=
    clean_update (clean_update (clean_update (clean_update hc₄ .I (by simp [Scratch]) _) .Gl
      (by simp [Scratch]) _) .Gl (by simp [Scratch]) _) .Gl (by simp [Scratch]) _
  obtain ⟨b₇, S₇, r₇, hZ₇, hI₇, hc₇, hf₇⟩ := pts_run (n + 2) (n + 2) 0 (by omega) false S₆b hc₆
    (by rw [hS₆b, Function.update_self]) (by simp [hS₆b, hS₆a, hS₆, hS₅])
  obtain ⟨b₈, S₈, r₈, hZ₈, hc₈, hf₈⟩ := close_run n b₇ S₇ hc₇ (by rw [hI₇]; congr 1; omega)
  have h8 : ∀ j, j ≠ .ZA → j ≠ .I → j ≠ .Gl → j ≠ .ZR → j ≠ .Vl → ¬Scratch j → S₈ j = S j := by
    intro j hZA' hI' hG hZR' hV hs
    rw [hf₈ j hZA' hs, hf₇ j hZA' hI' hG hs, h6 j hG hI']
    exact h4 j hZR' hI' hV hs
  have hEq1 : (List.range' 0 n).map (fun u => (((0, u + 1, 1, 2), 2) :
      (ℕ × ℕ × ℕ × ℕ) × ℕ)) = CircularReduction.vertexCodes n := by
    rw [CircularReduction.vertexCodes, List.range_eq_range']
  have hEq2 : (List.range' 0 (n + 2)).map (fun u => ((u, u + 1, 0, 0) : ℕ × ℕ × ℕ × ℕ)) ++
      [((0, n + 2, 0, 0) : ℕ × ℕ × ℕ × ℕ)] = CircularReduction.genomeCodes n := by
    rw [CircularReduction.genomeCodes, List.range_eq_range']
  have hZA₆ : S₆b .ZA = [] := by
    rw [h6 .ZA (by decide) (by decide), h4 .ZA (by decide) (by decide) (by decide)
      (by simp [Scratch]), hZA]
  have hZA₈ : S₈ .ZA = (framesP (CircularReduction.genomeCodes n)).reverse := by
    rw [hZ₈, hZ₇, hZA₆, ← hEq2]
    simp [framesP, List.reverse_append]
  have hZR₈ : S₈ .ZR = (frames (Es ++ CircularReduction.vertexCodes n)).reverse := by
    rw [hf₈ .ZR (by decide) (by simp [Scratch]), hf₇ .ZR (by decide) (by decide) (by decide)
      (by simp [Scratch]), h6 .ZR (by decide) (by decide), hZ₄, hEq1, hS₃,
      Function.update_of_ne (by decide), hS₂, Function.update_of_ne (by decide), hZR,
      frames_append, List.reverse_append]
  obtain ⟨b₉, S₉, r₉, hO₉⟩ := fin_run K (frames (Es ++ CircularReduction.vertexCodes n))
    (framesP (CircularReduction.genomeCodes n)) b₈ S₈ hc₈
    (by rw [h8 .Kc (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [Scratch])]; exact hK)
    hZR₈ hZA₈
    (by rw [h8 .W (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [Scratch])]; exact hW)
  refine ⟨b₉, S₉, ?_, hO₉⟩
  have hb := ((((((((((r₁.le le_rfl).trans (r₂.le le_rfl)).trans (r₃.le le_rfl)).trans r₄).trans
    (r₅.le le_rfl)).trans (r₆.le le_rfl)).trans (r₆a.le le_rfl)).trans (r₆b.le le_rfl)).trans
    r₇).trans r₈).trans r₉
  refine hb.mono ?_
  have hFO := length_frames_vtx_le n hEs
  have hFP := length_framesP_genome_le n
  simp only [tailCost, finCost]
  omega

/-! ### The whole run -/

/-- The cost bound of a run on the input `1^k 0 1^n 0 b` with `m` edges. -/
def total (k n m : ℕ) : ℕ :=
  (k + 1) + (n + 1) + (2 * n + 2) + (n * rowCost n + 1) + tailCost n (2 * k + 2 * m) (3 * m)

theorem total_le {L k n m : ℕ} (hk : k ≤ L) (hn : n ≤ L) (hm : m ≤ n * n) :
    total k n m ≤ 100000 * (L + 1) ^ 3 := by
  have hm' : m ≤ L * L := hm.trans (Nat.mul_le_mul hn hn)
  calc total k n m ≤ total L L (L * L) := by
        simp only [total, tailCost, finCost, rowCost, edge3Cost, edgeCost, vtxCost, ptCost]
        gcongr
    _ ≤ 100000 * (L + 1) ^ 3 := by
        simp only [total, tailCost, finCost, rowCost, edge3Cost, edgeCost, vtxCost, ptCost]
        ring_nf
        nlinarith [Nat.zero_le (L ^ 3), Nat.zero_le (L ^ 2), Nat.zero_le L]

theorem total_mono_left {k n m : ℕ} : n * rowCost n + 1 ≤ total k n m := by
  simp only [total]
  omega

/- **The run.** On every input `x`, the machine halts within `100000 (|x| + 1)³` steps with
`CircularReduction.reduceCircOOS x` on `un O`. -/
theorem run (x : List Bool) :
    ∃ v' S', RunLe prog (100000 * (x.length + 1) ^ 3)
      ⟨some start, false, update (fun _ => []) K.X (x.map Sym.bit)⟩ ⟨some .done, v', S'⟩ ∧
      S' (.un .O) = CircularReduction.reduceCircOOS x := by
  set S₀ : ∀ k, List (Γ k) := update (fun _ => []) K.X (x.map Sym.bit) with hS₀
  have h0 : ∀ j, j ≠ .X → S₀ j = [] := fun j hj => by simp [hS₀, Function.update_of_ne hj]
  have hP : ∀ B, B ≤ x.length + 1 → B ≤ 100000 * (x.length + 1) ^ 3 := by
    intro B hB
    have : x.length + 1 ≤ (x.length + 1) ^ 3 := by
      calc x.length + 1 = (x.length + 1) ^ 1 := (pow_one _).symm
        _ ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hread₁ := read2_run .Kc .rdK .rdN EmitSS.U (by decide) rfl x false S₀ (by simp [hS₀])
  rcases h₁ : readUnaryLength x with _ | ⟨k, r⟩ <;> rw [h₁] at hread₁
  · obtain ⟨v', S', hrun, hfr⟩ := hread₁
    have hdec : decodeKG x = none := by simp [decodeKG, h₁]
    refine ⟨v', S', hrun.le (hP _ le_rfl), ?_⟩
    rw [hfr _ (by decide) (by decide), h0 _ (by decide)]
    simp only [CircularReduction.reduceCircOOS, hdec]
  obtain ⟨v₁, S₁, r₁, hX₁, hK₁, hf₁⟩ := hread₁
  have hx₁ : x = List.replicate k true ++ false :: r := (readUnaryLength_eq_some_iff _ _ _).1 h₁
  have hxlen₁ : x.length = k + 1 + r.length := by rw [hx₁]; simp; omega
  have hread₂ := read_run .N .rdN .s0 EmitSS.U (by decide) rfl r v₁ S₁ hX₁
  rcases h₂ : readUnaryLength r with _ | ⟨n, bits⟩ <;> rw [h₂] at hread₂
  · obtain ⟨v', S', r₂, hfr⟩ := hread₂
    have hdec : decodeKG x = none := by simp [decodeKG, h₁, h₂]
    refine ⟨v', S', (r₁.trans r₂).le (hP _ (by omega)), ?_⟩
    rw [hfr _ (by decide) (by decide), hf₁ _ (by decide) (by decide), h0 _ (by decide)]
    simp only [CircularReduction.reduceCircOOS, hdec]
  obtain ⟨v₂, S₂, r₂, hX₂, hN₂, hf₂⟩ := hread₂
  have hr : r = List.replicate n true ++ false :: bits := (readUnaryLength_eq_some_iff _ _ _).1 h₂
  have hxlen : x.length = k + 1 + (n + 1 + bits.length) := by rw [hxlen₁, hr]; simp; omega
  have hdec : decodeKG x = some (k, n, bits) := by simp [decodeKG, h₁, h₂]
  have hred : CircularReduction.reduceCircOOS x = if bits.length = (pairs n).length then
      bitEncode (CircularReduction.oosOf k n bits) else [] := by
    simp only [CircularReduction.reduceCircOOS, hdec]
  have h2 : ∀ j, j ≠ .X → j ≠ .Kc → j ≠ .N → S₂ j = [] := by
    intro j hX hK hN
    rw [hf₂ j hX hN, hf₁ j hX hK, h0 j hX]
  have hK₂ : S₂ .Kc = cnt EmitSS.U (2 * k) := by
    rw [hf₂ _ (by decide) (by decide), hK₁, h0 _ (by decide), List.append_nil]
  have hN₂' : S₂ .N = cnt EmitSS.U n := by
    rw [hN₂, hf₁ _ (by decide) (by decide), h0 _ (by decide), List.append_nil]
  -- copy `N` into `Rows`
  have r₃ := copy_run (M := prog) (a := .N) (c := .Rows) (t := .Tmp) (ua := EmitSS.U)
    (uc := EmitSS.U) (ut := EmitSS.U) (l₁ := .s0) (l₂ := .s1) (next := .rh) rfl rfl
    (by decide) (by decide) (by decide) n 0 v₂ S₂ hN₂' (h2 _ (by decide) (by decide) (by decide))
    (h2 _ (by decide) (by decide) (by decide))
  set S₃ := update S₂ .Rows (cnt EmitSS.U (n + 0)) with hS₃
  have h3 : ∀ j, j ≠ .X → j ≠ .Kc → j ≠ .N → j ≠ .Rows → S₃ j = [] := by
    intro j hX hK hN hR
    rw [hS₃, Function.update_of_ne hR]
    exact h2 j hX hK hN
  have hc₃ : Clean S₃ := ⟨h3 _ (by decide) (by decide) (by decide) (by decide),
    h3 _ (by decide) (by decide) (by decide) (by decide),
    h3 _ (by decide) (by decide) (by decide) (by decide),
    h3 _ (by decide) (by decide) (by decide) (by decide),
    h3 _ (by decide) (by decide) (by decide) (by decide),
    h3 _ (by decide) (by decide) (by decide) (by decide),
    h3 _ (by decide) (by decide) (by decide) (by decide)⟩
  have hRows₃ : S₃ .Rows = cnt EmitSS.U n := by simp [hS₃]
  have hI₃ : S₃ .I = cnt EmitSS.U 0 := h3 _ (by decide) (by decide) (by decide) (by decide)
  have hN₃ : S₃ .N = cnt EmitSS.U n := by
    rw [hS₃, Function.update_of_ne (by decide)]; exact hN₂'
  have hK₃ : S₃ .Kc = cnt EmitSS.U (2 * k) := by
    rw [hS₃, Function.update_of_ne (by decide)]; exact hK₂
  have hR₃ : S₃ .R = [] := h3 _ (by decide) (by decide) (by decide) (by decide)
  have hX₃ : S₃ .X = bits.map Sym.bit := by
    rw [hS₃, Function.update_of_ne (by decide)]; exact hX₂
  have hlenP : (rowsPairs 0 n).length = (pairs n).length := by rw [rowsPairs_zero]
  have hm := length_edges_le n bits
  have htot : ∀ B, B ≤ total k n (CircularReduction.edges n bits).length →
      B ≤ 100000 * (x.length + 1) ^ 3 := fun B hB =>
    hB.trans (total_le (by omega) (by omega) hm)
  have hpre : (k + 1) + (n + 1) + (2 * n + 0 + 2) + (n * rowCost n + 1) ≤
      total k n (CircularReduction.edges n bits).length := by
    simp only [total]
    omega
  rcases lt_trichotomy bits.length (pairs n).length with hlt | heq | hgt
  · -- too few pair bits
    obtain ⟨v₄, S₄, r₄, hO₄⟩ := rows_bad n n 0 (by omega) bits (by omega) (2 * k) (Flag.tag false)
      S₃
      hc₃ hRows₃
      hI₃ hN₃ hK₃ hR₃ hX₃
    refine ⟨v₄, S₄, (((r₁.trans r₂).trans r₃).le le_rfl |>.trans r₄).mono
      (htot _ (by omega)), ?_⟩
    rw [hO₄, hred, ite_eq_right (by omega)]
  · -- the right number of pair bits
    obtain ⟨v₄, S₄, r₄, hX₄, hZ₄, hKc₄, hI₄, hc₄, hf₄⟩ := rows_run n n 0 (by omega) bits []
      (by omega) (2 * k) (Flag.tag false) S₃ hc₃ hRows₃ hI₃ hN₃ hK₃ hR₃ (by simpa using hX₃)
    rw [scan_eq_edges heq] at hZ₄ hKc₄
    set Es := (CircularReduction.edges n bits).flatMap CircularReduction.edgeCodes with hEs
    have hEsb : ∀ c ∈ Es, (bitEncode c).length ≤ 9 * n + 40 := by
      intro c hc
      obtain ⟨e, he, hce⟩ := List.mem_flatMap.1 hc
      obtain ⟨i, j⟩ := e
      have hij := CircularReduction.mem_edges.1 he
      simp only [CircularReduction.edgeCodes, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl <;>
        exact length_bitEncode_wcode_le (by omega) (by omega) (by omega) (by omega) (by omega)
    have hEslen : Es.length = 3 * (CircularReduction.edges n bits).length := by
      rw [hEs, List.length_flatMap]
      simp only [CircularReduction.edgeCodes, List.length_cons, List.length_nil]
      rw [List.map_const', List.sum_replicate_nat, Nat.mul_comm]
    obtain ⟨v₅, S₅, r₅, hO₅⟩ := tail_run n (2 * k + 2 * (CircularReduction.edges n bits).length)
      Es hEsb v₄ S₄ hc₄ (by simpa using hX₄) (by simpa using hI₄)
      (by rw [hf₄ .N (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [Scratch])]; exact hN₃)
      hKc₄ (by rw [hZ₄, h3 .ZR (by decide) (by decide) (by decide) (by decide),
        List.append_nil])
      (by rw [hf₄ .ZA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [Scratch])]; exact h3 _ (by decide) (by decide) (by decide) (by decide))
      (by rw [hf₄ .W (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [Scratch])]; exact h3 _ (by decide) (by decide) (by decide) (by decide))
      (by rw [hf₄ .Vl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [Scratch])]; exact h3 _ (by decide) (by decide) (by decide) (by decide))
      (by rw [hf₄ .Gl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [Scratch])]; exact h3 _ (by decide) (by decide) (by decide) (by decide))
    refine ⟨v₅, S₅, ((((r₁.trans r₂).trans r₃).le le_rfl |>.trans r₄).trans r₅).mono
      (htot _ ?_), ?_⟩
    · rw [hEslen]
      simp only [total]
      omega
    · rw [hO₅, hred, ite_eq_left heq, CircularReduction.oosOf]
      change _ = delimit (bitEncode (CircularReduction.genomeCodes n)) ++
        (delimit (bitEncode (Es ++ CircularReduction.vertexCodes n)) ++
          encodeNat (2 * k + 2 * (CircularReduction.edges n bits).length))
      rw [bitEncode_list_eq_framesP, bitEncode_list_eq_frames]
  · -- too many pair bits
    obtain ⟨v₄, S₄, r₄, hX₄, -, -, -, hc₄, -⟩ := rows_run n n 0 (by omega)
      (bits.take (pairs n).length) (bits.drop (pairs n).length) (by simp; omega) (2 * k)
      (Flag.tag false) S₃ hc₃
      hRows₃ hI₃ hN₃ hK₃ hR₃ (by rw [List.take_append_drop]; exact hX₃)
    obtain ⟨d, ds, hd⟩ : ∃ d ds, bits.drop (pairs n).length = d :: ds := by
      cases h : bits.drop (pairs n).length with
      | nil => simp at h; omega
      | cons d ds => exact ⟨d, ds, rfl⟩
    have r₅ := se_cons v₄ S₄ (Sym.bit d) (ds.map Sym.bit) (by rw [hX₄, hd]; rfl)
    refine ⟨false, S₄, ((((r₁.trans r₂).trans r₃).le le_rfl |>.trans r₄).trans
      (r₅.le le_rfl)).mono (htot _ ?_), ?_⟩
    · simp only [total, tailCost]
      omega
    · rw [hc₄.1, hred, ite_eq_right (by omega)]

end Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation.CircularMachine

namespace Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation.CircularReduction

open MetaMathlibExt.ComplexityTheory Cslib.Complexity Cslib.Complexity.SatVerifier

/-- **The reduction machine as a host component.** -/
abbrev reduceCircOOSComp : Cslib.Complexity.Host.Comp where
  K := CircularMachine.K
  Γ := CircularMachine.Γ
  finΓ k := by
    cases k with
    | un k => cases k <;> infer_instance
    | _ => infer_instance
  L := CircularMachine.Lab
  prog := CircularMachine.prog
  ks := [.X, .Kc, .N, .Rows, .R, .I, .Vl, .Gl, .Tmp, .ZR, .ZA, .D, .W, .un .X, .un .O, .un .A,
    .un .H, .un .N, .un .M, .un .C, .un .S1, .un .S2, .un .Y, .un .Z, .un .T, .un .L, .un .R,
    .un .Rt]
  ks_nodup := by decide
  mem_ks k := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> try decide
    cases k <;> decide

/-- **The INDEPENDENT-SET to circular-genome OOS reduction is polynomial-time.** The map
`reduceCircOOS` is computed by the component machine `CircularMachine.prog` within
`100000 (|x| + 1)³` steps on every input `x`. -/
theorem isPolyTime_reduceCircOOS : IsPolyTime reduceCircOOS := by
  have hdone : reduceCircOOSComp.prog CircularMachine.Lab.done = .halt := rfl
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := reduceCircOOSComp)
    (cX := CircularMachine.K.X) (cO := CircularMachine.K.un .O)
    (gX := Sym.bit) (start := CircularMachine.start)
    (done := CircularMachine.Lab.done) (eO := Equiv.refl _)
    (f := reduceCircOOS)
    (p := Polynomial.C 100000 * (Polynomial.X + 1) ^ 3) hdone
    fun x => ?_
  obtain ⟨v', S', hrun, hO⟩ := CircularMachine.run x
  refine ⟨v', S', ?_, ?_⟩
  · have heval : (Polynomial.C 100000 * (Polynomial.X + 1) ^ 3 : Polynomial ℕ).eval x.length =
        100000 * (x.length + 1) ^ 3 := by simp
    rw [heval]
    exact hrun
  · simpa using hO

end Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation.CircularReduction
