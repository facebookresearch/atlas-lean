/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.PathToCompatibility
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame

/-!
# The PATH-to-compatibility converter as a `TM2` machine

One `TM2` machine `prog` computing `convPath` on raw bits, in time quadratic in the input (`run`
states the bound as `3000 · (|x| + 1)²`), built like the BINARY CSP emitter
(`CSLibExt.Computability.Complexity.Karp.BinaryCspEmit`).

The input `x` lies on stack `X` as `Sym.bit`s; the output is built on the `Bool` stack `O`, which
reads top first. The canonical encoding of `pathToCompatibility n E` is `compatOut n (bitEncode E)`
(`bitEncode_pathToCompatibility`). The phases:

1. Read the unary source and target onto the dump stack `Dp` and the unary `n` onto `N`. If `X`
   ends inside one of them, write `false, false, false` (label `bad`).
2. For each arc, read `u` and `v` in unary onto `U` and `V` (an arc cut off by the end of `X` goes
   to `bad`), write `v` in binary and then the frame of `u` in binary on the copy `un O` of the
   conversion's output stack (`PolynomialEncoding.UnaryNat.prog`), and move the frame of the arc's
   encoding, reversed, onto the accumulator `Z` (`emitFrame`).
3. When `X` is empty, copy `N` to `N1`, `N2` and `N3`. For `k = n - 1, …, 0` prepend the frame of
   `k` in binary to `O` (moving it from `un O` through `W`); then prepend `false`, `n` copies of
   `lsBlk` and `false`; move `Z` onto `O`, doubling every bit (`moveD`); and prepend the frame of
   `n` in binary.

`O` is untouched until phase 3 or `bad`; the host empties the other stacks.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.EmitCompat

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
  MetaMathlibExt.BitstringEncoding Cslib.CookLevin Cslib.Complexity.SatVerifier
  Cslib.Complexity.PolynomialEncoding

/-! ### Output layout -/

/-- **Doubling a bit string.** Each bit `c` is replaced by the two bits `true, c`. -/
def dbl (l : List Bool) : List Bool := l.flatMap fun c => [true, c]

/-- **Doubling a cons.** For a bit `c` and a list of bits `l`, the doubling of `c :: l` is
`true :: c :: dbl l`. -/
theorem dbl_cons (c : Bool) (l : List Bool) : dbl (c :: l) = true :: c :: dbl l := rfl

/-- **Doubling a concatenation.** For lists of bits `l` and `l'`, the doubling of `l ++ l'` is the
doubling of `l` followed by the doubling of `l'`. -/
theorem dbl_append (l l' : List Bool) : dbl (l ++ l') = dbl l ++ dbl l' := by
  simp [dbl, List.flatMap_append]

/-- **Self-delimiting frames double.** The self-delimiting frame of a bit string is its doubling
followed by `false`. -/
theorem delimit_eq_dbl (l : List Bool) : delimit l = dbl l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [show delimit (b :: l) = true :: b :: delimit l from rfl, ih, dbl_cons]
    rfl

/-- **The block of one label.** The doubling of `true, false, false`, the frame of the canonical
encoding of the label `[0]`. -/
def lsBlk : List Bool := [true, true, true, false, true, false]

/-- **The query part.** The frames of the binary representations of `0, 1, …, n - 1`. -/
def qPart (n : ℕ) : List Bool :=
  (List.range n).flatMap fun j => delimit (Computability.encodeNat j)

/-- **The query part of a successor.** For every `n`, `qPart (n + 1)` is `qPart n` followed by the
self-delimiting frame of the binary representation of `n`. -/
theorem qPart_succ (n : ℕ) :
    qPart (n + 1) = qPart n ++ delimit (Computability.encodeNat n) := by
  simp [qPart, List.range_succ, List.flatMap_append]

/-- **The converter's output.** For `n` vertices and encoded arcs `F`: the frame of `n` in binary,
the doubling of `F`, `false`, `n` copies of `lsBlk`, `false` and the query part. -/
def compatOut (n : ℕ) (F : List Bool) : List Bool :=
  delimit (Computability.encodeNat n) ++ (dbl F ++ false :: (rep lsBlk n ++ false :: qPart n))

/-- **Encoding of a list.** For a type `α` with a bitstring encoding and a list `l` over `α`, the
canonical encoding of `l` is the concatenation, in order, of the self-delimiting frames of the
encodings of its entries. -/
theorem bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
    rw [h, ih, List.flatMap_cons]

/-- **The binary representation of zero is empty.** `Computability.encodeNat 0` is the empty
list. -/
theorem encodeNat_zero : Computability.encodeNat 0 = [] := by
  rfl

/-- **Encoding of the labels.** For every `n`, the canonical encoding of the list of `n` copies of
the label `[0]` is `n` copies of `[true, false, false]`. -/
theorem bitEncode_replicate_zero (n : ℕ) :
    bitEncode (List.replicate n ([0] : List ℕ)) = rep [true, false, false] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : bitEncode (List.replicate (n + 1) ([0] : List ℕ)) =
        delimit (bitEncode ([0] : List ℕ)) ++ bitEncode (List.replicate n ([0] : List ℕ)) := rfl
    have h0 : bitEncode ([0] : List ℕ) = [false] := by
      rw [bitEncode_list, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        BinaryNatEncoding.bitEncode_nat, encodeNat_zero]
      rfl
    rw [h, ih, rep_succ, h0]
    rfl

/-- **Doubling repeats.** For a list of bits `ys` and every `n`, the doubling of `n` copies of `ys`
is `n` copies of the doubling of `ys`. -/
theorem dbl_rep (ys : List Bool) (n : ℕ) : dbl (rep ys n) = rep (dbl ys) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, rep_succ, dbl_append, ih]

/-- **The canonical encoding of the compatibility instance of a PATH graph.** For a vertex count
`n` and an arc list `E`, the canonical encoding of `pathToCompatibility n E` is
`compatOut n (bitEncode E)`. -/
theorem bitEncode_pathToCompatibility (n : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (pathToCompatibility n es) = compatOut n (bitEncode es) := by
  change delimit (bitEncode n) ++ (delimit (bitEncode es) ++
    (delimit (bitEncode (List.replicate n ([0] : List ℕ))) ++ bitEncode (List.range n))) = _
  rw [BinaryNatEncoding.bitEncode_nat, bitEncode_replicate_zero, delimit_eq_dbl (bitEncode es),
    delimit_eq_dbl (rep _ n), dbl_rep, bitEncode_list (List.range n)]
  simp only [compatOut, qPart, BinaryNatEncoding.bitEncode_nat, List.append_assoc,
    List.singleton_append]
  rfl

/-- **Length of the encoded arcs.** Each arc `(u, w)` takes `u + w + 2` edge bits, and the frame of
its canonical encoding at most four times as many. -/
theorem length_bitEncode_arcs_le (es : List (ℕ × ℕ)) :
    (bitEncode es).length ≤ 4 * (edgeBits es).length := by
  induction es with
  | nil => simp [bitEncode_list, edgeBits]
  | cons e es ih =>
    have hu := EmitSS.encodeNat_length_le e.1
    have hw := EmitSS.encodeNat_length_le e.2
    have h1 : bitEncode (e :: es) = delimit (bitEncode e) ++ bitEncode es := rfl
    have h2 : edgeBits (e :: es) = List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.flatMap_cons, List.append_assoc]
    have h3 : bitEncode e =
        delimit (Computability.encodeNat e.1) ++ Computability.encodeNat e.2 := by
      change delimit (bitEncode e.1) ++ bitEncode e.2 = _
      rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat]
    rw [h1, h2, List.length_append, length_delimit, h3]
    simp only [List.length_append, length_delimit, List.length_cons, List.length_replicate]
    omega

/-! ### The machine -/

/-- **Stacks of the converter.** The input `X` and the output `O`; `N`, holding the number `n`
of vertices, and its copies `N1`, `N2`, `N3`; the copy scratch `Tq`; `U` and `V`, holding the
ends of the current arc; the dump `Dp` for the source and the target; the accumulator `Z`; the
scratch `W`; and a copy `un k` of every stack `k` of the SUBSET-SUM emitter, on which the
unary-to-binary conversion runs. -/
inductive K | X | O | N | N1 | N2 | N3 | Tq | U | V | Dp | Z | W | un (k : EmitSS.K)
  deriving DecidableEq

/-- **The stacks of the converter, listed.** The converter has finitely many stacks: its own
stacks `X`, `O`, `N`, `N1`, `N2`, `N3`, `Tq`, `U`, `V`, `Dp`, `Z` and `W`, and the copies `un k`
of the fifteen stacks `k` of the SUBSET-SUM emitter. -/
instance K.instFintype : Fintype K where
  elems := ⟨↑[K.X, .O, .N, .N1, .N2, .N3, .Tq, .U, .V, .Dp, .Z, .W, .un .X, .un .O, .un .A,
    .un .H, .un .N, .un .M, .un .C, .un .S1, .un .S2, .un .Y, .un .Z, .un .T, .un .L, .un .R,
    .un .Rt], by decide⟩
  complete := fun x => by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> try decide
    cases k <;> decide

/-- **Stack alphabets of the converter.** `O`, `Z` and `W` hold booleans, the copy `un k` has the
alphabet of `k`, and every other stack holds token symbols. -/
@[reducible] def Γ : K → Type
  | .O | .Z | .W => Bool
  | .un k => EmitSS.Γ k
  | _ => Sym

/-- **Labels of the converter.** Reading (`rdS`, `rdT`, `rdN`, `ed`, `rdU`, `rdV`), writing the
arc ends in binary (`mvV`, `binV`, `mvU`, `binU`) and framing the arc (`frm`); copying `n`
(`fin`); the query loop (`qd`, `qc1`, `qc2`, `binQ`, `qm1`, `qm2`); the labels and the arcs
(`lsf`, `lsB`, `esf`, `mvZ`); the vertex count (`mvN`, `binN`, `nm1`, `nm2`); `bad`; and
`done`. -/
inductive Lab
  | rdS | rdT | rdN | ed | rdU | rdV | mvV | binV (l : UnaryNat.Lab) | mvU
  | binU (l : UnaryNat.Lab) | frm | fin | qd | qc1 | qc2 | binQ (l : UnaryNat.Lab) | qm1 | qm2
  | lsf | lsB | esf | mvZ | mvN | binN (l : UnaryNat.Lab) | nm1 | nm2 | bad | done
  deriving DecidableEq

/-- **Enumeration of the labels of the converter.** The equivalence between the labels of the
converter and `Fin 24 ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab` that numbers
the 24 labels without an argument and sends `binV l`, `binU l`, `binQ l` and `binN l` to the label
`l` of the unary-to-binary conversion in the first, second, third and fourth copy of
`UnaryNat.Lab`. -/
def labEquiv : Lab ≃ Fin 24 ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab where
  toFun
    | .rdS => .inl 0
    | .rdT => .inl 1
    | .rdN => .inl 2
    | .ed => .inl 3
    | .rdU => .inl 4
    | .rdV => .inl 5
    | .mvV => .inl 6
    | .mvU => .inl 7
    | .frm => .inl 8
    | .fin => .inl 9
    | .qd => .inl 10
    | .qc1 => .inl 11
    | .qc2 => .inl 12
    | .qm1 => .inl 13
    | .qm2 => .inl 14
    | .lsf => .inl 15
    | .lsB => .inl 16
    | .esf => .inl 17
    | .mvZ => .inl 18
    | .mvN => .inl 19
    | .nm1 => .inl 20
    | .nm2 => .inl 21
    | .bad => .inl 22
    | .done => .inl 23
    | .binV l => .inr (.inl l)
    | .binU l => .inr (.inr (.inl l))
    | .binQ l => .inr (.inr (.inr (.inl l)))
    | .binN l => .inr (.inr (.inr (.inr l)))
  invFun
    | .inl i => match i.val with
      | 0 => .rdS
      | 1 => .rdT
      | 2 => .rdN
      | 3 => .ed
      | 4 => .rdU
      | 5 => .rdV
      | 6 => .mvV
      | 7 => .mvU
      | 8 => .frm
      | 9 => .fin
      | 10 => .qd
      | 11 => .qc1
      | 12 => .qc2
      | 13 => .qm1
      | 14 => .qm2
      | 15 => .lsf
      | 16 => .lsB
      | 17 => .esf
      | 18 => .mvZ
      | 19 => .mvN
      | 20 => .nm1
      | 21 => .nm2
      | 22 => .bad
      | _ => .done
    | .inr (.inl l) => .binV l
    | .inr (.inr (.inl l)) => .binU l
    | .inr (.inr (.inr (.inl l))) => .binQ l
    | .inr (.inr (.inr (.inr l))) => .binN l
  left_inv l := by cases l <;> rfl
  right_inv l := by
    rcases l with i | l | l | l | l
    · revert i
      decide
    all_goals rfl

/-- **The labels of the converter, enumerated.** The converter has finitely many labels, through
the enumeration `labEquiv`. -/
instance Lab.instFintype : Fintype Lab := Fintype.ofEquiv _ labEquiv.symm

/-- **Embedding of the unary-to-binary conversion.** Each stack `k` of the SUBSET-SUM emitter
goes to its copy `un k`. -/
def unEmb : SEmb EmitSS.Γ Γ := ⟨K.un, fun _ _ h => K.un.inj h, fun _ => Equiv.refl _⟩

/-- **Labels of the conversion of the second end.** The label map that sends the halting label
`done` of the unary-to-binary conversion to `mvU` and every other label `l` of the conversion to
its copy `binV l`. -/
def binVLabel : UnaryNat.Lab → Lab
  | .done => .mvU
  | l => .binV l

/-- **Labels of the conversion of the first end.** The label map that sends the halting label
`done` of the unary-to-binary conversion to `frm` and every other label `l` of the conversion to
its copy `binU l`. -/
def binULabel : UnaryNat.Lab → Lab
  | .done => .frm
  | l => .binU l

/-- **Labels of the conversion of a query symbol.** The label map that sends the halting label
`done` of the unary-to-binary conversion to `qm1` and every other label `l` of the conversion to
its copy `binQ l`. -/
def binQLabel : UnaryNat.Lab → Lab
  | .done => .qm1
  | l => .binQ l

/-- **Labels of the conversion of the vertex count.** The label map that sends the halting label
`done` of the unary-to-binary conversion to `nm1` and every other label `l` of the conversion to
its copy `binN l`. -/
def binNLabel : UnaryNat.Lab → Lab
  | .done => .nm1
  | l => .binN l

/-- **Reading a unary number.** If `X` is empty go to `bad`; otherwise pop `X`, and on
`bit true` push `a` on `c` and repeat, else go to `next`. -/
def rdStmt (c : K) (a : Γ c) (self next : Lab) : TM2.Stmt Γ Lab Bool :=
  .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .bad) <|
    .pop .X (fun _ o => EmitSS.isT o) <| .branch id
      (.push c (fun _ => a) (.goto fun _ => self)) (.goto fun _ => next)

/-- **Moving the accumulator onto the output, doubled.** While `Z` is nonempty pop its top bit
`c` and push `c` and then `true` on `O`; then go to `mvN`. -/
def moveD : TM2.Stmt Γ Lab Bool :=
  .peek .Z (fun _ o => o.isSome) <| .branch id
    (.pop .Z (fun _ o => o.getD false) <| .push .O id <| .push .O (fun _ => true) <|
      .goto fun _ => .mvZ)
    (.goto fun _ => .mvN)

/-- **The PATH-to-compatibility converter machine.** See the module docstring for the phases. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .rdS => rdStmt .Dp EmitSS.U .rdS .rdT
  | .rdT => rdStmt .Dp EmitSS.U .rdT .rdN
  | .rdN => rdStmt .N EmitSS.U .rdN .ed
  | .ed => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .fin)
      (.goto fun _ => .rdU)
  | .rdU => rdStmt .U EmitSS.U .rdU .rdV
  | .rdV => rdStmt .V EmitSS.U .rdV .mvV
  | .mvV => xfer .V [⟨.un .A, EmitSS.U⟩] .mvV (.binV (.emit .hv))
  | .binV l => mapS unEmb binVLabel (UnaryNat.prog false l)
  | .mvU => xfer .U [⟨.un .A, EmitSS.U⟩] .mvU (.binU (.emit .hv))
  | .binU l => mapS unEmb binULabel (UnaryNat.prog true l)
  | .frm => emitFrame (.un .O) .Z some id .frm .ed
  | .fin => xfer .N [⟨.N1, EmitSS.U⟩, ⟨.N2, EmitSS.U⟩, ⟨.N3, EmitSS.U⟩] .fin .qd
  | .qd => decr .N1 .lsf .qc1
  | .qc1 => xfer .N1 [⟨.un .A, EmitSS.U⟩, ⟨.Tq, EmitSS.U⟩] .qc1 .qc2
  | .qc2 => xfer .Tq [⟨.N1, EmitSS.U⟩] .qc2 (.binQ (.emit .hv))
  | .binQ l => mapS unEmb binQLabel (UnaryNat.prog true l)
  | .qm1 => moveB (.un .O) .W some id .qm1 .qm2
  | .qm2 => moveB .W .O some id .qm2 .qd
  | .lsf => emit .O [false] .lsB
  | .lsB => xferE .N2 .O lsBlk .lsB .esf
  | .esf => emit .O [false] .mvZ
  | .mvZ => moveD
  | .mvN => xfer .N3 [⟨.un .A, EmitSS.U⟩] .mvN (.binN (.emit .hv))
  | .binN l => mapS unEmb binNLabel (UnaryNat.prog true l)
  | .nm1 => moveB (.un .O) .W some id .nm1 .nm2
  | .nm2 => moveB .W .O some id .nm2 .done
  | .bad => emitR .O [false, false, false] .done
  | .done => .halt

/-- **Start label of the converter.** The converter starts at the label `rdS`. -/
def start : Lab := .rdS

/-- **The conversion of the second end is embedded.** The unary-to-binary conversion without a
frame on its output (`UnaryNat.prog false`) embeds in the converter along the stack embedding
`unEmb` into the copies `un k` and the label map `binVLabel`. -/
theorem embeds_binV : Embeds unEmb binVLabel (UnaryNat.prog false) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **The conversion of the first end is embedded.** The unary-to-binary conversion with framed
output (`UnaryNat.prog true`) embeds in the converter along the stack embedding `unEmb` into the
copies `un k` and the label map `binULabel`. -/
theorem embeds_binU : Embeds unEmb binULabel (UnaryNat.prog true) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **The conversion of a query symbol is embedded.** The unary-to-binary conversion with framed
output (`UnaryNat.prog true`) embeds in the converter along the stack embedding `unEmb` into the
copies `un k` and the label map `binQLabel`. -/
theorem embeds_binQ : Embeds unEmb binQLabel (UnaryNat.prog true) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **The conversion of the vertex count is embedded.** The unary-to-binary conversion with
framed output (`UnaryNat.prog true`) embeds in the converter along the stack embedding `unEmb`
into the copies `un k` and the label map `binNLabel`. -/
theorem embeds_binN : Embeds unEmb binNLabel (UnaryNat.prog true) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **Clean scratch stacks.** The arc counters and every copy `un k` are empty. -/
def Clean (S : ∀ k, List (Γ k)) : Prop :=
  S .U = [] ∧ S .V = [] ∧ ∀ k, S (.un k) = []

/-! ### Reading unary numbers -/

/-- Pushing a counter unit appends it to the stack. -/
private theorem push_append_cnt {α : Type} (a : α) :
    ∀ (m : ℕ) (l : List α), cnt a m ++ (a :: l) = (a :: cnt a m) ++ l := by
  intro m
  induction m with
  | zero => intro l; simp [cnt, List.replicate_zero, List.nil_append, List.cons_append]
  | succ m ih => intro l; simp [cnt_succ, List.cons_append, ih]

/-- **Reading a number in unary.** At a label running `rdStmt c a self next`, with `X` holding
the bit symbols of `r`: if reading a unary length prefix of `r` returns `u` and the rest `r'`,
then `u + 1` steps reach `next` with `X` holding `r'`, `u` copies of `a` pushed on `c` and every
other stack unchanged; if reading fails, `|r| + 1` steps reach `bad` with every stack other than
`X` and `c` unchanged. -/
theorem read_run (c : K) (self next : Lab) (a : Γ c) (hcX : c ≠ .X)
    (hprog : prog self = rdStmt c a self next) :
    ∀ (r : List Bool) (v : Bool) (St : ∀ k, List (Γ k)), St .X = r.map Sym.bit →
      match readUnaryLength r with
      | some (u, r') => ∃ v' S', Run prog (u + 1) ⟨some self, v, St⟩ ⟨some next, v', S'⟩ ∧
          S' .X = r'.map Sym.bit ∧ S' c = cnt a u ++ St c ∧ ∀ j, j ≠ .X → j ≠ c → S' j = St j
      | none => ∃ v' S', Run prog (r.length + 1) ⟨some self, v, St⟩ ⟨some .bad, v', S'⟩ ∧
          ∀ j, j ≠ .X → j ≠ c → S' j = St j := by
  intro r
  induction r with
  | nil =>
    intro v St hX
    have hstep : TM2.stepAux (prog self) v St = ⟨some .bad, true, St⟩ := by
      simp [hprog, rdStmt, TM2.stepAux, hX]
    exact ⟨true, St, Run.single hstep, fun _ _ _ => rfl⟩
  | cons b r ih =>
    intro v St hX
    cases b with
    | false =>
      have hstep : TM2.stepAux (prog self) v St =
          ⟨some next, false, update St .X (r.map Sym.bit)⟩ := by
        simp [hprog, rdStmt, TM2.stepAux, hX]
      exact ⟨false, update St .X (r.map Sym.bit), Run.single hstep, Function.update_self _ _ _,
        Function.update_of_ne hcX _ _, fun j hjX _ => Function.update_of_ne hjX _ _⟩
    | true =>
      set S1 := update (update St .X (r.map Sym.bit)) c (a :: St c) with hS1
      have hstep : TM2.stepAux (prog self) v St = ⟨some self, true, S1⟩ := by
        simp [hS1, hprog, rdStmt, TM2.stepAux, hX, Function.update_of_ne hcX]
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
        rw [hc', hS1, Function.update_self, push_append_cnt, cnt_succ]

/-- **Reading a terminated unary number.** Let `c` be a stack other than `X`, `a` a symbol of
`c`, and `self`, `next` labels with `prog self = rdStmt c a self next`. If stack `X` holds, top
first, the bit symbols of `u` copies of `true`, then `false`, then a list of bits `r`, then for
every Boolean state `v`, `u + 1` steps lead from label `self` with state `v` and stacks `St` to
label `next` with some state and stacks in which `X` holds the bit symbols of `r`, `c` holds `u`
copies of `a` (`cnt a u`) on top of its old contents, and every other stack is unchanged. -/
theorem read_some (c : K) (self next : Lab) (a : Γ c) (hcX : c ≠ .X)
    (hprog : prog self = rdStmt c a self next) (u : ℕ) (r : List Bool) (v : Bool)
    (St : ∀ k, List (Γ k)) (hX : St .X = (List.replicate u true ++ false :: r).map Sym.bit) :
    ∃ v' S', Run prog (u + 1) ⟨some self, v, St⟩ ⟨some next, v', S'⟩ ∧
      S' .X = r.map Sym.bit ∧ S' c = cnt a u ++ St c ∧ ∀ j, j ≠ .X → j ≠ c → S' j = St j := by
  have h := read_run c self next a hcX hprog _ v St hX
  rwa [(readUnaryLength_eq_some_iff _ u r).mpr rfl] at h

/-- **Reading an unterminated unary number.** Let `c` be a stack other than `X`, `a` a symbol of
`c`, and `self`, `next` labels with `prog self = rdStmt c a self next`. If stack `X` holds the bit
symbols of a list of bits `r` on which `readUnaryLength` fails, then for every Boolean state `v`,
`r.length + 1` steps lead from label `self` with state `v` and stacks `St` to label `bad` with
some state and stacks in which every stack other than `X` and `c` is unchanged. -/
theorem read_none (c : K) (self next : Lab) (a : Γ c) (hcX : c ≠ .X)
    (hprog : prog self = rdStmt c a self next) (r : List Bool)
    (hr : readUnaryLength r = none) (v : Bool) (St : ∀ k, List (Γ k))
    (hX : St .X = r.map Sym.bit) :
    ∃ v' S', Run prog (r.length + 1) ⟨some self, v, St⟩ ⟨some .bad, v', S'⟩ ∧
      ∀ j, j ≠ .X → j ≠ c → S' j = St j := by
  have h := read_run c self next a hcX hprog r v St hX
  rwa [hr] at h

/-- **Reading an arc.** With `U` and `V` empty and `X` holding `u` ones, a zero, `w` ones, a zero
and then `r`, `u + w + 2` steps lead from `rdU` to `mvV` with `X` holding `r`, `U` and `V`
holding `u` and `w` units and every other stack unchanged. -/
theorem pair_some (u w : ℕ) (r : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hX : St .X =
      (List.replicate u true ++ false :: (List.replicate w true ++ false :: r)).map Sym.bit)
    (hU : St .U = []) (hV : St .V = []) :
    ∃ v' S', Run prog (u + w + 2) ⟨some .rdU, v, St⟩ ⟨some .mvV, v', S'⟩ ∧
      S' .X = r.map Sym.bit ∧ S' .U = cnt EmitSS.U u ∧ S' .V = cnt EmitSS.U w ∧
      ∀ j, j ≠ .X → j ≠ .U → j ≠ .V → S' j = St j := by
  obtain ⟨v₁, S₁, hrun1, hX1, hU1, hfr1⟩ :=
    read_some .U .rdU .rdV EmitSS.U (by decide) rfl u (List.replicate w true ++ false :: r)
      v St hX
  have hU1' : S₁ .U = cnt EmitSS.U u := by simp [hU1, hU]
  have hV1 : S₁ .V = [] := by
    have e := hfr1 .V (by decide) (by decide)
    rwa [hV] at e
  obtain ⟨v₂, S₂, hrun2, hX2, hV2, hfr2⟩ :=
    read_some .V .rdV .mvV EmitSS.U (by decide) rfl w r v₁ S₁ hX1
  have hV2' : S₂ .V = cnt EmitSS.U w := by simp [hV2, hV1]
  have hU2 : S₂ .U = cnt EmitSS.U u := by
    have e := hfr2 .U (by decide) (by decide)
    simp [e, hU1']
  refine ⟨v₂, S₂, (Run.trans hrun1 hrun2).of_eq (by omega), hX2, hU2, hV2', ?_⟩
  intro j hjX hjU hjV
  rw [hfr2 j hjX hjV, hfr1 j hjX hjU]

/-- **An arc cut off by the end of the input.** Let `r` be a list of bits on which
`readUnaryLength` fails, or returns some number and a rest on which `readUnaryLength` fails. If
stack `X` holds the bit symbols of `r`, then for every Boolean state `v`, `r.length + 1` steps lead
from label `rdU` with state `v` and stacks `St` to label `bad` with some state and stacks in which
every stack other than `X`, `U` and `V` is unchanged. -/
theorem pair_none (r : List Bool)
    (h : readUnaryLength r = none ∨
      ∃ u r', readUnaryLength r = some (u, r') ∧ readUnaryLength r' = none)
    (v : Bool) (St : ∀ k, List (Γ k)) (hX : St .X = r.map Sym.bit) :
    ∃ v' S', Run prog (r.length + 1) ⟨some .rdU, v, St⟩ ⟨some .bad, v', S'⟩ ∧
      ∀ j, j ≠ .X → j ≠ .U → j ≠ .V → S' j = St j := by
  cases h with
  | inl hnone =>
      obtain ⟨v', S', hrun, hfr⟩ :=
        read_none .U .rdU .rdV EmitSS.U (by decide) rfl r hnone v St hX
      exact ⟨v', S', hrun, fun j hjX hjU _ => hfr j hjX hjU⟩
  | inr hex =>
      obtain ⟨u, r', h₁, h₂⟩ := hex
      have hr : r = List.replicate u true ++ false :: r' :=
        (readUnaryLength_eq_some_iff r u r').mp h₁
      have hXr : St .X = (List.replicate u true ++ false :: r').map Sym.bit := by
        rwa [hr] at hX
      have hlen : u + 1 + (r'.length + 1) = r.length + 1 := by
        rw [hr]
        simp
        omega
      obtain ⟨v₁, S₁, hrun1, hX1, _, hfr1⟩ :=
        read_some .U .rdU .rdV EmitSS.U (by decide) rfl u r' v St hXr
      obtain ⟨v₂, S₂, hrun2, hfr2⟩ :=
        read_none .V .rdV .mvV EmitSS.U (by decide) rfl r' h₂ v₁ S₁ hX1
      refine ⟨v₂, S₂, (Run.trans hrun1 hrun2).of_eq hlen, ?_⟩
      intro j hjX hjU hjV
      rw [hfr2 j hjX hjV, hfr1 j hjX hjU]

/-! ### Writing numbers in binary -/

/-- The embedding map is the identity on embedded stacks. -/
private theorem unEmb_map (k : EmitSS.K) (l : List (EmitSS.Γ k)) :
    l.map (unEmb.ι k) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : (unEmb.ι k) x = x := rfl
    have e1 : (x :: xs).map (unEmb.ι k) = (unEmb.ι k) x :: xs.map (unEmb.ι k) := List.map_cons
    have e2 : (unEmb.ι k) x :: xs.map (unEmb.ι k) = x :: xs := congrArg₂ (· :: ·) h ih
    exact e1.trans e2

/-- Agreement of the embedded small state. -/
private theorem unEmb_agree (S₁ : ∀ k, List (Γ k)) :
    Agree unEmb (fun k => S₁ (.un k)) S₁ := by
  intro k
  exact (unEmb_map k (S₁ (.un k))).symm

/-- The post-transfer state on the conversion's input stack. -/
private theorem s1A (St : ∀ k, List (Γ k)) (n : ℕ) (clr : K)
    (hAclr : (.un .A : K) ≠ clr) (hA : St (.un .A) = []) :
    addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) (.un .A) = cnt EmitSS.U n := by
  have h1 : addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) (.un .A)
      = cnt EmitSS.U n ++ (update St clr []) (.un .A) := addU_single_self _ _ _
  have h2 : (update St clr []) (.un .A) = St (.un .A) := Function.update_of_ne hAclr _ _
  rw [h1, h2, hA, List.append_nil]

/-- The post-transfer state, componentwise. -/
private theorem s1 (St : ∀ k, List (Γ k)) (n : ℕ) (clr : K) (j : K)
    (hjC : j ≠ clr) (hjA : j ≠ .un .A) :
    addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) j = St j :=
  (addU_single_ne _ _ _ hjA).trans (Function.update_of_ne hjC _ _)

/-- Cleared stack of the post-transfer state. -/
private theorem s1clr (n : ℕ) (clr : K) (St : ∀ k, List (Γ k)) (hclr : clr ≠ .un .A) :
    addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) clr = [] :=
  (addU_single_ne _ _ _ hclr).trans (by simp)

/-- **Running an embedded framed conversion.** At the copy `φ` of the unary-to-binary
conversion with framed output, with `un A` holding `n` units, `un H` and `un T` empty and `un O`
holding `out`, within `708 n + 304` steps the machine reaches `tgt = φ .done`, the image of the
conversion's final label, with `un O` holding the frame of `n` in binary followed by `out`, `un A`,
`un H` and `un T` empty, and every other stack unchanged. -/
theorem bin_framed (φ : UnaryNat.Lab → Lab) (tgt : Lab) (hdone : φ .done = tgt)
    (hemb : Embeds unEmb φ (UnaryNat.prog true) prog) (n : ℕ) (out : List Bool) (v : Bool)
    (St : ∀ k, List (Γ k)) (hA : St (.un .A) = cnt EmitSS.U n) (hH : St (.un .H) = [])
    (hT : St (.un .T) = []) (hO : St (.un .O) = out) :
    ∃ S', RunLe prog (708 * n + 304) ⟨some (φ (.emit .hv)), v, St⟩ ⟨some tgt, false, S'⟩ ∧
      S' (.un .O) = delimit (Computability.encodeNat n) ++ out ∧
      S' (.un .A) = [] ∧ S' (.un .H) = [] ∧ S' (.un .T) = [] ∧
      ∀ j, j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .un .O → S' j = St j := by
  obtain ⟨U, hrun, hUO, hUA, hUH, hUT, hUf⟩ :=
    UnaryNat.run_framed n out v (fun k => St (.un k)) hA hH hT hO
  obtain ⟨T', hrunE, hAgree, hFrame⟩ :=
    runLe_embed (E := unEmb) (φ := φ) hemb hrun (unEmb_agree St)
  rw [hdone] at hrunE
  have hT' : ∀ k, T' (.un k) = U k := fun k => (hAgree k).trans (unEmb_map k (U k))
  refine ⟨T', hrunE, (hT' .O).trans hUO, (hT' .A).trans hUA, (hT' .H).trans hUH,
    (hT' .T).trans hUT, ?_⟩
  intro j hjA hjH hjT hjO
  cases j
  case un k =>
    have hkA : k ≠ .A := fun h => hjA (congrArg K.un h)
    have hkH : k ≠ .H := fun h => hjH (congrArg K.un h)
    have hkT : k ≠ .T := fun h => hjT (congrArg K.un h)
    have hkO : k ≠ .O := fun h => hjO (congrArg K.un h)
    exact (hT' k).trans (hUf k hkA hkH hkT hkO)
  all_goals
    refine hFrame _ fun k => ?_
    simp [unEmb]

/-- **Moving a counter into binary, framed.** Let `c` be a stack other than the copies `un k`, let
`self` move the symbols of `c` as units onto `un A` and then enter the copy `φ` of the
unary-to-binary conversion with framed output, and let `φ` send the label `done` to `tgt`. Start at
`self` with `n` units on `c`, with `un A`, `un H` and `un T` empty and `un O` holding `out`. Within
`709 n + 305` steps the machine reaches `tgt` with `un O` holding the frame of `n` in binary
followed by `out`, with `c`, `un A`, `un H` and `un T` empty and every other stack unchanged. -/
theorem conv_framed (c : K) (self tgt : Lab) (φ : UnaryNat.Lab → Lab)
    (hc : ∀ k, K.un k ≠ c)
    (hprog : prog self = xfer c [⟨.un .A, EmitSS.U⟩] self (φ (.emit .hv)))
    (hdone : φ .done = tgt) (hemb : Embeds unEmb φ (UnaryNat.prog true) prog)
    (a : Γ c) (n : ℕ) (out : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hC : St c = cnt a n) (hA : St (.un .A) = []) (hH : St (.un .H) = [])
    (hT : St (.un .T) = []) (hO : St (.un .O) = out) :
    ∃ v' S', RunLe prog (709 * n + 305) ⟨some self, v, St⟩ ⟨some tgt, v', S'⟩ ∧
      S' (.un .O) = delimit (Computability.encodeNat n) ++ out ∧ S' c = [] ∧
      S' (.un .A) = [] ∧ S' (.un .H) = [] ∧ S' (.un .T) = [] ∧
      ∀ j, j ≠ c → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .un .O → S' j = St j := by
  have hcA : c ≠ .un .A := (hc .A).symm
  have hx := xfer_run (M := prog) (self := self) (next := φ (.emit .hv)) (k := c)
    (ps := [⟨.un .A, EmitSS.U⟩]) hprog (single_nodupKeys EmitSS.U) (by simpa using hcA)
    a n v St hC
  obtain ⟨T', hrun, hTO, hTA, hTH, hTT, hTf⟩ :=
    bin_framed φ tgt hdone hemb n out (Flag.tag false)
      (addU [⟨.un .A, EmitSS.U⟩] n (update St c [])) (s1A St n c hcA.symm hA)
      ((s1 St n c (.un .H) (hc .H) (by decide)).trans hH)
      ((s1 St n c (.un .T) (hc .T) (by decide)).trans hT)
      ((s1 St n c (.un .O) (hc .O) (by decide)).trans hO)
  refine ⟨false, T', RunLe.mono ((hx.le le_rfl).trans hrun) (by omega), hTO, ?_, hTA, hTH,
    hTT, ?_⟩
  · rw [hTf c hcA (fun h => hc .H h.symm) (fun h => hc .T h.symm) (fun h => hc .O h.symm)]
    exact s1clr n c St hcA
  · intro j hjC hjA hjH hjT hjO
    rw [hTf j hjA hjH hjT hjO]
    exact s1 St n c j hjC hjA

/-- **Moving a counter into binary, unframed.** Let `c` be a stack other than the copies `un k`, let
`self` move the symbols of `c` as units onto `un A` and then enter the copy `φ` of the
unary-to-binary conversion with unframed output, and let `φ` send the label `done` to `tgt`. Start
at `self` with `n` units on `c`, with `un A`, `un H`, `un T` and `un X` empty and `un O` holding
`out`. Within `711 n + 307` steps the machine reaches `tgt` with `un O` holding `n` in binary
followed by `out`, with `c`, `un A`, `un H`, `un T` and `un X` empty and every other stack
unchanged. -/
theorem conv_raw (c : K) (self tgt : Lab) (φ : UnaryNat.Lab → Lab)
    (hc : ∀ k, K.un k ≠ c)
    (hprog : prog self = xfer c [⟨.un .A, EmitSS.U⟩] self (φ (.emit .hv)))
    (hdone : φ .done = tgt) (hemb : Embeds unEmb φ (UnaryNat.prog false) prog)
    (a : Γ c) (n : ℕ) (out : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hC : St c = cnt a n) (hA : St (.un .A) = []) (hH : St (.un .H) = [])
    (hT : St (.un .T) = []) (hO : St (.un .O) = out) (hX : St (.un .X) = []) :
    ∃ v' S', RunLe prog (711 * n + 307) ⟨some self, v, St⟩ ⟨some tgt, v', S'⟩ ∧
      S' (.un .O) = Computability.encodeNat n ++ out ∧ S' c = [] ∧
      S' (.un .A) = [] ∧ S' (.un .H) = [] ∧ S' (.un .T) = [] ∧ S' (.un .X) = [] ∧
      ∀ j, j ≠ c → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .un .O → j ≠ .un .X →
        S' j = St j := by
  have hcA : c ≠ .un .A := (hc .A).symm
  have hx := xfer_run (M := prog) (self := self) (next := φ (.emit .hv)) (k := c)
    (ps := [⟨.un .A, EmitSS.U⟩]) hprog (single_nodupKeys EmitSS.U) (by simpa using hcA)
    a n v St hC
  set S₁ := addU [(⟨.un .A, EmitSS.U⟩ : Σ k, Γ k)] n (update St c []) with hS₁
  obtain ⟨w, U, hrun, hUO, hUA, hUH, hUT, hUX, hUf⟩ :=
    UnaryNat.run_raw n out (Flag.tag false) (fun k => S₁ (.un k)) (s1A St n c hcA.symm hA)
      ((s1 St n c (.un .H) (hc .H) (by decide)).trans hH)
      ((s1 St n c (.un .T) (hc .T) (by decide)).trans hT)
      ((s1 St n c (.un .O) (hc .O) (by decide)).trans hO)
      ((s1 St n c (.un .X) (hc .X) (by decide)).trans hX)
  obtain ⟨T', hrunE, hAgree, hFrame⟩ :=
    runLe_embed (E := unEmb) (φ := φ) hemb hrun (unEmb_agree S₁)
  rw [hdone] at hrunE
  have hT' : ∀ k, T' (.un k) = U k := fun k => (hAgree k).trans (unEmb_map k (U k))
  refine ⟨w, T', RunLe.mono ((hx.le le_rfl).trans hrunE) (by omega), (hT' .O).trans hUO,
    (hFrame c hc).trans (s1clr n c St hcA), (hT' .A).trans hUA, (hT' .H).trans hUH,
    (hT' .T).trans hUT, (hT' .X).trans hUX, ?_⟩
  intro j hjC hjA hjH hjT hjO hjX
  cases j
  case un k =>
    have hkA : k ≠ .A := fun h => hjA (congrArg K.un h)
    have hkH : k ≠ .H := fun h => hjH (congrArg K.un h)
    have hkT : k ≠ .T := fun h => hjT (congrArg K.un h)
    have hkO : k ≠ .O := fun h => hjO (congrArg K.un h)
    have hkX : k ≠ .X := fun h => hjX (congrArg K.un h)
    exact (hT' k).trans ((hUf k hkA hkH hkT hkO hkX).trans (s1 St n c (.un k) hjC hjA))
  all_goals
    refine (hFrame _ fun k => ?_).trans (s1 St n c _ hjC (by simp))
    simp [unEmb]

/-- **Framing an arc.** With `un O` holding `p`, `|p| + 1` steps lead from `frm` to `ed` with
`un O` empty, the reverse of the frame of `p` prepended to `Z` and every other stack
unchanged. -/
theorem frm_run (p : List Bool) (v : Bool) (St : ∀ k, List (Γ k)) (hO : St (.un .O) = p) :
    ∃ v' S', Run prog (p.length + 1) ⟨some .frm, v, St⟩ ⟨some .ed, v', S'⟩ ∧
      S' (.un .O) = [] ∧ S' .Z = (delimit p).reverse ++ St .Z ∧
      ∀ j, j ≠ .un .O → j ≠ .Z → S' j = St j := by
  have hM : prog .frm = _ := rfl
  have hends : EndsBitBlock (some : Γ (.un .O) → Option Bool) [] := rfl
  have hSeq : St (.un .O) = p.map id ++ [] := by simp [hO, List.map_id]
  obtain ⟨S', hrun, ha, hb, hframe⟩ :=
    emitFrame_run hM (by decide) id (fun c => rfl) p [] v St hends hSeq
  refine ⟨false, S', hrun, ha, ?_, hframe⟩
  simpa [List.map_id] using hb

/-- **Moving a framed number onto the output.** With `un O` holding `p` and `W` empty,
`2 |p| + 2` steps lead from a label running `moveB (un O) W` and then `moveB W O` to `next`
with `p` prepended to `O`, `un O` and `W` empty and every other stack unchanged. -/
theorem move2_run (l₁ l₂ next : Lab)
    (h₁ : prog l₁ = moveB (.un .O) .W some id l₁ l₂)
    (h₂ : prog l₂ = moveB .W .O some id l₂ next)
    (p : List Bool) (v : Bool) (St : ∀ k, List (Γ k)) (hO : St (.un .O) = p)
    (hW : St .W = []) :
    ∃ v' S', Run prog (2 * p.length + 2) ⟨some l₁, v, St⟩ ⟨some next, v', S'⟩ ∧
      S' .O = p ++ St .O ∧ S' (.un .O) = [] ∧ S' .W = [] ∧
      ∀ j, j ≠ .un .O → j ≠ .W → j ≠ .O → S' j = St j := by
  have hS1 : St (.un .O) = p ++ [] := by simp [hO]
  obtain ⟨v₁, S₁, hr1, ha1, hb1, hf1⟩ :=
    moveB_run h₁ (by decide) p p [] v St hS1 rfl rfl
  have hW1 : S₁ .W = p.reverse ++ [] := by simp [hb1, hW]
  obtain ⟨v₂, S₂, hr2, ha2, hb2, hf2⟩ :=
    moveB_run h₂ (by decide) p.reverse p.reverse [] v₁ S₁ hW1 rfl rfl
  refine ⟨v₂, S₂, (hr1.trans hr2).of_eq (by simp only [List.length_reverse]; omega), ?_, ?_,
    ha2, ?_⟩
  · rw [hb2, hf1 .O (by decide) (by decide)]
    simp
  · rw [hf2 (.un .O) (by decide) (by decide)]
    exact ha1
  · intro j hjO hjW hjO'
    rw [hf2 j hjW hjO', hf1 j hjO hjW]

/-- **Moving the accumulator onto the output, doubled.** With `Z` holding `l`, `|l| + 1` steps
lead from `mvZ` to `mvN` with `Z` empty, the doubling of the reverse of `l` prepended to `O` and
every other stack unchanged. -/
theorem moveD_run : ∀ (l : List Bool) (v : Bool) (S : ∀ k, List (Γ k)), S .Z = l →
    ∃ S', Run prog (l.length + 1) ⟨some .mvZ, v, S⟩ ⟨some .mvN, false, S'⟩ ∧
      S' .Z = [] ∧ S' .O = dbl l.reverse ++ S .O ∧ ∀ k, k ≠ .Z → k ≠ .O → S' k = S k := by
  intro l
  induction l with
  | nil =>
    intro v S hS
    refine ⟨S, Run.single ?_, hS, by simp [dbl], fun _ _ _ => rfl⟩
    simp [prog, moveD, TM2.stepAux, hS]
  | cons c l ih =>
    intro v S hS
    set S₁ := update (update S .Z l) .O (true :: c :: S .O) with hS₁
    have h₁ : S₁ .Z = l := by simp [hS₁]
    obtain ⟨S', hrun, hz, ho, hk⟩ := ih c S₁ h₁
    have hstep : TM2.step prog ⟨some .mvZ, v, S⟩ = some ⟨some .mvZ, c, S₁⟩ := by
      simp [TM2.step, prog, moveD, TM2.stepAux, hS, hS₁]
    refine ⟨S', (Run.head hstep hrun).of_eq (by simp), hz, ?_, fun k hkz hko => ?_⟩
    · rw [ho, hS₁, update_self]
      simp [dbl, List.reverse_cons, List.flatMap_append]
    · rw [hk k hkz hko, hS₁, update_of_ne hko, update_of_ne hkz]

/-! ### Arcs -/

/-- The arc dispatcher on a nonempty remaining input. -/
private theorem ed_some (v : Bool) (St : ∀ k, List (Γ k))
    (hne : (St .X).head?.isNone = false) :
    TM2.stepAux (prog .ed) v St = ⟨some .rdU, false, St⟩ := by
  simp only [prog, TM2.stepAux, hne, id_eq, Bool.cond_false]

/-- The arc dispatcher at the end of the input. -/
private theorem ed_none (v : Bool) (St : ∀ k, List (Γ k))
    (hempty : (St .X).head?.isNone = true) :
    TM2.stepAux (prog .ed) v St = ⟨some .fin, true, St⟩ := by
  simp only [prog, TM2.stepAux, hempty, id_eq, Bool.cond_true]

/-- **One arc.** With clean scratch stacks and `X` holding `u` ones, a zero, `w` ones, a zero and
then `r`, within `720 (u + w + 2)` steps the machine goes from `ed` back to `ed` with clean
scratch stacks, `X` holding `r`, the reverse of the frame of the encoding of `(u, w)` prepended
to `Z`, and `O` and `N` unchanged. -/
theorem edge_run (u w : ℕ) (r : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hX : St .X =
      (List.replicate u true ++ false :: (List.replicate w true ++ false :: r)).map Sym.bit)
    (hc : Clean St) :
    ∃ v' S', RunLe prog (720 * (u + w + 2)) ⟨some .ed, v, St⟩ ⟨some .ed, v', S'⟩ ∧
      S' .X = r.map Sym.bit ∧ Clean S' ∧
      S' .Z = (delimit (bitEncode (u, w))).reverse ++ St .Z ∧
      ∀ j : K, j ≠ .X → j ≠ .U → j ≠ .V → j ≠ .Z → (∀ k, j ≠ .un k) → S' j = St j := by
  obtain ⟨a, as, ha⟩ : ∃ a as, List.replicate u true ++
      false :: (List.replicate w true ++ false :: r) = a :: as := by
    cases u with
    | zero => exact ⟨false, _, rfl⟩
    | succ n => exact ⟨true, _, rfl⟩
  have hpeek : (St .X).head?.isNone = false := by
    rw [hX, ha]
    rfl
  have h0 : RunLe prog 1 ⟨some .ed, v, St⟩ ⟨some .rdU, false, St⟩ :=
    (Run.single (ed_some v St hpeek)).le le_rfl
  obtain ⟨hcU, hcV, hcun⟩ := hc
  obtain ⟨v₁, S₁, hpair, hX₁, hU₁, hV₁, hfr₁⟩ := pair_some u w r false St hX hcU hcV
  have hun₁ : ∀ k, S₁ (.un k) = [] := fun k =>
    (hfr₁ (.un k) (by simp) (by simp) (by simp)).trans (hcun k)
  obtain ⟨v₃, S₃, hcv, hO₃, hV₃, hA₃, hH₃, hT₃, hX₃, hfr₃⟩ :=
    conv_raw .V .mvV .mvU binVLabel (fun _ => by simp) rfl rfl embeds_binV EmitSS.U w []
      v₁ S₁ hV₁ (hun₁ .A) (hun₁ .H) (hun₁ .T) (hun₁ .O) (hun₁ .X)
  have hU₃ : S₃ .U = cnt EmitSS.U u := by
    rw [hfr₃ .U (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hU₁
  obtain ⟨v₄, S₄, hcu, hO₄, hU₄, hA₄, hH₄, hT₄, hfr₄⟩ :=
    conv_framed .U .mvU .frm binULabel (fun _ => by simp) rfl rfl embeds_binU EmitSS.U u
      (Computability.encodeNat w ++ []) v₃ S₃ hU₃ hA₃ hH₃ hT₃ hO₃
  obtain ⟨v₅, S₅, hfrm, hUO₅, hZ₅, hfr₅⟩ :=
    frm_run (delimit (Computability.encodeNat u) ++ (Computability.encodeNat w ++ []))
      v₄ S₄ hO₄
  have hb : ∀ j : K, j ≠ .X → j ≠ .U → j ≠ .V → j ≠ .Z → (∀ k, j ≠ .un k) → S₅ j = St j := by
    intro j hjX hjU hjV hjZ hjun
    rw [hfr₅ j (hjun .O) hjZ, hfr₄ j hjU (hjun .A) (hjun .H) (hjun .T) (hjun .O),
      hfr₃ j hjV (hjun .A) (hjun .H) (hjun .T) (hjun .O) (hjun .X), hfr₁ j hjX hjU hjV]
  have hX₅ : S₅ .X = r.map Sym.bit := by
    rw [hfr₅ .X (by decide) (by decide),
      hfr₄ .X (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr₃ .X (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hX₁
  have hU₅ : S₅ .U = [] := by
    rw [hfr₅ .U (by decide) (by decide)]
    exact hU₄
  have hV₅ : S₅ .V = [] := by
    rw [hfr₅ .V (by decide) (by decide),
      hfr₄ .V (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hV₃
  have hun₅ : ∀ k, S₅ (.un k) = [] := by
    intro k
    by_cases hkO : k = .O
    · subst hkO
      exact hUO₅
    rw [hfr₅ (K.un k) (fun h => hkO (K.un.inj h)) (by simp)]
    by_cases hkA : k = .A
    · subst hkA; exact hA₄
    by_cases hkH : k = .H
    · subst hkH; exact hH₄
    by_cases hkT : k = .T
    · subst hkT; exact hT₄
    rw [hfr₄ (K.un k) (by simp) (fun h => hkA (K.un.inj h)) (fun h => hkH (K.un.inj h))
      (fun h => hkT (K.un.inj h)) (fun h => hkO (K.un.inj h))]
    by_cases hkX : k = .X
    · subst hkX; exact hX₃
    rw [hfr₃ (K.un k) (by simp) (fun h => hkA (K.un.inj h)) (fun h => hkH (K.un.inj h))
      (fun h => hkT (K.un.inj h)) (fun h => hkO (K.un.inj h)) (fun h => hkX (K.un.inj h))]
    exact hun₁ k
  have hZ₄ : S₄ .Z = St .Z := by
    rw [hfr₄ .Z (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr₃ .Z (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr₁ .Z (by decide) (by decide) (by decide)]
  have hpbit : delimit (Computability.encodeNat u) ++ (Computability.encodeNat w ++ []) =
      bitEncode (u, w) := by
    change _ = delimit (bitEncode u) ++ bitEncode w
    rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat, List.append_nil]
  have hu := EmitSS.encodeNat_length_le u
  have hw := EmitSS.encodeNat_length_le w
  have hrun : RunLe prog (720 * (u + w + 2)) ⟨some .ed, v, St⟩ ⟨some .ed, v₅, S₅⟩ := by
    have h := h0.trans (hpair.le le_rfl)
    have h := h.trans hcv
    have h := h.trans hcu
    have h := h.trans (hfrm.le le_rfl)
    refine RunLe.mono h ?_
    simp only [List.length_append, length_delimit, List.length_nil]
    omega
  refine ⟨v₅, S₅, hrun, hX₅, ⟨hU₅, hV₅, hun₅⟩, ?_, hb⟩
  rw [hZ₅, hpbit, hZ₄]

/-- **All arcs.** With clean scratch stacks and `X` holding the edge bits of `es`, within
`720 m + 1` steps, `m` the number of edge bits, the machine goes from `ed` to `fin` with the
reverse of the canonical encoding of `es` prepended to `Z` and `O` and `N` unchanged. -/
theorem edges_run (es : List (ℕ × ℕ)) : ∀ (v : Bool) (St : ∀ k, List (Γ k)),
    St .X = (edgeBits es).map Sym.bit → Clean St →
    ∃ v' S', RunLe prog (720 * (edgeBits es).length + 1) ⟨some .ed, v, St⟩
      ⟨some .fin, v', S'⟩ ∧ S' .Z = (bitEncode es).reverse ++ St .Z ∧ Clean S' ∧
      ∀ j : K, j ≠ .X → j ≠ .U → j ≠ .V → j ≠ .Z → (∀ k, j ≠ .un k) → S' j = St j := by
  induction es with
  | nil =>
    intro v St hX hc
    have hpeek0 : (St .X).head?.isNone = true := by
      rw [hX]
      rfl
    exact ⟨true, St, (Run.single (ed_none v St hpeek0)).le (by omega), by simp [bitEncode_list], hc,
      fun _ _ _ _ _ _ => rfl⟩
  | cons e es IH =>
    intro v St hX hc
    have heq : edgeBits (e :: es) = List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.flatMap_cons, List.append_assoc]
    have hXe : St .X = (List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ false :: edgeBits es)).map Sym.bit := by
      rw [hX, heq]
    obtain ⟨v₁, S₁, hedge, hX₁, hc₁, hZ₁, hb₁⟩ :=
      edge_run e.1 e.2 (edgeBits es) v St hXe hc
    obtain ⟨v₂, S₂, hIH, hZ₂, hc₂, hb₂⟩ := IH v₁ S₁ hX₁ hc₁
    refine ⟨v₂, S₂, RunLe.mono (RunLe.trans hedge hIH) ?_, ?_, hc₂,
      fun j h1 h2 h3 h4 h5 => (hb₂ j h1 h2 h3 h4 h5).trans (hb₁ j h1 h2 h3 h4 h5)⟩
    · rw [heq]
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
    · rw [hZ₂, hZ₁]
      simp [bitEncode_list, List.reverse_append, List.append_assoc]

/-- Reaching the failure label from a failed arc parse. -/
private theorem bad_aux (n : ℕ) : ∀ (r : List Bool), r.length ≤ n →
    decodeEs r = none → ∀ (v : Bool) (St : ∀ k, List (Γ k)),
    St .X = r.map Sym.bit → Clean St →
    ∃ v' S', RunLe prog (720 * r.length + 3) ⟨some .ed, v, St⟩
      ⟨some .bad, v', S'⟩ ∧ S' .O = St .O := by
  induction n with
  | zero =>
    intro r hlen hnone v St hX hc
    cases r with
    | nil =>
      rw [decodeEs_nil] at hnone
      exact absurd hnone (by decide)
    | cons b bs =>
      simp only [List.length_cons] at hlen
      omega
  | succ n IH =>
    intro r hlen hnone v St hX hc
    by_cases hr0 : r = []
    · subst hr0
      rw [decodeEs_nil] at hnone
      exact absurd hnone (by decide)
    · have hne : St .X ≠ [] := by
        rw [hX]
        exact fun hcon => hr0 (List.map_eq_nil_iff.mp hcon)
      have hpeek : (St .X).head?.isNone = false := by
        cases hX' : St .X with
        | nil => exact absurd hX' hne
        | cons b bs => rfl
      have h0 : RunLe prog 1 ⟨some .ed, v, St⟩ ⟨some .rdU, false, St⟩ :=
        (Run.single (ed_some v St hpeek)).le le_rfl
      cases h₁ : readUnaryLength r with
      | none =>
        obtain ⟨v₁, S₁, hpair, hfr⟩ := pair_none r (Or.inl h₁) false St hX
        refine ⟨v₁, S₁, RunLe.mono (h0.trans (hpair.le le_rfl)) (by omega), ?_⟩
        exact hfr .O (by decide) (by decide) (by decide)
      | some uv =>
        obtain ⟨u, r'⟩ := uv
        cases h₂ : readUnaryLength r' with
        | none =>
          obtain ⟨v₁, S₁, hpair, hfr⟩ := pair_none r (Or.inr ⟨u, r', h₁, h₂⟩) false St hX
          refine ⟨v₁, S₁, RunLe.mono (h0.trans (hpair.le le_rfl)) (by omega), ?_⟩
          exact hfr .O (by decide) (by decide) (by decide)
        | some wv =>
          obtain ⟨w, r''⟩ := wv
          have hEq := decodeEs_of_some_some h₁ h₂
          rw [hEq] at hnone
          have hnone'' : decodeEs r'' = none := Option.map_eq_none_iff.mp hnone
          have hrEq : r = List.replicate u true ++
              false :: (List.replicate w true ++ false :: r'') := by
            rw [(readUnaryLength_eq_some_iff r u r').mp h₁,
              (readUnaryLength_eq_some_iff r' w r'').mp h₂]
          have hXedge : St .X = (List.replicate u true ++
              false :: (List.replicate w true ++ false :: r'')).map Sym.bit := by
            rw [hX, hrEq]
          obtain ⟨v₁, S₁, hedge, hX₁, hc₁, hZ₁, hb₁⟩ := edge_run u w r'' v St hXedge hc
          have hlt : r''.length + u + w + 2 = r.length := by
            rw [hrEq]
            simp only [List.length_append, List.length_cons, List.length_replicate]
            omega
          obtain ⟨v₂, S₂, hbad, hO₂⟩ := IH r'' (by omega) hnone'' v₁ S₁ hX₁ hc₁
          refine ⟨v₂, S₂, RunLe.mono (hedge.trans hbad) (by omega), ?_⟩
          rw [hO₂, hb₁ .O (by decide) (by decide) (by decide) (by decide) (fun _ => by simp)]

/-- **Undecodable arcs.** With clean scratch stacks and `X` holding, as bit symbols, a bit string
`r` on which the edge-list decoder fails, within `720 |r| + 3` steps the machine goes from `ed` to
`bad` with `O` unchanged. -/
theorem edges_bad (r : List Bool) (h : decodeEs r = none) :
    ∀ (v : Bool) (St : ∀ k, List (Γ k)), St .X = r.map Sym.bit → Clean St →
    ∃ v' S', RunLe prog (720 * r.length + 3) ⟨some .ed, v, St⟩ ⟨some .bad, v', S'⟩ ∧
      S' .O = St .O := fun v St hX hc => bad_aux r.length r le_rfl h v St hX hc

/-- **Writing the empty instance.** For a Boolean state `v` and stack contents `St`, one step
leads from label `bad` with state `v` and stacks `St` to label `done` with state `v` and the stacks
`St` in which `[false, false, false]` is prepended to `O`. -/
theorem bad_run (v : Bool) (St : ∀ k, List (Γ k)) :
    Run prog 1 ⟨some .bad, v, St⟩
      ⟨some .done, v, update St .O ([false, false, false] ++ St .O)⟩ :=
  emitR_run rfl v St

/-! ### Writing the output -/

/-- **Copying the vertex count.** With `N` holding `n` units and `N1`, `N2`, `N3` empty, `n + 1`
steps lead from `fin` to `qd` with `n` units on each of `N1`, `N2`, `N3` and every stack other
than `N` and these three unchanged. -/
theorem fin_run (n : ℕ) (v : Bool) (St : ∀ k, List (Γ k)) (hN : St .N = cnt EmitSS.U n)
    (h1 : St .N1 = []) (h2 : St .N2 = []) (h3 : St .N3 = []) :
    ∃ S', Run prog (n + 1) ⟨some .fin, v, St⟩ ⟨some .qd, false, S'⟩ ∧
      S' .N1 = cnt EmitSS.U n ∧ S' .N2 = cnt EmitSS.U n ∧ S' .N3 = cnt EmitSS.U n ∧
      ∀ j, j ≠ .N → j ≠ .N1 → j ≠ .N2 → j ≠ .N3 → S' j = St j := by
  have hx := xfer_run (M := prog) (self := .fin) (next := .qd) (k := .N)
    (ps := [⟨.N1, EmitSS.U⟩, ⟨.N2, EmitSS.U⟩, ⟨.N3, EmitSS.U⟩]) rfl
    (by simp [List.NodupKeys, List.keys]) (by simp [List.keys]) EmitSS.U n v St hN
  refine ⟨_, hx, ?_, ?_, ?_, ?_⟩
  · simp [addU, List.dlookup, h1]
  · simp [addU, List.dlookup, h2]
  · simp [addU, List.dlookup, h3]
  · intro j h0 h1' h2' h3'
    have hk : j ∉ ([⟨.N1, EmitSS.U⟩, ⟨.N2, EmitSS.U⟩, ⟨.N3, EmitSS.U⟩] :
        List (Σ k, Γ k)).keys := by
      simp [List.keys, h1', h2', h3']
    rw [addU_of_not_mem hk, Function.update_of_ne h0]

/-- **The query loop.** With `N1` holding `k` units, `Tq`, `W` and every copy `un i` empty and
`O` holding `out`, within `1000 (k + 1)²` steps the machine goes from `qd` to `lsf` with the
query part of `k` prepended to `O`, `W` and every `un i` empty, and every stack other than `O`,
`N1`, `Tq`, `W` and the copies unchanged. -/
theorem q_run : ∀ (k : ℕ) (out : List Bool) (v : Bool) (St : ∀ k, List (Γ k)),
    St .N1 = cnt EmitSS.U k → St .Tq = [] → St .W = [] → (∀ i, St (.un i) = []) →
    St .O = out →
    ∃ v' S', RunLe prog (1000 * (k + 1) ^ 2) ⟨some .qd, v, St⟩ ⟨some .lsf, v', S'⟩ ∧
      S' .O = qPart k ++ out ∧ S' .W = [] ∧ (∀ i, S' (.un i) = []) ∧
      ∀ j, j ≠ .O → j ≠ .N1 → j ≠ .Tq → j ≠ .W → (∀ i, j ≠ .un i) → S' j = St j := by
  intro k
  induction k with
  | zero =>
    intro out v St hN1 hTq hW hun hO
    have h := decr_run_zero (M := prog) (self := .qd) (ifZero := .lsf) (ifPos := .qc1)
      (k := .N1) rfl v (by simpa using hN1)
    exact ⟨_, St, h.le (by norm_num), by simp [qPart, hO], hW, hun,
      fun _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    intro out v St hN1 hTq hW hun hO
    have r1 := decr_run_cnt (M := prog) (self := .qd) (ifZero := .lsf) (ifPos := .qc1)
      (k := .N1) rfl v hN1
    set S₁ := update St .N1 (cnt EmitSS.U k) with hS₁
    have r2 := copy_run (M := prog) (a := .N1) (c := .un .A) (t := .Tq) (l₁ := .qc1)
      (l₂ := .qc2) (next := .binQ (.emit .hv)) rfl rfl (by decide) (by decide) (by decide)
      k 0 (Flag.tag true) S₁ (by simp [hS₁]) (by simp [hS₁, hun .A]) (by simp [hS₁, hTq])
    set S₂ := update S₁ (.un .A) (cnt EmitSS.U (k + 0)) with hS₂
    obtain ⟨S₃, r3, hO₃, hA₃, hH₃, hT₃, hf₃⟩ :=
      bin_framed binQLabel .qm1 rfl embeds_binQ k [] (Flag.tag false) S₂ (by simp [hS₂])
        (by simp [hS₂, hS₁, hun .H]) (by simp [hS₂, hS₁, hun .T]) (by simp [hS₂, hS₁, hun .O])
    obtain ⟨v₄, S₄, r4, hO₄, hUO₄, hW₄, hf₄⟩ :=
      move2_run .qm1 .qm2 .qd rfl rfl (delimit (Computability.encodeNat k) ++ []) false S₃ hO₃
        (by rw [hf₃ .W (by decide) (by decide) (by decide) (by decide)]; simp [hS₂, hS₁, hW])
    have hN1₄ : S₄ .N1 = cnt EmitSS.U k := by
      rw [hf₄ .N1 (by decide) (by decide) (by decide),
        hf₃ .N1 (by decide) (by decide) (by decide) (by decide)]
      simp [hS₂, hS₁]
    have hTq₄ : S₄ .Tq = [] := by
      rw [hf₄ .Tq (by decide) (by decide) (by decide),
        hf₃ .Tq (by decide) (by decide) (by decide) (by decide)]
      simp [hS₂, hS₁, hTq]
    have hun₄ : ∀ i, S₄ (.un i) = [] := by
      intro i
      by_cases hiO : i = .O
      · subst hiO
        exact hUO₄
      rw [hf₄ (.un i) (fun h => hiO (K.un.inj h)) (by simp) (by simp)]
      by_cases hiA : i = .A
      · subst hiA
        exact hA₃
      by_cases hiH : i = .H
      · subst hiH
        exact hH₃
      by_cases hiT : i = .T
      · subst hiT
        exact hT₃
      rw [hf₃ (.un i) (fun h => hiA (K.un.inj h)) (fun h => hiH (K.un.inj h))
        (fun h => hiT (K.un.inj h)) (fun h => hiO (K.un.inj h)), hS₂,
        Function.update_of_ne (fun h => hiA (K.un.inj h)), hS₁, Function.update_of_ne (by simp)]
      exact hun i
    have hO₄' : S₄ .O = delimit (Computability.encodeNat k) ++ out := by
      rw [hO₄, hf₃ .O (by decide) (by decide) (by decide) (by decide)]
      simp [hS₂, hS₁, hO]
    obtain ⟨v₅, S₅, r5, hO₅, hW₅, hun₅, hf₅⟩ :=
      ih (delimit (Computability.encodeNat k) ++ out) v₄ S₄ hN1₄ hTq₄ hW₄ hun₄ hO₄'
    refine ⟨v₅, S₅, ?_, ?_, hW₅, hun₅, ?_⟩
    · have h := (((r1.le le_rfl).trans (r2.le le_rfl)).trans r3).trans (r4.le le_rfl)
      refine RunLe.mono (h.trans r5) ?_
      have hk := EmitSS.encodeNat_length_le k
      have hsq : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * k + 3 := by ring
      simp only [List.length_append, length_delimit, List.length_nil]
      rw [hsq]
      generalize (k + 1) ^ 2 = a
      omega
    · rw [hO₅, qPart_succ, List.append_assoc]
    · intro j hjO hjN1 hjTq hjW hjun
      rw [hf₅ j hjO hjN1 hjTq hjW hjun, hf₄ j (hjun .O) hjW hjO,
        hf₃ j (hjun .A) (hjun .H) (hjun .T) (hjun .O), hS₂, Function.update_of_ne (hjun .A),
        hS₁, Function.update_of_ne hjN1]

/-- **The labels, the arcs and the vertex count.** With `N2` and `N3` holding `n` units, `Z`
holding the reverse of `F`, and `W` and every copy `un i` empty, within `|F| + 720 n + 320` steps
the machine goes from `lsf` to `done` with the frame of `n` in binary, the doubling of `F`,
`false`, `n` copies of `lsBlk` and `false` prepended to `O`. -/
theorem tail_run (n : ℕ) (F : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hN2 : St .N2 = cnt EmitSS.U n) (hN3 : St .N3 = cnt EmitSS.U n) (hZ : St .Z = F.reverse)
    (hW : St .W = []) (hun : ∀ i, St (.un i) = []) :
    ∃ v' S', RunLe prog (F.length + 720 * n + 320) ⟨some .lsf, v, St⟩ ⟨some .done, v', S'⟩ ∧
      S' .O = delimit (Computability.encodeNat n) ++
        (dbl F ++ false :: (rep lsBlk n ++ false :: St .O)) := by
  have r1 := emit_run (M := prog) (self := .lsf) (next := .lsB) (k := .O) (xs := [false]) rfl
    v St
  set S₁ := update St .O ([false].reverse ++ St .O) with hS₁
  have r2 := xferE_run (M := prog) (self := .lsB) (next := .esf) (k := .N2) (o := .O)
    (ys := lsBlk) rfl (by decide) EmitSS.U n v S₁ (by simp [hS₁, hN2])
  set S₂ := update (update S₁ .N2 []) .O (rep lsBlk n ++ S₁ .O) with hS₂
  have r3 := emit_run (M := prog) (self := .esf) (next := .mvZ) (k := .O) (xs := [false]) rfl
    (Flag.tag false) S₂
  set S₃ := update S₂ .O ([false].reverse ++ S₂ .O) with hS₃
  obtain ⟨S₄, r4, hZ₄, hO₄, hf₄⟩ :=
    moveD_run F.reverse (Flag.tag false) S₃ (by simp [hS₃, hS₂, hS₁, hZ])
  have hun₄ : ∀ i, S₄ (.un i) = [] := fun i => by
    rw [hf₄ _ (by simp) (by simp)]
    simp [hS₃, hS₂, hS₁, hun i]
  obtain ⟨v₅, S₅, r5, hO₅, -, -, -, -, hf₅⟩ :=
    conv_framed .N3 .mvN .nm1 binNLabel (fun _ => by simp) rfl rfl embeds_binN EmitSS.U n []
      false S₄ (by rw [hf₄ .N3 (by decide) (by decide)]; simp [hS₃, hS₂, hS₁, hN3])
      (hun₄ .A) (hun₄ .H) (hun₄ .T) (hun₄ .O)
  obtain ⟨v₆, S₆, r6, hO₆, -, -, -⟩ :=
    move2_run .nm1 .nm2 .done rfl rfl (delimit (Computability.encodeNat n) ++ []) v₅ S₅ hO₅
      (by
        rw [hf₅ .W (by decide) (by decide) (by decide) (by decide) (by decide),
          hf₄ .W (by decide) (by decide)]
        simp [hS₃, hS₂, hS₁, hW])
  refine ⟨v₆, S₆, ?_, ?_⟩
  · have h := (((r1.le le_rfl).trans (r2.le le_rfl)).trans (r3.le le_rfl)).trans (r4.le le_rfl)
    refine RunLe.mono ((h.trans r5).trans (r6.le le_rfl)) ?_
    have hn := EmitSS.encodeNat_length_le n
    simp only [List.length_append, length_delimit, List.length_nil, List.length_reverse]
    omega
  · rw [hO₆, hf₅ .O (by decide) (by decide) (by decide) (by decide) (by decide), hO₄,
      List.reverse_reverse]
    simp [hS₃, hS₂, hS₁]

/-! ### The whole run -/

/-- **Run of the PATH-to-compatibility converter.** Start at `start` with the bit symbols of `x`
on `X` and every other stack empty. Within `3000 (|x| + 1)²` steps the machine reaches `done` with
`convPath x` on `O`. -/
theorem run (x : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hX : St .X = x.map Sym.bit) (h0 : ∀ k, k ≠ .X → St k = []) :
    ∃ v' S', RunLe prog (3000 * (x.length + 1) ^ 2) ⟨some start, v, St⟩ ⟨some .done, v', S'⟩ ∧
      S' .O = convPath x := by
  have hO0 : St .O = [] := h0 .O (by decide)
  have hsq : x.length + 1 ≤ (x.length + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hpow : ∀ m, m ≤ x.length → (m + 1) ^ 2 ≤ (x.length + 1) ^ 2 :=
    fun m hm => Nat.pow_le_pow_left (by omega) 2
  generalize hB : (x.length + 1) ^ 2 = B at hsq hpow ⊢
  cases h₁ : readUnaryLength x with
  | none =>
    obtain ⟨v₁, S₁, hrd, hfr⟩ := read_none .Dp .rdS .rdT EmitSS.U (by decide) rfl x h₁ v St hX
    have hO₁ : S₁ .O = [] := (hfr .O (by decide) (by decide)).trans hO0
    have hconv : convPath x = [false, false, false] := by simp [convPath, Path.decodeP, h₁]
    refine ⟨v₁, _, RunLe.mono ((hrd.le le_rfl).trans ((bad_run v₁ S₁).le le_rfl)) (by omega), ?_⟩
    rw [Function.update_self, hO₁, List.append_nil, hconv]
  | some st =>
    obtain ⟨s, r₁⟩ := st
    have hx₁ : x = List.replicate s true ++ false :: r₁ :=
      (readUnaryLength_eq_some_iff x s r₁).mp h₁
    have hlen₁ : x.length = s + 1 + r₁.length := by
      rw [hx₁]
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
    obtain ⟨v₁, S₁, hrd₁, hX₁, -, hfr₁⟩ :=
      read_some .Dp .rdS .rdT EmitSS.U (by decide) rfl s r₁ v St (by rw [hX, hx₁])
    cases h₂ : readUnaryLength r₁ with
    | none =>
      obtain ⟨v₂, S₂, hrd₂, hfr₂⟩ :=
        read_none .Dp .rdT .rdN EmitSS.U (by decide) rfl r₁ h₂ v₁ S₁ hX₁
      have hO₂ : S₂ .O = [] := by
        rw [hfr₂ .O (by decide) (by decide), hfr₁ .O (by decide) (by decide)]
        exact hO0
      have hconv : convPath x = [false, false, false] := by
        simp [convPath, Path.decodeP, h₁, h₂]
      refine ⟨v₂, _, RunLe.mono (((hrd₁.le le_rfl).trans (hrd₂.le le_rfl)).trans
        ((bad_run v₂ S₂).le le_rfl)) (by omega), ?_⟩
      rw [Function.update_self, hO₂, List.append_nil, hconv]
    | some tt =>
      obtain ⟨t, r₂⟩ := tt
      have hr₁ : r₁ = List.replicate t true ++ false :: r₂ :=
        (readUnaryLength_eq_some_iff r₁ t r₂).mp h₂
      have hlen₂ : r₁.length = t + 1 + r₂.length := by
        rw [hr₁]
        simp only [List.length_append, List.length_cons, List.length_replicate]
        omega
      obtain ⟨v₂, S₂, hrd₂, hX₂, -, hfr₂⟩ :=
        read_some .Dp .rdT .rdN EmitSS.U (by decide) rfl t r₂ v₁ S₁ (by rw [hX₁, hr₁])
      have hS₂ : ∀ j, j ≠ .X → j ≠ .Dp → S₂ j = St j :=
        fun j hjX hjD => (hfr₂ j hjX hjD).trans (hfr₁ j hjX hjD)
      cases hE : decodeE r₂ with
      | some nx =>
        obtain ⟨n, es⟩ := nx
        have hr₂ : r₂ = List.replicate n true ++ false :: edgeBits es := by
          rw [← encodeE_of_decodeE hE, encodeE_eq]
        have hlen₃ : r₂.length = n + 1 + (edgeBits es).length := by
          rw [hr₂]
          simp only [List.length_append, List.length_cons, List.length_replicate]
          omega
        obtain ⟨v₃, S₃, hrd₃, hX₃, hN₃, hfr₃⟩ :=
          read_some .N .rdN .ed EmitSS.U (by decide) rfl n (edgeBits es) v₂ S₂ (by rw [hX₂, hr₂])
        have hS₃ : ∀ j, j ≠ .X → j ≠ .Dp → j ≠ .N → S₃ j = St j :=
          fun j hjX hjD hjN => (hfr₃ j hjX hjN).trans (hS₂ j hjX hjD)
        have hc₃ : Clean S₃ :=
          ⟨(hS₃ .U (by decide) (by decide) (by decide)).trans (h0 .U (by decide)),
            (hS₃ .V (by decide) (by decide) (by decide)).trans (h0 .V (by decide)),
            fun k => (hS₃ (.un k) (by simp) (by simp) (by simp)).trans (h0 (.un k) (by simp))⟩
        have hN₃' : S₃ .N = cnt EmitSS.U n := by
          rw [hN₃, hS₂ .N (by decide) (by decide), h0 .N (by decide), List.append_nil]
        obtain ⟨v₄, S₄, hed, hZ₄, hc₄, hb₄⟩ := edges_run es v₃ S₃ hX₃ hc₃
        have hE4 : ∀ j, j ≠ .X → j ≠ .Dp → j ≠ .N → j ≠ .U → j ≠ .V → j ≠ .Z →
            (∀ k, j ≠ .un k) → S₄ j = [] := fun j hjX hjD hjN hjU hjV hjZ hjun => by
          rw [hb₄ j hjX hjU hjV hjZ hjun, hS₃ j hjX hjD hjN]
          exact h0 j hjX
        have hZ₄' : S₄ .Z = (bitEncode es).reverse := by
          rw [hZ₄, hS₃ .Z (by decide) (by decide) (by decide), h0 .Z (by decide),
            List.append_nil]
        have hN₄ : S₄ .N = cnt EmitSS.U n := by
          rw [hb₄ .N (by decide) (by decide) (by decide) (by decide) (fun _ => by simp), hN₃']
        obtain ⟨S₅, hfin, hN1₅, hN2₅, hN3₅, hf₅⟩ :=
          fin_run n v₄ S₄ hN₄
            (hE4 .N1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (fun _ => by simp))
            (hE4 .N2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (fun _ => by simp))
            (hE4 .N3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (fun _ => by simp))
        obtain ⟨v₆, S₆, hq, hO₆, hW₆, hun₆, hf₆⟩ :=
          q_run n [] false S₅ hN1₅
            (by
              rw [hf₅ .Tq (by decide) (by decide) (by decide) (by decide)]
              exact hE4 .Tq (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (fun _ => by simp))
            (by
              rw [hf₅ .W (by decide) (by decide) (by decide) (by decide)]
              exact hE4 .W (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (fun _ => by simp))
            (fun i => by
              rw [hf₅ (.un i) (by simp) (by simp) (by simp) (by simp)]
              exact hc₄.2.2 i)
            (by
              rw [hf₅ .O (by decide) (by decide) (by decide) (by decide)]
              exact hE4 .O (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (fun _ => by simp))
        obtain ⟨v₇, S₇, htail, hO₇⟩ :=
          tail_run n (bitEncode es) v₆ S₆
            (by
              rw [hf₆ .N2 (by decide) (by decide) (by decide) (by decide) (fun _ => by simp)]
              exact hN2₅)
            (by
              rw [hf₆ .N3 (by decide) (by decide) (by decide) (by decide) (fun _ => by simp)]
              exact hN3₅)
            (by
              rw [hf₆ .Z (by decide) (by decide) (by decide) (by decide) (fun _ => by simp),
                hf₅ .Z (by decide) (by decide) (by decide) (by decide)]
              exact hZ₄')
            hW₆ hun₆
        refine ⟨v₇, S₇, ?_, ?_⟩
        · have h := (((hrd₁.le le_rfl).trans (hrd₂.le le_rfl)).trans (hrd₃.le le_rfl)).trans hed
          refine RunLe.mono (((h.trans (hfin.le le_rfl)).trans hq).trans htail) ?_
          have hF := length_bitEncode_arcs_le es
          have hn := hpow n (by omega)
          generalize (n + 1) ^ 2 = A at hn ⊢
          omega
        · rw [hO₇, hO₆, List.append_nil,
            show convPath x = bitEncode (pathToCompatibility n es) by
              simp [convPath, Path.decodeP, h₁, h₂, hE],
            bitEncode_pathToCompatibility, compatOut]
      | none =>
        cases h₃ : readUnaryLength r₂ with
        | none =>
          obtain ⟨v₃, S₃, hrd₃, hfr₃⟩ :=
            read_none .N .rdN .ed EmitSS.U (by decide) rfl r₂ h₃ v₂ S₂ hX₂
          have hO₃ : S₃ .O = [] := by
            rw [hfr₃ .O (by decide) (by decide), hS₂ .O (by decide) (by decide)]
            exact hO0
          have hconv : convPath x = [false, false, false] := by
            simp [convPath, Path.decodeP, h₁, h₂, hE]
          refine ⟨v₃, _, RunLe.mono ((((hrd₁.le le_rfl).trans (hrd₂.le le_rfl)).trans
            (hrd₃.le le_rfl)).trans ((bad_run v₃ S₃).le le_rfl)) (by omega), ?_⟩
          rw [Function.update_self, hO₃, List.append_nil, hconv]
        | some nr =>
          obtain ⟨n, r₃⟩ := nr
          have hnone : decodeEs r₃ = none := by
            have h := hE
            simp only [decodeE, h₃] at h
            exact Option.map_eq_none_iff.mp h
          have hr₂ : r₂ = List.replicate n true ++ false :: r₃ :=
            (readUnaryLength_eq_some_iff r₂ n r₃).mp h₃
          have hlen₃ : r₂.length = n + 1 + r₃.length := by
            rw [hr₂]
            simp only [List.length_append, List.length_cons, List.length_replicate]
            omega
          obtain ⟨v₃, S₃, hrd₃, hX₃, -, hfr₃⟩ :=
            read_some .N .rdN .ed EmitSS.U (by decide) rfl n r₃ v₂ S₂ (by rw [hX₂, hr₂])
          have hS₃ : ∀ j, j ≠ .X → j ≠ .Dp → j ≠ .N → S₃ j = St j :=
            fun j hjX hjD hjN => (hfr₃ j hjX hjN).trans (hS₂ j hjX hjD)
          have hc₃ : Clean S₃ :=
            ⟨(hS₃ .U (by decide) (by decide) (by decide)).trans (h0 .U (by decide)),
              (hS₃ .V (by decide) (by decide) (by decide)).trans (h0 .V (by decide)),
              fun k => (hS₃ (.un k) (by simp) (by simp) (by simp)).trans (h0 (.un k) (by simp))⟩
          obtain ⟨v₄, S₄, hbad4, hO₄⟩ := edges_bad r₃ hnone v₃ S₃ hX₃ hc₃
          have hO₄' : S₄ .O = [] :=
            hO₄.trans ((hS₃ .O (by decide) (by decide) (by decide)).trans hO0)
          have hconv : convPath x = [false, false, false] := by
            simp [convPath, Path.decodeP, h₁, h₂, hE]
          refine ⟨v₄, _, RunLe.mono ((((hrd₁.le le_rfl).trans (hrd₂.le le_rfl)).trans
            (hrd₃.le le_rfl)).trans (hbad4.trans ((bad_run v₄ S₄).le le_rfl))) (by omega), ?_⟩
          rw [Function.update_self, hO₄', List.append_nil, hconv]

end Cslib.Complexity.Karp.EmitCompat

namespace Cslib.Complexity.Karp

open MetaMathlibExt.ComplexityTheory

/-- **The PATH-to-compatibility converter as a host component.** Its twenty-seven stacks, its
labels and its program are those of the machine, and the list of its stacks names each stack
exactly once. -/
abbrev convPathComp : Host.Comp where
  K := EmitCompat.K
  Γ := EmitCompat.Γ
  finΓ k := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals try infer_instance
    cases k <;> infer_instance
  L := EmitCompat.Lab
  prog := EmitCompat.prog
  ks := [.X, .O, .N, .N1, .N2, .N3, .Tq, .U, .V, .Dp, .Z, .W, .un .X, .un .O, .un .A, .un .H,
    .un .N, .un .M, .un .C, .un .S1, .un .S2, .un .Y, .un .Z, .un .T, .un .L, .un .R, .un .Rt]
  ks_nodup := by decide
  mem_ks k := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> try decide
    cases k <;> decide

/-- **The PATH-to-compatibility map is polynomial-time.** `convPath`, which sends the PATH
encoding of `(s, t, n, E)` to the canonical encoding of `pathToCompatibility n E` and every other
bit string to `false, false, false`, is computable in polynomial time. -/
theorem isPolyTime_convPath : IsPolyTime convPath := by
  have hdone : convPathComp.prog EmitCompat.Lab.done = .halt := rfl
  refine Host.isPolyTime_reduction (c := convPathComp)
    (cX := EmitCompat.K.X) (cO := EmitCompat.K.O)
    (gX := SatVerifier.Sym.bit) (start := EmitCompat.start)
    (done := EmitCompat.Lab.done) (eO := Equiv.refl _)
    (f := convPath)
    (p := Polynomial.C 3000 * (Polynomial.X + 1) ^ 2) hdone
    fun x => ?_
  obtain ⟨v', S', hrun, hO⟩ :=
    EmitCompat.run x false
      (Function.update (fun _ => []) EmitCompat.K.X (x.map SatVerifier.Sym.bit))
      (by simp) (fun k hk => Function.update_of_ne hk _ _)
  refine ⟨v', S', ?_, ?_⟩
  · have heval : (Polynomial.C 3000 * (Polynomial.X + 1) ^ 2).eval x.length =
        3000 * (x.length + 1) ^ 2 := by simp
    rw [heval]
    exact hrun
  · simpa using hO

end Cslib.Complexity.Karp
