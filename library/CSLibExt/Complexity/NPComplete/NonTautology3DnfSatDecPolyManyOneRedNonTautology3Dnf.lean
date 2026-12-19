/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NonTautology3DnfDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Logics.Propositional.CNF.Semantics

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf

/-!
# SAT reduces to NON-TAUTOLOGY OF 3DNF

This module proves `satDec_polyManyOneRed_nonTautology3Dnf`.

The reduction goes through 3SAT. A list of disjuncts `E` is not a tautology exactly when some
assignment falsifies a literal of every disjunct, that is, when the complemented assignment
satisfies `E` read as a CNF formula. So a 3-CNF formula `φ` is sent to the same lists of literals:
every clause occurs twice, padded to three literals with copies of `u₀` and of `¬u₀`
respectively, followed by the clause `u₀ ∨ ¬u₀ ∨ ¬u₀`, which every assignment satisfies and which
keeps the expression nonempty. The number of variables is `2 ^ t`, where `t` is the number of
tokens of `φ`. A two-stack streaming emitter writes the encoded instance in linear time.

Source of the underlying NP-hardness result (only the reduction is proved here, not NP
membership):
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO8] NON-TAUTOLOGY, comment: remains
NP-complete for `E` in disjunctive normal form with three literals per disjunct;
S. A. Cook, "The complexity of theorem-proving procedures", Proceedings of the 3rd Annual ACM
Symposium on Theory of Computing (1971), 151-158, doi:10.1145/800157.805047.
-/

section Helpers

open MetaMathlibExt.BitstringEncoding Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Complexity.Karp
open MetaMathlibExt.ComplexityTheory Cslib.Complexity.SatVerifier

/-! ### The instance and its correctness -/

private def pad (b : Bool) (c : CNFClause) : CNFClause :=
  c ++ List.replicate (3 - c.length) (0, b)

private def extra : CNFClause := [(0, true), (0, false), (0, false)]

private def padded (φ : CNF) : CNF := φ.map (pad true) ++ φ.map (pad false) ++ [extra]

private theorem pad_sat (φ : CNF) (v : Nat → Bool) :
    CNF.Satisfies v (padded φ) ↔ φ.Satisfies v := by
  constructor
  · intro hs c hc
    have hm : pad (!(v 0)) c ∈ padded φ := by
      cases v 0
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc))
    obtain ⟨l, hl, he⟩ := hs _ hm
    rcases List.mem_append.mp hl with h | h
    · exact ⟨l, h, he⟩
    · obtain rfl := List.eq_of_mem_replicate h
      simp [CNFLiteral.Satisfies] at he
  · intro hs d hd
    rcases List.mem_append.mp hd with h | h
    · rcases List.mem_append.mp h with h | h <;> obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h <;>
        obtain ⟨l, hl, he⟩ := hs c hc <;> exact ⟨l, List.mem_append_left _ hl, he⟩
    · obtain rfl := List.mem_singleton.mp h
      cases h0 : v 0
      · exact ⟨(0, false), by simp [extra], by simp [CNFLiteral.Satisfies, h0]⟩
      · exact ⟨(0, true), by simp [extra], by simp [CNFLiteral.Satisfies, h0]⟩

private theorem feasible_iff (i : NonTautology3DnfInstance) :
    NonTautology3DnfFeasible i ↔ ∃ v : Nat → Bool, CNF.Satisfies v i.2 := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun x => !σ x, fun c hc => ?_⟩
    by_contra h
    apply hσ
    refine ⟨c, hc, fun l hl => ?_⟩
    have hne : ¬ ((!σ l.1) = l.2) := fun he => h ⟨l, hl, by simpa [CNFLiteral.Satisfies] using he⟩
    cases hs : σ l.1 <;> cases hb : l.2 <;> simp_all
  · rintro ⟨v, hv⟩
    refine ⟨fun x => !v x, ?_⟩
    rintro ⟨c, hc, hall⟩
    obtain ⟨l, hl, he⟩ := hv c hc
    have h1 : v l.1 = l.2 := by simpa [CNFLiteral.Satisfies] using he
    have h2 := hall l hl
    simp only at h2
    rw [h1] at h2
    cases hb : l.2 <;> simp_all

private def upper (φ : CNF) : Nat := 2 ^ (toks φ).length

private theorem lt_upper {x : Nat} {φ : CNF} (hx : x ∈ varsOf φ) : x < upper φ := by
  apply Nat.size_le.mp
  have h := Machine.varsOf_sum_le φ
  have hm : (Computability.encodeNat x).length + 1 ∈
      (varsOf φ).map (fun z => (Computability.encodeNat z).length + 1) := List.mem_map_of_mem hx
  have hh := List.le_sum_of_mem hm
  rw [BinaryNatEncoding.length_encodeNat] at hh
  omega

private def output (φ : CNF) : List Bool :=
  bitEncode ((upper φ, padded φ) : NonTautology3DnfInstance)

private def reduce (x : List Bool) : List Bool :=
  ((decodeCNF x).map output).getD []

private theorem output_correct (φ : CNF) :
    nonTautology3DnfDec (output φ) = true ↔ is3 φ = true ∧ CNFSat φ := by
  simp only [output, nonTautology3DnfDec, bitDecode_bitEncode, decide_eq_true_eq, feasible_iff]
  rw [cnfSat_iff_exists_satisfies]
  constructor
  · rintro ⟨hw, v, hv⟩
    refine ⟨List.all_eq_true.mpr (fun c hc => decide_eq_true ?_), v, (pad_sat φ v).mp hv⟩
    have hh := (hw.2 (pad true c)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc)))).1
    simp only [pad, List.length_append, List.length_replicate] at hh
    omega
  · rintro ⟨h3, v, hv⟩
    have hpad (b : Bool) (c : CNFClause) (hc : c ∈ φ) :
        (pad b c).length = 3 ∧ ∀ m ∈ pad b c, m.1 < upper φ := by
      have hc3 : c.length ≤ 3 := of_decide_eq_true (List.all_eq_true.mp h3 c hc)
      refine ⟨by simp [pad]; omega, ?_⟩
      intro m hm
      rcases List.mem_append.mp hm with h | h
      · exact lt_upper (mem_varsOf h hc)
      · obtain rfl := List.eq_of_mem_replicate h
        exact Nat.two_pow_pos _
    have hw : WellFormed (upper φ, padded φ) := by
      refine ⟨by simp [padded], ?_⟩
      intro d hd
      simp only [padded, List.mem_append, List.mem_map, List.mem_singleton] at hd
      rcases hd with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | rfl
      · exact hpad _ c hc
      · exact hpad _ c hc
      · refine ⟨rfl, ?_⟩
        intro m hm
        simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> exact Nat.two_pow_pos _
    exact ⟨hw, v, (pad_sat φ v).mpr hv⟩

private theorem reduce_correct (x : List Bool) : sat3Dec x = nonTautology3DnfDec (reduce x) := by
  apply Bool.eq_iff_iff.mpr
  cases hd : decodeCNF x with
  | none =>
    have hx (φ : CNF) : encodeCNF φ ≠ x := by
      rintro rfl
      simp at hd
    have hbad : nonTautology3DnfDec [] = false := rfl
    simp [sat3Dec, reduce, hd, hx, hbad]
  | some φ =>
    obtain rfl := (decodeCNF_eq_some_iff x φ).mp hd
    simp only [reduce, hd, Option.map_some, Option.getD_some, output_correct,
      sat3Dec, decide_eq_true_eq]
    constructor
    · rintro ⟨ψ, he, h⟩
      exact encodeCNF_injective he ▸ h
    · exact fun h => ⟨φ, rfl, h⟩

/-! ### The output as a token stream -/

private abbrev Word := List Bool

private def frameBits (w : Word) : Word := w.flatMap fun b => [true, b]

private theorem frame_append (u v : Word) :
    frameBits (u ++ v) = frameBits u ++ frameBits v := List.flatMap_append ..

private theorem delim_bits (w : Word) : delimit w = frameBits w ++ [false] :=
  Emit3.delimit_eq w

private abbrev twice (w : Word) := frameBits (frameBits w)
private abbrev thrice (w : Word) := frameBits (twice w)

private def litOutput (l : Nat × Bool) : Word := frameBits (delimit (bitEncode l))

private theorem lit_output (l : Nat × Bool) :
    litOutput l = thrice (Computability.encodeNat l.1) ++
      twice [false, l.2] ++ frameBits [false] := by
  change frameBits (delimit (delimit (Computability.encodeNat l.1) ++ [l.2])) = _
  simp only [delim_bits, thrice, twice, frame_append, List.append_assoc]
  rfl

private abbrev remCount (m : Nat) : Fin 4 := ⟨3 - m, by omega⟩

private def nextCount (q : Fin 4) : Sym → Fin 4
  | .lit _ => ⟨q.val - 1, by omega⟩
  | .cl => 3
  | _ => q

private def emitToken (b : Bool) (q : Fin 4) : Sym → Word
  | .bit a => thrice [a]
  | .lit p => twice [false, p] ++ frameBits [false]
  | .cl => (List.replicate q.val (0, b)).flatMap litOutput ++ [false]
  | _ => []

private def stream (b : Bool) (q : Fin 4) : List Sym → Word
  | [] => []
  | s :: ss => emitToken b q s ++ stream b (nextCount q s) ss

private theorem stream_bits (b : Bool) (q : Fin 4) (w : Word) (rest : List Sym) :
    stream b q (w.map Sym.bit ++ rest) = thrice w ++ stream b q rest := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : thrice (a :: w) = thrice [a] ++ thrice w := by
      change thrice ([a] ++ w) = _
      simp only [thrice, twice, frame_append]
    simp [h, stream, emitToken, nextCount, ih, List.append_assoc]

private theorem stream_clause_aux (b : Bool) (c : CNFClause) (r : List Sym) (m : Nat) :
    stream b (remCount m) (c.flatMap litToks ++ .cl :: r) =
      c.flatMap litOutput ++
      (List.replicate (3 - (m + c.length)) (0, b)).flatMap litOutput ++
      [false] ++ stream b 3 r := by
  induction c generalizing m with
  | nil => simp [stream, emitToken, nextCount, remCount]
  | cons l c ih =>
    have hq : nextCount (remCount m) (.lit l.2) = remCount (m + 1) := by
      apply Fin.ext
      simp only [nextCount]
      omega
    simp only [List.flatMap_cons, litToks, List.append_assoc, List.cons_append, List.nil_append,
      stream_bits, stream, emitToken, hq, ih, lit_output, List.length_cons]
    rw [show m + 1 + c.length = m + (c.length + 1) by omega]

private theorem encode_formula (φ : CNF) :
    bitEncode φ = φ.flatMap (fun c => c.flatMap litOutput ++ [false]) := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change delimit (bitEncode c) ++ bitEncode φ = _
    rw [ih, List.flatMap_cons]
    congr 1
    rw [delim_bits]
    congr 1
    induction c with
    | nil => rfl
    | cons l c ih =>
      change frameBits (delimit (bitEncode l) ++ bitEncode c) = _
      simp only [frame_append, List.flatMap_cons, litOutput] at *
      rw [ih]

private theorem stream_formula (φ : CNF) (b : Bool) :
    stream b 3 (toks φ) = bitEncode (φ.map (pad b)) := by
  rw [encode_formula]
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change stream b (remCount 0) (clauseToks c ++ toks φ) = _
    simp only [clauseToks, List.append_assoc, List.cons_append, List.nil_append,
      stream_clause_aux, Nat.zero_add, ih, List.map_cons, List.flatMap_cons, pad,
      List.flatMap_append]

private def tailBits : Word := bitEncode ([extra] : CNF)

private theorem output_stream (φ : CNF) :
    output φ = delimit (Computability.encodeNat (upper φ)) ++ stream true 3 (toks φ) ++
      stream false 3 (toks φ) ++ tailBits := by
  change delimit (Computability.encodeNat (upper φ)) ++ bitEncode (padded φ) = _
  rw [stream_formula, stream_formula, tailBits, encode_formula (padded φ), encode_formula,
    encode_formula, encode_formula]
  simp only [padded, List.flatMap_append, List.append_assoc]

private def maxEmit := Finset.univ.sup fun t : Bool × Fin 4 × Sym =>
  (emitToken t.1 t.2.1 t.2.2).length

private theorem stream_length (b : Bool) (q : Fin 4) (ss : List Sym) :
    (stream b q ss).length ≤ maxEmit * ss.length := by
  induction ss generalizing q with
  | nil => simp [stream]
  | cons s ss ih =>
    have h : (emitToken b q s).length ≤ maxEmit :=
      Finset.le_sup (f := fun t : Bool × Fin 4 × Sym => (emitToken t.1 t.2.1 t.2.2).length)
        (Finset.mem_univ (b, q, s))
    simpa [stream, Nat.mul_succ, Nat.add_comm] using Nat.add_le_add h (ih (nextCount q s))

/-! ### The emitter machine -/

open Turing Function MetaMathlibExt.TM2Program

private inductive K
  | input | forward | pos | neg | out | count
  deriving DecidableEq

private def stackList : List K := [.input, .forward, .pos, .neg, .out, .count]

private theorem mem_stacks (k : K) : k ∈ stackList := by cases k <;> decide

private instance stacksFinite : Fintype K := Fintype.ofList stackList mem_stacks

@[reducible] private def Γ : K → Type
  | .input | .forward => Sym
  | .pos | .neg | .out | .count => Bool

private instance stackFinite (k : K) : Fintype (Γ k) := by cases k <;> infer_instance

private inductive Lab
  | start | invert | scan (q : Fin 4) | neg | pos | header | done
  deriving DecidableEq, Fintype

private abbrev Stmt := TM2.Stmt Γ Lab Bool

private def symCases (k : K) (get : Γ k → Sym) (act : Sym → Stmt) (stop : Stmt) :
    List Sym → Stmt
  | [] => .load (fun _ => false) stop
  | s :: ss => .peek k (fun _ o => o.map get == some s) <| .branch id
      (.pop k (fun _ _ => false) (act s)) (symCases k get act stop ss)

private def syms : List Sym := [.bit false, .bit true, .lit false, .lit true, .cl,
  .val false, .val true, .dead]

private theorem all_syms (s : Sym) : s ∈ syms := by
  cases s <;> (try rename_i b; cases b) <;> decide

private theorem symCases_cons (k : K) (get : Γ k → Sym) (act : Sym → Stmt) (stop : Stmt)
    (ss : List Sym) (S : ∀ k, List (Γ k)) (a : Γ k) (r : List (Γ k)) (hs : S k = a :: r)
    (hm : get a ∈ ss) (v : Bool) :
    TM2.stepAux (symCases k get act stop ss) v S =
      TM2.stepAux (act (get a)) false (update S k r) := by
  induction ss generalizing v with
  | nil => simp at hm
  | cons s ss ih =>
    by_cases he : get a = s
    · simp [symCases, TM2.stepAux, hs, he]
    · simp [symCases, TM2.stepAux, hs, he, ih (by simpa [he] using hm)]

private theorem symCases_nil (k : K) (get : Γ k → Sym) (act : Sym → Stmt) (stop : Stmt)
    (ss : List Sym) (S : ∀ k, List (Γ k)) (hs : S k = []) (v : Bool) :
    TM2.stepAux (symCases k get act stop ss) v S = TM2.stepAux stop false S := by
  induction ss generalizing v <;> simp [symCases, TM2.stepAux, *]

private def transfer (k : K) (readBit : Γ k → Bool) (self : Lab) (stop : Stmt) : Stmt :=
  .peek k (fun _ o => o.isSome) <| .branch id
    (.pop k (fun _ o => (o.map readBit).getD false) <| .push .out id <|
      .load (fun _ => false) <| .goto (fun _ => self)) stop

private def prog : Lab → Stmt
  | .start => pushList .out tailBits.reverse <| .goto (fun _ => .invert)
  | .invert => symCases .input id (fun s =>
      .push .forward (fun _ => s) <| .push .count (fun _ => false) <|
      .goto (fun _ => .invert)) (.goto (fun _ => .scan 3)) syms
  | .scan q => symCases .forward id (fun s =>
      pushList .pos (emitToken true q s) <| pushList .neg (emitToken false q s) <|
        .goto (fun _ => .scan (nextCount q s))) (.goto (fun _ => .neg)) syms
  | .neg => transfer .neg id .neg (.goto (fun _ => .pos))
  | .pos => transfer .pos id .pos (pushList .out [false, true, true] (.goto (fun _ => .header)))
  | .header => .pop .count (fun _ o => o.isSome) <| .branch id
      (pushList .out [false, true] (.goto (fun _ => .header))) (.goto (fun _ => .done))
  | .done => .halt

private def st (t f : List Sym) (p g o h : Word) : ∀ k, List (Γ k)
  | .input => t
  | .forward => f
  | .pos => p
  | .neg => g
  | .out => o
  | .count => h

@[simp] private theorem update_input (t f : List Sym) (p g o h : Word) (new : List (Γ .input)) :
    update (st t f p g o h) K.input new = st new f p g o h := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_forward (t f : List Sym) (p g o h : Word)
    (new : List (Γ .forward)) :
    update (st t f p g o h) K.forward new = st t new p g o h := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_pos (t f : List Sym) (p g o h : Word) (new : List (Γ .pos)) :
    update (st t f p g o h) K.pos new = st t f new g o h := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_neg (t f : List Sym) (p g o h : Word) (new : List (Γ .neg)) :
    update (st t f p g o h) K.neg new = st t f p new o h := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_out (t f : List Sym) (p g o h : Word) (new : List (Γ .out)) :
    update (st t f p g o h) K.out new = st t f p g new h := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_count (t f : List Sym) (p g o h : Word) (new : List (Γ .count)) :
    update (st t f p g o h) K.count new = st t f p g o new := by
  funext k
  cases k <;> rfl

@[simp] private theorem st_input (t f : List Sym) (p g o h : Word) :
    st t f p g o h .input = t := rfl

@[simp] private theorem st_forward (t f : List Sym) (p g o h : Word) :
    st t f p g o h .forward = f := rfl

@[simp] private theorem st_pos (t f : List Sym) (p g o h : Word) :
    st t f p g o h .pos = p := rfl

@[simp] private theorem st_neg (t f : List Sym) (p g o h : Word) :
    st t f p g o h .neg = g := rfl

@[simp] private theorem st_out (t f : List Sym) (p g o h : Word) :
    st t f p g o h .out = o := rfl

@[simp] private theorem st_count (t f : List Sym) (p g o h : Word) :
    st t f p g o h .count = h := rfl

private theorem invert_run (t f : List Sym) (o h : Word) (v : Bool) :
    Run prog (t.length + 1) ⟨some .invert, v, st t f [] [] o h⟩
      ⟨some (.scan 3), false, st [] (t.reverse ++ f) [] [] o
        (List.replicate t.length false ++ h)⟩ := by
  induction t generalizing f h v with
  | nil =>
    apply Run.single
    rw [prog, symCases_nil _ _ _ _ _ _ rfl]
    simp [TM2.stepAux]
  | cons s t ih =>
    have r : Run prog 1 ⟨some .invert, v, st (s :: t) f [] [] o h⟩
        ⟨some .invert, false, st t (s :: f) [] [] o (false :: h)⟩ := by
      apply Run.single
      rw [prog, symCases_cons .input id _ _ syms _ s t rfl (all_syms s)]
      simp [TM2.stepAux]
    simpa [List.replicate_succ', List.append_assoc, Nat.add_comm] using
      r.trans (ih (s :: f) (false :: h) false)

private theorem scan_run (f : List Sym) (q : Fin 4) (p g o h : Word) (v : Bool) :
    Run prog (f.length + 1) ⟨some (.scan q), v, st [] f p g o h⟩
      ⟨some .neg, false, st [] [] ((stream true q f).reverse ++ p)
        ((stream false q f).reverse ++ g) o h⟩ := by
  induction f generalizing q p g v with
  | nil =>
    apply Run.single
    rw [prog, symCases_nil _ _ _ _ _ _ rfl]
    simp [TM2.stepAux, stream]
  | cons s f ih =>
    have r : Run prog 1 ⟨some (.scan q), v, st [] (s :: f) p g o h⟩
        ⟨some (.scan (nextCount q s)), false, st [] f ((emitToken true q s).reverse ++ p)
          ((emitToken false q s).reverse ++ g) o h⟩ := by
      apply Run.single
      rw [prog, symCases_cons .forward id _ _ syms _ s f rfl (all_syms s)]
      simp [TM2.stepAux, stepAux_pushList]
    simpa [stream, List.append_assoc, Nat.add_comm] using r.trans (ih _ _ _ false)

private theorem neg_run (p g o h : Word) (v : Bool) :
    Run prog (g.length + 1) ⟨some .neg, v, st [] [] p g o h⟩
      ⟨some .pos, false, st [] [] p [] (g.reverse ++ o) h⟩ := by
  induction g generalizing o v with
  | nil => exact Run.single (by simp [prog, transfer, TM2.stepAux])
  | cons b g ih =>
    have r : Run prog 1 ⟨some .neg, v, st [] [] p (b :: g) o h⟩
        ⟨some .neg, false, st [] [] p g (b :: o) h⟩ :=
      Run.single (by simp [prog, transfer, TM2.stepAux])
    simpa [List.append_assoc, Nat.add_comm] using r.trans (ih (b :: o) false)

private theorem pos_run (p o h : Word) (v : Bool) :
    Run prog (p.length + 1) ⟨some .pos, v, st [] [] p [] o h⟩
      ⟨some .header, false, st [] [] [] [] ([true, true, false] ++ p.reverse ++ o) h⟩ := by
  induction p generalizing o v with
  | nil => exact Run.single (by simp [prog, transfer, stepAux_pushList, TM2.stepAux])
  | cons b p ih =>
    have r : Run prog 1 ⟨some .pos, v, st [] [] (b :: p) [] o h⟩
        ⟨some .pos, false, st [] [] p [] (b :: o) h⟩ :=
      Run.single (by simp [prog, transfer, TM2.stepAux])
    simpa [List.append_assoc, Nat.add_comm] using r.trans (ih (b :: o) false)

private theorem header_run (n : Nat) (o : Word) (v : Bool) :
    Run prog (n + 1) ⟨some .header, v, st [] [] [] [] o (List.replicate n false)⟩
      ⟨some .done, false, st [] [] [] [] (frameBits (List.replicate n false) ++ o) []⟩ := by
  induction n generalizing o v with
  | zero => exact Run.single (by simp [prog, TM2.stepAux, frameBits])
  | succ n ih =>
    have r : Run prog 1
        ⟨some .header, v, st [] [] [] [] o (List.replicate (n + 1) false)⟩
        ⟨some .header, true, st [] [] [] [] (true :: false :: o) (List.replicate n false)⟩ :=
      Run.single (by simp [prog, TM2.stepAux, List.replicate_succ, stepAux_pushList])
    simpa [List.replicate_succ', frame_append, frameBits, List.append_assoc, Nat.add_comm] using
      r.trans (ih (true :: false :: o) true)

private def budget (n : Nat) := (2 * maxEmit + 3) * n + 6

private theorem emitter_run (φ : CNF) (v : Bool) (S : ∀ k, List (Γ k))
    (ht : S .input = (toks φ).reverse) (ho : S .out = [])
    (hempty : ∀ k, k ≠ .input → k ≠ .out → S k = []) :
    ∃ u S', RunLe prog (budget (toks φ).length) ⟨some .start, v, S⟩
      ⟨some .done, u, S'⟩ ∧ S' .out = output φ := by
  let ts := toks φ
  let n := ts.length
  let zeros := List.replicate n false
  let p := stream true 3 ts
  let g := stream false 3 ts
  have hS : S = st ts.reverse [] [] [] [] [] := by
    funext k
    cases k <;> first | exact ht | exact ho | apply hempty <;> decide
  have r₀ : Run prog 1 ⟨some .start, v, S⟩
      ⟨some .invert, v, st ts.reverse [] [] [] tailBits []⟩ :=
    Run.single (by rw [hS]; simp [prog, TM2.stepAux, stepAux_pushList])
  have r₁ : Run prog (n + 1) ⟨some .invert, v, st ts.reverse [] [] [] tailBits []⟩
      ⟨some (.scan 3), false, st [] ts [] [] tailBits zeros⟩ := by
    simpa [zeros, n] using invert_run ts.reverse [] tailBits [] v
  have r₂ : Run prog (n + 1) ⟨some (.scan 3), false,
      st [] ts [] [] tailBits zeros⟩ ⟨some .neg, false,
      st [] [] p.reverse g.reverse tailBits zeros⟩ := by
    simpa [p, g] using scan_run ts 3 [] [] tailBits zeros false
  have r₃ := neg_run p.reverse g.reverse tailBits zeros false
  have r₄ := pos_run p.reverse (g ++ tailBits) zeros false
  simp only [List.reverse_reverse, List.length_reverse] at r₃ r₄
  have r₅ := header_run n ([true, true, false] ++ p ++ (g ++ tailBits)) false
  refine ⟨_, _, ((r₀.trans r₁).trans r₂ |>.trans r₃ |>.trans r₄ |>.trans r₅).le ?_, ?_⟩
  · have hp := stream_length true 3 ts
    have hg := stream_length false 3 ts
    change (stream true 3 ts).length ≤ maxEmit * n at hp
    change (stream false 3 ts).length ≤ maxEmit * n at hg
    change 1 + (n + 1) + (n + 1) + (g.length + 1) + (p.length + 1) + (n + 1) ≤ budget n
    simp only [budget, Nat.add_mul, Nat.mul_assoc, p, g]
    omega
  · rw [output_stream, upper, Emit3.encodeNat_two_pow, delim_bits, frame_append]
    simp [n, ts, p, g, List.append_assoc, frameBits]

private abbrev emitter : Emitter where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  start := .start
  done := .done
  start_ne_done := by decide
  prog_done := rfl
  cT := .input
  cO := .out
  cT_ne_cO := by decide
  iT := Equiv.refl _
  eO := Equiv.refl _
  g := output
  noOut := []
  B := budget
  B_mono _ _ h := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
  run φ v S ht ho hempty := by
    obtain ⟨v', S', hr, he⟩ := emitter_run φ v S (by simpa using ht) ho hempty
    exact ⟨v', S', hr, by simpa using he⟩

private theorem reduction_poly : IsPolyTime reduce := by
  have hp := TokThen.isPolyTime_out emitter stackList (by decide) mem_stacks
    (Polynomial.C (2 * maxEmit + 5) * Polynomial.X + Polynomial.C 9)
    (by
      intro n
      change 2 * n + 3 + budget n ≤ _
      simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Nat.add_mul]
      omega)
  have he : TokThen.out emitter = reduce := by
    funext x
    cases hd : decodeCNF x <;> simp [TokThen.out, reduce, hd]
  exact he ▸ hp

private theorem sat3_red : Cslib.Complexity.PolyManyOneRed sat3Dec nonTautology3DnfDec :=
  ⟨reduce, reduction_poly, reduce_correct⟩

end Helpers

/-- **SAT reduces to NON-TAUTOLOGY OF 3DNF.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [LO8], comment; Cook (1971). -/
public theorem satDec_polyManyOneRed_nonTautology3Dnf :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nonTautology3DnfDec
    := Cslib.Complexity.Karp.satDec_polyManyOneRed_sat3Dec.trans sat3_red

end MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf
