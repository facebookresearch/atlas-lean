/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Immerman.Counting
public import CSLibExt.Computability.Complexity.RegProgNL.Oracle

/-!
# Measuring the input of a log-space register program

A register program with the oracles of `Cslib.Complexity.RegProgNL.NLOracle` (guessing a bit and
reading the input symbol at a binary address) that, started with all registers empty, computes from
the input length $n$: the radius $S = C \cdot \mathrm{size}(n) + C$ in a ruler of length $2S + 1$,
the numeral of $n + 1$ of width $\mathrm{size}(n) + 1$, and a width $r(2S + 1)$ in unary, where
$\mathrm{size}(n)$ (`Nat.size n`) is the number of binary digits of $n$. It finds $\mathrm{size}(n)$
by reading the positions $2^j$, and $n + 1$ by reading the positions $1, 2, \dots$ until the first
blank. -/

@[expose] public section

namespace Cslib.Complexity.Immerman

open Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE Cslib.Complexity.RegProgNL

/-- **Client registers of the instantiation.** `ru` (the ruler) and `nr` (the numeral of $n + 1$)
keep their values; `adr`, `ra`, `rq`, `vf` serve the input reads and tests; `st`, `tA`, `tB`,
`tC`, `out`, `d1`, `d2` are scratch registers of the configuration routines; the others are
temporaries of the setup. -/
inductive InstReg where
  | ru | nr
  | adr | ra | rq | vf
  | st | tA | tB | tC | out | d1 | d2
  | pP | pq | pU | pS | pT | pc | po | py
  deriving DecidableEq

/-- **The radius.** `radius C n = C * Nat.size n + C`. -/
def radius (C n : ℕ) : ℕ := C * Nat.size n + C

/-- **The client registers after setup.** `ru` holds the ruler of radius `radius C n`
($S$ false bits, a true bit, $S$ false bits), `nr` holds `bin (Nat.size n + 1) (n + 1)`, and
every other client register is empty. -/
def sctx (C n : ℕ) : InstReg → List Bool
  | .ru => List.replicate (radius C n) false ++ true :: List.replicate (radius C n) false
  | .nr => bin (Nat.size n + 1) (n + 1)
  | _ => []

/-! ### Addresses, sizes and presence -/

-- **The address of a power of two.** The register `false^m ++ [true]` addresses $2^m$.
private theorem addrVal_pow : ∀ m : ℕ, addrVal (List.replicate m false ++ [true]) = 2 ^ m
  | 0 => by simp [addrVal]
  | m + 1 => by
    rw [List.replicate_succ, List.cons_append, addrVal, addrVal_pow m, pow_succ]
    simp only [Bool.toNat_false]
    omega

-- **Small numerals are addresses.** If $v < 2^w$, then `bin w v` addresses $v$.
private theorem addrVal_binLt {w v : ℕ} (h : v < 2 ^ w) : addrVal (bin w v) = v := by
  rw [addrVal_bin, Nat.mod_eq_of_lt h]

-- **The numeral zero.** `bin w 0 = false^w`.
private theorem binZero : ∀ w : ℕ, bin w 0 = List.replicate w false
  | 0 => rfl
  | w + 1 => by simp [bitsOfNat, binZero w, List.replicate_succ]

-- **The numeral one.** `bin (w + 1) 1 = true :: false^w`.
private theorem bin_one (w : ℕ) : bin (w + 1) 1 = true :: List.replicate w false := by
  simp [bitsOfNat, binZero]

-- **Powers of two below a number.** $2^j \le m$ exactly when $j < \mathrm{size}(m)$.
private theorem two_pow_le_iff (j m : ℕ) : 2 ^ j ≤ m ↔ j < Nat.size m := by
  constructor
  · intro h
    by_contra hc
    exact absurd h (Nat.not_le.2 (Nat.size_le.1 (Nat.not_lt.1 hc)))
  · intro h
    by_contra hc
    exact absurd (Nat.size_le.2 (Nat.not_le.1 hc)) (Nat.not_le.2 h)

-- **A position holds a symbol exactly when it is one of the input positions.**
private theorem isSome_inputAt {x : List Bool} {p : ℕ} (hp : 1 ≤ p) :
    (inputTapeAt x p).isSome = decide (p ≤ x.length) := by
  have hp0 : ¬ p = 0 := by omega
  have hin : inputTapeAt x p = x[p - 1]? := by simp [inputTapeAt, hp0]
  rcases Nat.lt_or_ge (p - 1) x.length with h | h
  · rw [hin, List.getElem?_eq_getElem h]
    simp only [Option.isSome_some]
    exact (decide_eq_true (by omega)).symm
  · rw [hin, List.getElem?_eq_none h]
    simp only [Option.isSome_none]
    exact (decide_eq_false (by omega)).symm

-- **The presence bit of a read answer sits on top.**
private theorem head_symBits (o : Option Bool) : (symBits o).head? = some o.isSome := by
  cases o <;> rfl

-- **Popping the presence bit of a read answer leaves the value bit.**
private theorem tail_symBits (o : Option Bool) : (symBits o).tail = [o.getD false] := by
  cases o <;> rfl

-- **A read answer has two bits.**
private theorem length_symBits (o : Option Bool) : (symBits o).length = 2 := by
  cases o <;> rfl

/-! ### States of the setup -/

-- **A state of the setup.** The registers the setup ever fills, every other register empty.
private def setSt (w ruv nrv pPv pqv pUv pSv pTv pov : List Bool) : Regs (CountReg ⊕ InstReg)
  | .inl .W => w
  | .inr .ru => ruv
  | .inr .nr => nrv
  | .inr .pP => pPv
  | .inr .pq => pqv
  | .inr .pU => pUv
  | .inr .pS => pSv
  | .inr .pT => pTv
  | .inr .po => pov
  | _ => []

-- **State of the size probe.** After $j$ iterations `pP` addresses $2^j$, `pU` holds $j$ true
-- bits and `pq` holds the answer of the read at the position $2^j$.
private def probeSt (x : List Bool) (j : ℕ) : Regs (CountReg ⊕ InstReg) :=
  setSt [] [] [] (List.replicate j false ++ [true]) (symBits (inputTapeAt x (2 ^ j)))
    (List.replicate j true) [] [] []

-- **State of the counting loop.** The counter `nr` holds the numeral of $m$, `pq` the answer of
-- the read at the position $m$, `po` the numeral of one and `pU` the digits of the size.
private def countSt (x : List Bool) (m : ℕ) : Regs (CountReg ⊕ InstReg) :=
  setSt [] [] (bin (Nat.size x.length + 1) m) [] (symBits (inputTapeAt x m))
    (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)

-- Closes an equation between states of the setup.
local macro "stx" : tactic =>
  `(tactic| (funext q; rcases q with q | q <;> (try cases q) <;>
    simp [setSt, probeSt, countSt, Function.update_apply]))

private theorem setSt_W (w a b c d e f g h v : List Bool) :
    update (setSt w a b c d e f g h) (.inl .W) v = setSt v a b c d e f g h := by stx

private theorem setSt_pS (w a b c d e f g h v : List Bool) :
    update (setSt w a b c d e f g h) (.inr .pS) v = setSt w a b c d e v g h := by stx

private theorem setSt_pT (w a b c d e f g h v : List Bool) :
    update (setSt w a b c d e f g h) (.inr .pT) v = setSt w a b c d e f v h := by stx

private theorem setSt_po (w a b c d e f g h v : List Bool) :
    update (setSt w a b c d e f g h) (.inr .po) v = setSt w a b c d e f g v := by stx

private theorem setSt_ru (w a b c d e f g h v : List Bool) :
    update (setSt w a b c d e f g h) (.inr .ru) v = setSt w v b c d e f g h := by stx

private theorem setSt_nr (w a b c d e f g h v : List Bool) :
    update (setSt w a b c d e f g h) (.inr .nr) v = setSt w a v c d e f g h := by stx

private theorem setSt_pP (w a b c d e f g h v : List Bool) :
    update (setSt w a b c d e f g h) (.inr .pP) v = setSt w a b v d e f g h := by stx

private theorem setSt_pq (w a b c d e f g h v : List Bool) :
    update (setSt w a b c d e f g h) (.inr .pq) v = setSt w a b c v e f g h := by stx

private theorem setSt_pU (w a b c d e f g h v : List Bool) :
    update (setSt w a b c d e f g h) (.inr .pU) v = setSt w a b c d v f g h := by stx

-- **Bounded setup states.** A setup state is bounded as soon as its nine registers are.
private theorem bd_setSt {L : ℕ} {w a b c d e f g h : List Bool} (hw : w.length ≤ L)
    (ha : a.length ≤ L) (hb : b.length ≤ L) (hc : c.length ≤ L) (hd : d.length ≤ L)
    (he : e.length ≤ L) (hf : f.length ≤ L) (hg : g.length ≤ L) (hh : h.length ≤ L) :
    Bd L (setSt w a b c d e f g h) := by
  intro q
  rcases q with q | q <;> cases q <;> simp only [setSt] <;>
    first | assumption | simp

-- **Fitting setup states.** A state bounded by $L$ fits a bound $B$ with room for the depth.
private theorem fits_of_bd {B L n : ℕ} {s : Regs (CountReg ⊕ InstReg)} (hs : Bd L s)
    (hBL : L + 100 ≤ B)
    (hn : n ≤ B) : Fits B n s := ⟨hn, fun q => le_trans (hs q) (by omega)⟩

/-! ### The routine -/

variable {P : Type}

/-- **Body of the size probe.** Drops the last answer, doubles the probed address, records one
digit and reads the new address. -/
def probeBody : Cmd (CountReg ⊕ InstReg) NLOracle P :=
  .pop (.inr .pq) ;; .pop (.inr .pq) ;; .push (.inr .pP) false ;; .push (.inr .pU) true ;;
    .call .read (.inr .pP) (.inr .pq)

/-- **The size probe.** Reads the positions $1, 2, 4, \dots$ and leaves in `pU` one true bit for
each position $2^j \le |x|$, that is `Nat.size |x|` bits. -/
def probeC : Cmd (CountReg ⊕ InstReg) NLOracle P :=
  .push (.inr .pP) true ;; .call .read (.inr .pP) (.inr .pq) ;;
    .whl (.inr .pq) false true probeBody ;; .pop (.inr .pq) ;; .pop (.inr .pq) ;;
    clr (.inr .pP)

/-- **Body of the counting loop.** Drops the last answer, increments the counter and reads the
position it addresses. -/
def countBody : Cmd (CountReg ⊕ InstReg) NLOracle P :=
  .pop (.inr .pq) ;; .pop (.inr .pq) ;;
    addB (.inr .nr) (.inr .po) (.inl .t1) (.inl .y) (.inl .t2) ;;
    .call .read (.inr .nr) (.inr .pq)

/-- **The counting routine.** From `pU` holding `Nat.size |x|` true bits it leaves in `nr` the
numeral of $|x| + 1$ of width `Nat.size |x| + 1`. -/
def countC : Cmd (CountReg ⊕ InstReg) NLOracle P :=
  fill false (.inr .pU) (.inr .nr) (.inl .y) ;; .push (.inr .nr) true ;;
    cp (.inr .nr) (.inr .po) (.inl .y) ;; .call .read (.inr .nr) (.inr .pq) ;;
    .whl (.inr .pq) false true countBody ;; .pop (.inr .pq) ;; .pop (.inr .pq) ;;
    clr (.inr .po)

/-- **The shaping routine.** Turns the `Nat.size |x|` true bits of `pU` into the ruler of radius
$S$ in `ru` and the width $r(2S + 1)$ in unary in `W`, emptying its temporaries. -/
def shapeC (C r : ℕ) : Cmd (CountReg ⊕ InstReg) NLOracle P :=
  hornerC (.inr .pU) (.inr .pS) (.inl .y) (.inl .t1) [C] ;;
    hornerC (.inr .pU) (.inr .pS) (.inl .y) (.inl .t1) [C] ;; clr (.inr .pU) ;;
    fill false (.inr .pS) (.inr .ru) (.inl .y) ;; .push (.inr .ru) true ;;
    fill false (.inr .pS) (.inr .ru) (.inl .y) ;;
    fill true (.inr .pS) (.inr .pT) (.inl .y) ;; fill true (.inr .pS) (.inr .pT) (.inl .y) ;;
    .push (.inr .pT) true ;; clr (.inr .pS) ;;
    hornerC (.inr .pT) (.inl .W) (.inl .y) (.inl .t1) [r] ;;
    hornerC (.inr .pT) (.inl .W) (.inl .y) (.inl .t1) [0] ;; clr (.inr .pT)

/-- **The setup routine.** Probes the input length, counts the input positions and shapes the
ruler and the width. -/
def setupC {P : Type} (C r : ℕ) : Cmd
    (CountReg ⊕ InstReg) NLOracle P := probeC ;; countC ;; shapeC C r

/-! ### The oracles the setup calls -/

-- **The oracles of the setup.** It calls `read` and never `guess`.
private def setupF : NLOracle → Bool
  | .read => true
  | .guess => false

-- **The read oracle answers functionally.**
private theorem funct_read (x : List Bool) : ∀ j, setupF j = true →
    ∀ w o o', nlRet x j w o → nlRet x j w o' → o = o'
  | .read, _, _, _, _, h1, h2 => by
    simp only [nlRet] at h1 h2
    rw [h1, h2]
  | .guess, h, _, _, _, _, _ => by simp [setupF] at h

-- **`pushN` calls nothing.**
private theorem det_pushN {R J Q : Type} (F : J → Bool) (a : R) :
    ∀ c : ℕ, oraclesOnly F (pushN a c : Cmd R J Q) = true
  | 0 => rfl
  | c + 1 => by simp [pushN, oraclesOnly, det_pushN F a c]

-- **`mulU` calls nothing.**
private theorem det_mulU {R J Q : Type} (F : J → Bool) (b acc y z : R) :
    oraclesOnly F (mulU b acc y z : Cmd R J Q) = true := rfl

-- **`fill` calls nothing.**
private theorem det_fill {R J Q : Type} (F : J → Bool) (b : Bool) (wid z y : R) :
    oraclesOnly F (fill b wid z y : Cmd R J Q) = true := rfl

-- **`clr` calls nothing.**
private theorem det_clr {R J Q : Type} (F : J → Bool) (a : R) :
    oraclesOnly F (clr a : Cmd R J Q) = true := rfl

-- **`hornerC` calls nothing.**
private theorem det_hornerC {R J Q : Type} (F : J → Bool) (nn acc y z : R) :
    ∀ cs : List ℕ, oraclesOnly F (hornerC nn acc y z cs : Cmd R J Q) = true
  | [] => rfl
  | c :: cs => by
    simp [hornerC, oraclesOnly, det_mulU, det_pushN, det_hornerC F nn acc y z cs]

-- **The setup calls only `read`.**
private theorem det_setupC (C r : ℕ) :
    oraclesOnly setupF (setupC C r : Cmd (CountReg ⊕ InstReg) NLOracle P) = true := by
  have h1 : oraclesOnly setupF (probeC : Cmd (CountReg ⊕ InstReg) NLOracle P) = true := rfl
  have h2 : oraclesOnly setupF (countC : Cmd (CountReg ⊕ InstReg) NLOracle P) = true := rfl
  have h3 : oraclesOnly setupF (shapeC C r : Cmd (CountReg ⊕ InstReg) NLOracle P) = true := by
    simp [shapeC, oraclesOnly, det_hornerC, det_fill, det_clr]
  simp [setupC, oraclesOnly, h1, h2, h3]

variable {body : P → Cmd (CountReg ⊕ InstReg) NLOracle P} {B L : ℕ}

-- **Reading a position.** A read pushes the code of the symbol at the address in the register.
private theorem exec_read {n : ℕ} {x : List Bool} {s : Regs (CountReg ⊕ InstReg)}
    {i o : CountReg ⊕ InstReg}
    (hfit : Fits B n (update s o (symBits (inputTapeAt x (addrVal (s i))) ++ s o))) :
    Exec body (nlRet x) B n (.call .read i o) s
      (update s o (symBits (inputTapeAt x (addrVal (s i))) ++ s o)) :=
  exec_read_iff.2 ⟨rfl, hfit⟩

/-! ### The size probe -/

private theorem bd_probeSt {x : List Bool} {j : ℕ} (hj : j + 2 ≤ L) : Bd L (probeSt x j) :=
  bd_setSt (by simp) (by simp) (by simp) (by simp; omega) (by simp [length_symBits]; omega)
    (by simp; omega) (by simp) (by simp) (by simp)

-- **One iteration of the size probe.**
private theorem exec_probeBody {n j : ℕ} {x : List Bool} (hBL : L + 100 ≤ B) (hn : n + 20 ≤ B)
    (hj : j + 3 ≤ L) :
    Exec body (nlRet x) B n (probeBody) (probeSt x j) (probeSt x (j + 1)) := by
  have hb0 : Bd L (probeSt x j) := bd_probeSt (by omega)
  have hb1 : Bd L (setSt [] [] [] (List.replicate j false ++ [true])
      [(inputTapeAt x (2 ^ j)).getD false] (List.replicate j true) [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp) (by simp) (by simp)
  have hb2 : Bd L (setSt [] [] [] (List.replicate j false ++ [true]) []
      (List.replicate j true) [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp) (by simp; omega) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp)
  have hb3 : Bd L (setSt [] [] [] (List.replicate (j + 1) false ++ [true]) []
      (List.replicate j true) [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp) (by simp; omega) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp)
  have hb4 : Bd L (setSt [] [] [] (List.replicate (j + 1) false ++ [true]) []
      (List.replicate (j + 1) true) [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp) (by simp; omega) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp)
  have e1 : Exec body (nlRet x) B (n + 1) (.pop (.inr .pq)) (probeSt x j)
      (setSt [] [] [] (List.replicate j false ++ [true]) [(inputTapeAt x (2 ^ j)).getD false]
        (List.replicate j true) [] [] []) :=
    (exec_pop (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (s := probeSt x j)
      (.inr .pq) (by omega) (hb0.mono (show L ≤ B by omega))).cast (by
      simp only [probeSt, setSt, tail_symBits]
      stx)
  have e2 : Exec body (nlRet x) B (n + 1) (.pop (.inr .pq))
      (setSt [] [] [] (List.replicate j false ++ [true]) [(inputTapeAt x (2 ^ j)).getD false]
        (List.replicate j true) [] [] [])
      (setSt [] [] [] (List.replicate j false ++ [true]) [] (List.replicate j true) [] [] []) :=
    (exec_pop (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pq) (by omega)
      (hb1.mono (show L ≤ B by omega))).cast (by simp only [setSt]; stx)
  have e3 : Exec body (nlRet x) B (n + 1) (.push (.inr .pP) false)
      (setSt [] [] [] (List.replicate j false ++ [true]) [] (List.replicate j true) [] [] [])
      (setSt [] [] [] (List.replicate (j + 1) false ++ [true]) []
        (List.replicate j true) [] [] []) :=
    (exec_push (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pP) false
      (by omega) (Bd.update (hb2.mono (show L ≤ B by omega)) _
        (by simp [setSt]; omega))).cast (by
      simp only [setSt, List.replicate_succ, List.cons_append]
      stx)
  have e4 : Exec body (nlRet x) B (n + 1) (.push (.inr .pU) true)
      (setSt [] [] [] (List.replicate (j + 1) false ++ [true]) []
        (List.replicate j true) [] [] [])
      (setSt [] [] [] (List.replicate (j + 1) false ++ [true]) []
        (List.replicate (j + 1) true) [] [] []) :=
    (exec_push (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pU) true
      (by omega) (Bd.update (hb3.mono (show L ≤ B by omega)) _
        (by simp [setSt]; omega))).cast (by
      simp only [setSt, List.replicate_succ]
      stx)
  have e5 : Exec body (nlRet x) B n (.call .read (.inr .pP) (.inr .pq))
      (setSt [] [] [] (List.replicate (j + 1) false ++ [true]) []
        (List.replicate (j + 1) true) [] [] [])
      (probeSt x (j + 1)) :=
    (exec_read (body := body) (B := B) (n := n) (x := x)
      (s := setSt [] [] [] (List.replicate (j + 1) false ++ [true]) []
        (List.replicate (j + 1) true) [] [] [])
      (i := .inr .pP) (o := .inr .pq)
      (fits_of_bd (L := L) (Bd.update hb4 (.inr .pq) (by
        simp only [setSt, List.append_nil, addrVal_pow, length_symBits]
        omega)) hBL (by omega))).cast (by
      simp only [setSt, List.append_nil, addrVal_pow, probeSt]
      stx)
  exact .seq e1 (.seq e2 (.seq e3 (.seq e4 e5)))

-- **The loop of the size probe.** From the state of iteration $j$ it ends in the state of
-- iteration `Nat.size |x|`.
private theorem exec_probeLoop {n : ℕ} {x : List Bool} (hL : Nat.size x.length + 3 ≤ L)
    (hBL : L + 100 ≤ B) (hn : n + 30 ≤ B) :
    ∀ d j : ℕ, j + d = Nat.size x.length →
      Exec body (nlRet x) B n (.whl (.inr .pq) false true probeBody)
        (probeSt x j) (probeSt x (Nat.size x.length)) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    obtain rfl : j = Nat.size x.length := by omega
    have hgt : ¬ (2 ^ Nat.size x.length ≤ x.length) :=
      Nat.not_le.2 (Nat.size_le.1 (le_refl _))
    refine Exec.whlF ?_ (fits_of_bd (bd_probeSt (L := L) (x := x) (j := Nat.size x.length)
      (by omega)) hBL (by omega))
    simp only [probeSt, setSt, head_symBits, loopOn, pick,
      isSome_inputAt (Nat.one_le_two_pow)]
    simp [hgt]
  | succ d ih =>
    intro j hj
    have hjk : j < Nat.size x.length := by omega
    have hle : 2 ^ j ≤ x.length := (two_pow_le_iff j x.length).2 hjk
    refine Exec.whlT ?_ (exec_probeBody (L := L) (n := n + 1) (j := j) (x := x) hBL
      (by omega) (by omega)) (ih (j + 1) (by omega))
    simp only [probeSt, setSt, head_symBits, loopOn, pick,
      isSome_inputAt (Nat.one_le_two_pow)]
    simp [hle]

-- **The size probe.** From the empty state it leaves `Nat.size |x|` true bits in `pU`.
private theorem exec_probeC {n : ℕ} {x : List Bool} (hL : Nat.size x.length + 3 ≤ L)
    (hBL : L + 100 ≤ B) (hn : n + 40 ≤ B) :
    Exec body (nlRet x) B n (probeC)
      (setSt [] [] [] [] [] [] [] [] [])
      (setSt [] [] [] [] [] (List.replicate (Nat.size x.length) true) [] [] []) := by
  have ha1 : addrVal [true] = 1 := by simp [addrVal]
  have hp0 : (2 : ℕ) ^ 0 = 1 := pow_zero 2
  have hb0 : Bd L (setSt ([] : List Bool) [] [] [] [] [] [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)
  have hb1 : Bd L (setSt ([] : List Bool) [] [] [true] [] [] [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp) (by simp; omega) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  have hb2 : Bd L (probeSt x (Nat.size x.length)) := bd_probeSt (by omega)
  have hb3 : Bd L (setSt ([] : List Bool) [] []
      (List.replicate (Nat.size x.length) false ++ [true])
      [(inputTapeAt x (2 ^ Nat.size x.length)).getD false]
      (List.replicate (Nat.size x.length) true) [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp) (by simp) (by simp)
  have hb4 : Bd L (setSt ([] : List Bool) [] []
      (List.replicate (Nat.size x.length) false ++ [true]) []
      (List.replicate (Nat.size x.length) true) [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp) (by simp; omega) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp)
  have e1 : Exec body (nlRet x) B (n + 1) (.push (.inr .pP) true)
      (setSt [] [] [] [] [] [] [] [] []) (setSt [] [] [] [true] [] [] [] [] []) :=
    (exec_push (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pP) true
      (by omega) (Bd.update (hb0.mono (show L ≤ B by omega)) _
        (by simp [setSt]; omega))).cast (by
      simp only [setSt]
      stx)
  have e2 : Exec body (nlRet x) B (n + 1) (.call .read (.inr .pP) (.inr .pq))
      (setSt [] [] [] [true] [] [] [] [] []) (probeSt x 0) :=
    (exec_read (body := body) (B := B) (n := n + 1) (x := x)
      (s := setSt [] [] [] [true] [] [] [] [] []) (i := .inr .pP) (o := .inr .pq)
      (fits_of_bd (L := L) (Bd.update hb1 (.inr .pq) (by
        simp only [setSt, List.append_nil, ha1, length_symBits]
        omega)) hBL (by omega))).cast (by
      simp only [setSt, List.append_nil, ha1, probeSt, hp0, List.replicate_zero,
        List.nil_append]
      stx)
  have e3 := exec_probeLoop (body := body) (B := B) (L := L) (n := n + 1) (x := x) hL hBL
    (by omega) (Nat.size x.length) 0 (by omega)
  have e4 : Exec body (nlRet x) B (n + 1) (.pop (.inr .pq)) (probeSt x (Nat.size x.length))
      (setSt [] [] [] (List.replicate (Nat.size x.length) false ++ [true])
        [(inputTapeAt x (2 ^ Nat.size x.length)).getD false]
        (List.replicate (Nat.size x.length) true) [] [] []) :=
    (exec_pop (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pq) (by omega)
      (hb2.mono (show L ≤ B by omega))).cast (by
      simp only [probeSt, setSt, tail_symBits]
      stx)
  have e5 : Exec body (nlRet x) B (n + 1) (.pop (.inr .pq))
      (setSt [] [] [] (List.replicate (Nat.size x.length) false ++ [true])
        [(inputTapeAt x (2 ^ Nat.size x.length)).getD false]
        (List.replicate (Nat.size x.length) true) [] [] [])
      (setSt [] [] [] (List.replicate (Nat.size x.length) false ++ [true]) []
        (List.replicate (Nat.size x.length) true) [] [] []) :=
    (exec_pop (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pq) (by omega)
      (hb3.mono (show L ≤ B by omega))).cast (by simp only [setSt]; stx)
  have e6 : Exec body (nlRet x) B n (clr (.inr .pP))
      (setSt [] [] [] (List.replicate (Nat.size x.length) false ++ [true]) []
        (List.replicate (Nat.size x.length) true) [] [] [])
      (setSt [] [] [] [] [] (List.replicate (Nat.size x.length) true) [] [] []) :=
    (exec_clr (body := body) (Ret := nlRet x) (B := B) (n := n) (.inr .pP) (by omega)
      (hb4.mono (show L ≤ B by omega))).cast (by stx)
  exact .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 e6))))

/-! ### Counting the input positions -/

private theorem bd_countSt {x : List Bool} {m : ℕ} (hk : Nat.size x.length + 2 ≤ L) :
    Bd L (countSt x m) :=
  bd_setSt (by simp) (by simp) (by simp; omega) (by simp) (by simp [length_symBits]; omega)
    (by simp; omega) (by simp) (by simp) (by simp; omega)

-- **One iteration of the counting loop.**
private theorem exec_countBody {n m : ℕ} {x : List Bool} (hk : Nat.size x.length + 2 ≤ L)
    (hBL : L + 100 ≤ B) (hn : n + 20 ≤ B) (hm1 : 1 ≤ m) (hmn : m ≤ x.length) :
    Exec body (nlRet x) B n (countBody) (countSt x m) (countSt x (m + 1)) := by
  have hsz : x.length < 2 ^ Nat.size x.length := Nat.size_le.1 (le_refl _)
  have hpw : (2 : ℕ) ^ Nat.size x.length ≤ 2 ^ (Nat.size x.length + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : m + 1 < 2 ^ (Nat.size x.length + 1) := by omega
  have hb0 : Bd L (countSt x m) := bd_countSt hk
  have hb1 : Bd L (setSt [] [] (bin (Nat.size x.length + 1) m) []
      [(inputTapeAt x m).getD false] (List.replicate (Nat.size x.length) true) [] []
      (bin (Nat.size x.length + 1) 1)) :=
    bd_setSt (by simp) (by simp) (by simp; omega) (by simp) (by simp; omega) (by simp; omega)
      (by simp) (by simp) (by simp; omega)
  have hb2 : Bd L (setSt [] [] (bin (Nat.size x.length + 1) m) [] []
      (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    bd_setSt (by simp) (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp; omega)
  have hb3 : Bd L (setSt [] [] (bin (Nat.size x.length + 1) (m + 1)) [] []
      (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    bd_setSt (by simp) (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp; omega)
  have e1 : Exec body (nlRet x) B (n + 1) (.pop (.inr .pq)) (countSt x m)
      (setSt [] [] (bin (Nat.size x.length + 1) m) [] [(inputTapeAt x m).getD false]
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    (exec_pop (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (s := countSt x m)
      (.inr .pq) (by omega) (hb0.mono (show L ≤ B by omega))).cast (by
      simp only [countSt, setSt, tail_symBits]
      stx)
  have e2 : Exec body (nlRet x) B (n + 1) (.pop (.inr .pq))
      (setSt [] [] (bin (Nat.size x.length + 1) m) [] [(inputTapeAt x m).getD false]
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1))
      (setSt [] [] (bin (Nat.size x.length + 1) m) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    (exec_pop (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pq) (by omega)
      (hb1.mono (show L ≤ B by omega))).cast (by simp only [setSt]; stx)
  have e3 : Exec body (nlRet x) B (n + 1)
      (addB (.inr .nr) (.inr .po) (.inl .t1) (.inl .y) (.inl .t2))
      (setSt [] [] (bin (Nat.size x.length + 1) m) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1))
      (setSt [] [] (bin (Nat.size x.length + 1) (m + 1)) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    (exec_addB (body := body) (Ret := nlRet x) (B := B) (L := L) (n := n + 1)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp [setSt]) (by simp [setSt]) (by simp [setSt])
      (by simp [setSt]) (by omega) (by omega) (by omega) hb2).cast (by
      simp only [setSt, addAux_bin_one]
      stx)
  have e4 : Exec body (nlRet x) B n (.call .read (.inr .nr) (.inr .pq))
      (setSt [] [] (bin (Nat.size x.length + 1) (m + 1)) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1))
      (countSt x (m + 1)) :=
    (exec_read (body := body) (B := B) (n := n) (x := x)
      (s := setSt [] [] (bin (Nat.size x.length + 1) (m + 1)) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1))
      (i := .inr .nr) (o := .inr .pq)
      (fits_of_bd (L := L) (Bd.update hb3 (.inr .pq) (by
        simp only [setSt, List.append_nil, addrVal_binLt hlt, length_symBits]
        omega)) hBL (by omega))).cast (by
      simp only [setSt, List.append_nil, addrVal_binLt hlt, countSt]
      stx)
  exact .seq e1 (.seq e2 (.seq e3 e4))

-- **The counting loop.** From the state of the position $m$ it ends at the position $|x| + 1$.
private theorem exec_countLoop {n : ℕ} {x : List Bool} (hk : Nat.size x.length + 2 ≤ L)
    (hBL : L + 100 ≤ B) (hn : n + 30 ≤ B) :
    ∀ d m : ℕ, m + d = x.length + 1 → 1 ≤ m →
      Exec body (nlRet x) B n (.whl (.inr .pq) false true countBody)
        (countSt x m) (countSt x (x.length + 1)) := by
  intro d
  induction d with
  | zero =>
    intro m hm hm1
    obtain rfl : m = x.length + 1 := by omega
    have hgt : ¬ (x.length + 1 ≤ x.length) := by omega
    refine Exec.whlF ?_ (fits_of_bd (bd_countSt (L := L) (x := x) (m := x.length + 1) hk) hBL
      (by omega))
    simp only [countSt, setSt, head_symBits, loopOn, pick,
      isSome_inputAt (show 1 ≤ x.length + 1 by omega)]
    simp [hgt]
  | succ d ih =>
    intro m hm hm1
    have hmn : m ≤ x.length := by omega
    refine Exec.whlT ?_ (exec_countBody (L := L) (n := n + 1) (m := m) (x := x) hk hBL
      (by omega) hm1 hmn) (ih (m + 1) (by omega) (by omega))
    simp only [countSt, setSt, head_symBits, loopOn, pick, isSome_inputAt hm1]
    simp [hmn]

-- **The counting routine.** It leaves the numeral of $|x| + 1$ in `nr`.
private theorem exec_countC {n : ℕ} {x : List Bool} (hk : Nat.size x.length + 2 ≤ L)
    (hBL : L + 100 ≤ B) (hn : n + 40 ≤ B) :
    Exec body (nlRet x) B n (countC)
      (setSt [] [] [] [] [] (List.replicate (Nat.size x.length) true) [] [] [])
      (setSt [] [] (bin (Nat.size x.length + 1) (x.length + 1)) [] []
        (List.replicate (Nat.size x.length) true) [] [] []) := by
  have hone : (1 : ℕ) < 2 ^ (Nat.size x.length + 1) := by
    have h := Nat.one_le_two_pow (n := Nat.size x.length)
    have h2 : (2 : ℕ) ^ (Nat.size x.length + 1) = 2 ^ Nat.size x.length * 2 := pow_succ 2 _
    omega
  have hb0 : Bd L (setSt ([] : List Bool) [] [] [] []
      (List.replicate (Nat.size x.length) true) [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp; omega) (by simp)
      (by simp) (by simp)
  have hb1 : Bd L (setSt ([] : List Bool) [] (List.replicate (Nat.size x.length) false) [] []
      (List.replicate (Nat.size x.length) true) [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp)
  have hb2 : Bd L (setSt ([] : List Bool) [] (bin (Nat.size x.length + 1) 1) [] []
      (List.replicate (Nat.size x.length) true) [] [] []) :=
    bd_setSt (by simp) (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp)
  have hb3 : Bd L (setSt ([] : List Bool) [] (bin (Nat.size x.length + 1) 1) [] []
      (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    bd_setSt (by simp) (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp; omega)
  have hb4 : Bd L (countSt x (x.length + 1)) := bd_countSt hk
  have hb5 : Bd L (setSt ([] : List Bool) [] (bin (Nat.size x.length + 1) (x.length + 1)) []
      [(inputTapeAt x (x.length + 1)).getD false]
      (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    bd_setSt (by simp) (by simp) (by simp; omega) (by simp) (by simp; omega) (by simp; omega)
      (by simp) (by simp) (by simp; omega)
  have hb6 : Bd L (setSt ([] : List Bool) [] (bin (Nat.size x.length + 1) (x.length + 1)) [] []
      (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    bd_setSt (by simp) (by simp) (by simp; omega) (by simp) (by simp) (by simp; omega)
      (by simp) (by simp) (by simp; omega)
  have f1 : Exec body (nlRet x) B (n + 1) (fill false (.inr .pU) (.inr .nr) (.inl .y))
      (setSt [] [] [] [] [] (List.replicate (Nat.size x.length) true) [] [] [])
      (setSt [] [] (List.replicate (Nat.size x.length) false) [] []
        (List.replicate (Nat.size x.length) true) [] [] []) :=
    (exec_fill (body := body) (Ret := nlRet x) (B := B) (n := n + 1) false
      (by simp) (by simp) (by simp) (by simp [setSt]) (by omega)
      (hb0.mono (show L ≤ B by omega))
      (by
        simp only [setSt, List.append_nil, List.length_replicate, setSt_nr]
        exact hb1.mono (show L ≤ B by omega))).cast (by
      simp only [setSt, List.append_nil, List.length_replicate]
      stx)
  have f2 : Exec body (nlRet x) B (n + 1) (.push (.inr .nr) true)
      (setSt [] [] (List.replicate (Nat.size x.length) false) [] []
        (List.replicate (Nat.size x.length) true) [] [] [])
      (setSt [] [] (bin (Nat.size x.length + 1) 1) [] []
        (List.replicate (Nat.size x.length) true) [] [] []) :=
    (exec_push (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .nr) true
      (by omega) (Bd.update (hb1.mono (show L ≤ B by omega)) _
        (by simp [setSt]; omega))).cast (by
      simp only [setSt, bin_one]
      stx)
  have f3 : Exec body (nlRet x) B (n + 1) (cp (.inr .nr) (.inr .po) (.inl .y))
      (setSt [] [] (bin (Nat.size x.length + 1) 1) [] []
        (List.replicate (Nat.size x.length) true) [] [] [])
      (setSt [] [] (bin (Nat.size x.length + 1) 1) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    (exec_cp (body := body) (Ret := nlRet x) (B := B) (n := n + 1)
      (by simp) (by simp) (by simp) (by simp [setSt]) (by omega)
      (hb2.mono (show L ≤ B by omega))
      (by
        simp only [setSt, List.append_nil, setSt_po]
        exact hb3.mono (show L ≤ B by omega))).cast (by
      simp only [setSt, List.append_nil]
      stx)
  have f4 : Exec body (nlRet x) B (n + 1) (.call .read (.inr .nr) (.inr .pq))
      (setSt [] [] (bin (Nat.size x.length + 1) 1) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1))
      (countSt x 1) :=
    (exec_read (body := body) (B := B) (n := n + 1) (x := x)
      (s := setSt [] [] (bin (Nat.size x.length + 1) 1) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1))
      (i := .inr .nr) (o := .inr .pq)
      (fits_of_bd (L := L) (Bd.update hb3 (.inr .pq) (by
        simp only [setSt, List.append_nil, addrVal_binLt hone, length_symBits]
        omega)) hBL (by omega))).cast (by
      simp only [setSt, List.append_nil, addrVal_binLt hone, countSt]
      stx)
  have f5 := exec_countLoop (body := body) (B := B) (L := L) (n := n + 1) (x := x) hk hBL
    (by omega) x.length 1 (by omega) (by omega)
  have f6 : Exec body (nlRet x) B (n + 1) (.pop (.inr .pq)) (countSt x (x.length + 1))
      (setSt [] [] (bin (Nat.size x.length + 1) (x.length + 1)) []
        [(inputTapeAt x (x.length + 1)).getD false]
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    (exec_pop (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pq) (by omega)
      (hb4.mono (show L ≤ B by omega))).cast (by
      simp only [countSt, setSt, tail_symBits]
      stx)
  have f7 : Exec body (nlRet x) B (n + 1) (.pop (.inr .pq))
      (setSt [] [] (bin (Nat.size x.length + 1) (x.length + 1)) []
        [(inputTapeAt x (x.length + 1)).getD false]
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1))
      (setSt [] [] (bin (Nat.size x.length + 1) (x.length + 1)) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1)) :=
    (exec_pop (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pq) (by omega)
      (hb5.mono (show L ≤ B by omega))).cast (by simp only [setSt]; stx)
  have f8 : Exec body (nlRet x) B n (clr (.inr .po))
      (setSt [] [] (bin (Nat.size x.length + 1) (x.length + 1)) [] []
        (List.replicate (Nat.size x.length) true) [] [] (bin (Nat.size x.length + 1) 1))
      (setSt [] [] (bin (Nat.size x.length + 1) (x.length + 1)) [] []
        (List.replicate (Nat.size x.length) true) [] [] []) :=
    (exec_clr (body := body) (Ret := nlRet x) (B := B) (n := n) (.inr .po) (by omega)
      (hb6.mono (show L ≤ B by omega))).cast (by stx)
  exact .seq f1 (.seq f2 (.seq f3 (.seq f4 (.seq f5 (.seq f6 (.seq f7 f8))))))

/-! ### Shaping the ruler and the width -/

-- **The shaping routine.** From the digits of the size in `pU` it builds the ruler and the
-- width and empties every temporary.
private theorem exec_shapeC {n C r k S : ℕ} {N : List Bool} {x : List Bool} (hSv : S = C * k + C)
    (hN : N.length ≤ L) (hk : k + 2 ≤ L) (hS2 : 2 * S + 2 ≤ L) (hrS : r * (2 * S + 2) ≤ L)
    (hBL : L + 100 ≤ B) (hn : n + 40 ≤ B) :
    Exec body (nlRet x) B n (shapeC C r)
      (setSt [] [] N [] [] (List.replicate k true) [] [] [])
      (setSt (List.replicate (r * (2 * S + 1)) true)
        (List.replicate S false ++ true :: List.replicate S false) N [] [] [] [] [] []) := by
  have hCk : C * (k + 1) = S := by rw [hSv, Nat.mul_succ]
  have hCL : C * (k + 1) ≤ L := by omega
  have hC : C ≤ L := le_trans (le_trans (Nat.le_mul_of_pos_right C (by omega)) (le_of_eq hCk))
    (by omega)
  have hSL : S ≤ L := by omega
  have hW : r * (2 * S + 1) ≤ L :=
    le_trans (Nat.mul_le_mul (le_refl r) (show 2 * S + 1 ≤ 2 * S + 2 by omega)) hrS
  have hr : r ≤ L := le_trans (Nat.le_mul_of_pos_right r (show 0 < 2 * S + 2 by omega)) hrS
  have hrep : List.replicate (2 * S) true
      = List.replicate S true ++ List.replicate S true := by
    rw [two_mul, List.replicate_add]
  have hb0 : Bd L (setSt ([] : List Bool) [] N [] [] (List.replicate k true) [] [] []) :=
    bd_setSt (by simp) (by simp) hN (by simp) (by simp) (by simp; omega) (by simp) (by simp)
      (by simp)
  have hb1 : Bd L (setSt ([] : List Bool) [] N [] [] (List.replicate k true)
      (List.replicate C true) [] []) :=
    bd_setSt (by simp) (by simp) hN (by simp) (by simp) (by simp; omega) (by simpa using hC)
      (by simp) (by simp)
  have hb2 : Bd L (setSt ([] : List Bool) [] N [] [] (List.replicate k true)
      (List.replicate S true) [] []) :=
    bd_setSt (by simp) (by simp) hN (by simp) (by simp) (by simp; omega) (by simpa using hSL)
      (by simp) (by simp)
  have hb3 : Bd L (setSt ([] : List Bool) [] N [] [] [] (List.replicate S true) [] []) :=
    bd_setSt (by simp) (by simp) hN (by simp) (by simp) (by simp) (by simpa using hSL)
      (by simp) (by simp)
  have hb4 : Bd L (setSt ([] : List Bool) (List.replicate S false) N [] [] []
      (List.replicate S true) [] []) :=
    bd_setSt (by simp) (by simpa using hSL) hN (by simp) (by simp) (by simp)
      (by simpa using hSL) (by simp) (by simp)
  have hb5 : Bd L (setSt ([] : List Bool) (true :: List.replicate S false) N [] [] []
      (List.replicate S true) [] []) :=
    bd_setSt (by simp) (by simp; omega) hN (by simp) (by simp) (by simp)
      (by simpa using hSL) (by simp) (by simp)
  have hb6 : Bd L (setSt ([] : List Bool)
      (List.replicate S false ++ true :: List.replicate S false) N [] [] []
      (List.replicate S true) [] []) :=
    bd_setSt (by simp) (by simp; omega) hN (by simp) (by simp) (by simp)
      (by simpa using hSL) (by simp) (by simp)
  have hb7 : Bd L (setSt ([] : List Bool)
      (List.replicate S false ++ true :: List.replicate S false) N [] [] []
      (List.replicate S true) (List.replicate S true) []) :=
    bd_setSt (by simp) (by simp; omega) hN (by simp) (by simp) (by simp)
      (by simpa using hSL) (by simpa using hSL) (by simp)
  have hb8 : Bd L (setSt ([] : List Bool)
      (List.replicate S false ++ true :: List.replicate S false) N [] [] []
      (List.replicate S true) (List.replicate (2 * S) true) []) :=
    bd_setSt (by simp) (by simp; omega) hN (by simp) (by simp) (by simp)
      (by simpa using hSL) (by simp; omega) (by simp)
  have hb9 : Bd L (setSt ([] : List Bool)
      (List.replicate S false ++ true :: List.replicate S false) N [] [] []
      (List.replicate S true) (List.replicate (2 * S + 1) true) []) :=
    bd_setSt (by simp) (by simp; omega) hN (by simp) (by simp) (by simp)
      (by simpa using hSL) (by simp; omega) (by simp)
  have hb10 : Bd L (setSt ([] : List Bool)
      (List.replicate S false ++ true :: List.replicate S false) N [] [] [] []
      (List.replicate (2 * S + 1) true) []) :=
    bd_setSt (by simp) (by simp; omega) hN (by simp) (by simp) (by simp) (by simp)
      (by simp; omega) (by simp)
  have hb11 : Bd L (setSt (List.replicate r true)
      (List.replicate S false ++ true :: List.replicate S false) N [] [] [] []
      (List.replicate (2 * S + 1) true) []) :=
    bd_setSt (by simpa using hr) (by simp; omega) hN (by simp) (by simp) (by simp) (by simp)
      (by simp; omega) (by simp)
  have hb12 : Bd L (setSt (List.replicate (r * (2 * S + 1)) true)
      (List.replicate S false ++ true :: List.replicate S false) N [] [] [] []
      (List.replicate (2 * S + 1) true) []) :=
    bd_setSt (by simpa using hW) (by simp; omega) hN (by simp) (by simp) (by simp) (by simp)
      (by simp; omega) (by simp)
  have g1 : Exec body (nlRet x) B (n + 1)
      (hornerC (.inr .pU) (.inr .pS) (.inl .y) (.inl .t1) [C])
      (setSt [] [] N [] [] (List.replicate k true) [] [] [])
      (setSt [] [] N [] [] (List.replicate k true) (List.replicate C true) [] []) :=
    (exec_horner (body := body) (Ret := nlRet x) (B := B) (L := L) (n := n + 1) (m := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega)
      [C] 0 _ (by simp [setSt]) (by simp [setSt]) (by simp [setSt]) (by simp [setSt]) hb0
      (by simpa using hCL)).cast (by
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      stx)
  have g2 : Exec body (nlRet x) B (n + 1)
      (hornerC (.inr .pU) (.inr .pS) (.inl .y) (.inl .t1) [C])
      (setSt [] [] N [] [] (List.replicate k true) (List.replicate C true) [] [])
      (setSt [] [] N [] [] (List.replicate k true) (List.replicate S true) [] []) :=
    (exec_horner (body := body) (Ret := nlRet x) (B := B) (L := L) (n := n + 1) (m := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega)
      [C] C _ (by simp [setSt]) (by simp [setSt]) (by simp [setSt]) (by simp [setSt]) hb1
      (by
        change (C + C) * (k + 1) ^ 1 ≤ L
        rw [pow_one, show C + C = 2 * C from by omega, Nat.mul_assoc, hCk]
        omega)).cast (by
      simp only [List.foldl_cons, List.foldl_nil, ← hSv]
      stx)
  have g3 : Exec body (nlRet x) B (n + 1) (clr (.inr .pU))
      (setSt [] [] N [] [] (List.replicate k true) (List.replicate S true) [] [])
      (setSt [] [] N [] [] [] (List.replicate S true) [] []) :=
    (exec_clr (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pU) (by omega)
      (hb2.mono (show L ≤ B by omega))).cast (by stx)
  have g4 : Exec body (nlRet x) B (n + 1) (fill false (.inr .pS) (.inr .ru) (.inl .y))
      (setSt [] [] N [] [] [] (List.replicate S true) [] [])
      (setSt [] (List.replicate S false) N [] [] [] (List.replicate S true) [] []) :=
    (exec_fill (body := body) (Ret := nlRet x) (B := B) (n := n + 1) false
      (by simp) (by simp) (by simp) (by simp [setSt]) (by omega)
      (hb3.mono (show L ≤ B by omega))
      (by
        simp only [setSt, List.append_nil, List.length_replicate, setSt_ru]
        exact hb4.mono (show L ≤ B by omega))).cast (by
      simp only [setSt, List.append_nil, List.length_replicate]
      stx)
  have g5 : Exec body (nlRet x) B (n + 1) (.push (.inr .ru) true)
      (setSt [] (List.replicate S false) N [] [] [] (List.replicate S true) [] [])
      (setSt [] (true :: List.replicate S false) N [] [] [] (List.replicate S true) [] []) :=
    (exec_push (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .ru) true
      (by omega) (Bd.update (hb4.mono (show L ≤ B by omega)) _
        (by simp [setSt]; omega))).cast (by simp only [setSt]; stx)
  have g6 : Exec body (nlRet x) B (n + 1) (fill false (.inr .pS) (.inr .ru) (.inl .y))
      (setSt [] (true :: List.replicate S false) N [] [] [] (List.replicate S true) [] [])
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] []
        (List.replicate S true) [] []) :=
    (exec_fill (body := body) (Ret := nlRet x) (B := B) (n := n + 1) false
      (by simp) (by simp) (by simp) (by simp [setSt]) (by omega)
      (hb5.mono (show L ≤ B by omega))
      (by
        simp only [setSt, List.length_replicate, setSt_ru]
        exact hb6.mono (show L ≤ B by omega))).cast (by
      simp only [setSt, List.length_replicate]
      stx)
  have g7 : Exec body (nlRet x) B (n + 1) (fill true (.inr .pS) (.inr .pT) (.inl .y))
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] []
        (List.replicate S true) [] [])
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] []
        (List.replicate S true) (List.replicate S true) []) :=
    (exec_fill (body := body) (Ret := nlRet x) (B := B) (n := n + 1) true
      (by simp) (by simp) (by simp) (by simp [setSt]) (by omega)
      (hb6.mono (show L ≤ B by omega))
      (by
        simp only [setSt, List.append_nil, List.length_replicate, setSt_pT]
        exact hb7.mono (show L ≤ B by omega))).cast (by
      simp only [setSt, List.append_nil, List.length_replicate]
      stx)
  have g8 : Exec body (nlRet x) B (n + 1) (fill true (.inr .pS) (.inr .pT) (.inl .y))
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] []
        (List.replicate S true) (List.replicate S true) [])
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] []
        (List.replicate S true) (List.replicate (2 * S) true) []) :=
    (exec_fill (body := body) (Ret := nlRet x) (B := B) (n := n + 1) true
      (by simp) (by simp) (by simp) (by simp [setSt]) (by omega)
      (hb7.mono (show L ≤ B by omega))
      (by
        simp only [setSt, List.length_replicate, ← hrep, setSt_pT]
        exact hb8.mono (show L ≤ B by omega))).cast (by
      simp only [setSt, List.length_replicate, ← hrep]
      stx)
  have g9 : Exec body (nlRet x) B (n + 1) (.push (.inr .pT) true)
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] []
        (List.replicate S true) (List.replicate (2 * S) true) [])
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] []
        (List.replicate S true) (List.replicate (2 * S + 1) true) []) :=
    (exec_push (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pT) true
      (by omega) (Bd.update (hb8.mono (show L ≤ B by omega)) _
        (by simp [setSt]; omega))).cast (by
      simp only [setSt, List.replicate_succ]
      stx)
  have g10 : Exec body (nlRet x) B (n + 1) (clr (.inr .pS))
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] []
        (List.replicate S true) (List.replicate (2 * S + 1) true) [])
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] [] []
        (List.replicate (2 * S + 1) true) []) :=
    (exec_clr (body := body) (Ret := nlRet x) (B := B) (n := n + 1) (.inr .pS) (by omega)
      (hb9.mono (show L ≤ B by omega))).cast (by stx)
  have g11 : Exec body (nlRet x) B (n + 1)
      (hornerC (.inr .pT) (.inl .W) (.inl .y) (.inl .t1) [r])
      (setSt [] (List.replicate S false ++ true :: List.replicate S false) N [] [] [] []
        (List.replicate (2 * S + 1) true) [])
      (setSt (List.replicate r true)
        (List.replicate S false ++ true :: List.replicate S false) N [] [] [] []
        (List.replicate (2 * S + 1) true) []) :=
    (exec_horner (body := body) (Ret := nlRet x) (B := B) (L := L) (n := n + 1)
      (m := 2 * S + 1) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by omega) (by omega) [r] 0 _ (by simp [setSt]) (by simp [setSt]) (by simp [setSt])
      (by simp [setSt]) hb10
      (by
        change (0 + r) * (2 * S + 1 + 1) ^ 1 ≤ L
        rw [pow_one, show 2 * S + 1 + 1 = 2 * S + 2 from by omega, Nat.zero_add]
        exact hrS)).cast (by
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      stx)
  have g12 : Exec body (nlRet x) B (n + 1)
      (hornerC (.inr .pT) (.inl .W) (.inl .y) (.inl .t1) [0])
      (setSt (List.replicate r true)
        (List.replicate S false ++ true :: List.replicate S false) N [] [] [] []
        (List.replicate (2 * S + 1) true) [])
      (setSt (List.replicate (r * (2 * S + 1)) true)
        (List.replicate S false ++ true :: List.replicate S false) N [] [] [] []
        (List.replicate (2 * S + 1) true) []) :=
    (exec_horner (body := body) (Ret := nlRet x) (B := B) (L := L) (n := n + 1)
      (m := 2 * S + 1) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by omega) (by omega) [0] r _ (by simp [setSt]) (by simp [setSt]) (by simp [setSt])
      (by simp [setSt]) hb11
      (by
        change (r + 0) * (2 * S + 1 + 1) ^ 1 ≤ L
        rw [pow_one, show 2 * S + 1 + 1 = 2 * S + 2 from by omega, Nat.add_zero]
        exact hrS)).cast (by
      simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero]
      stx)
  have g13 : Exec body (nlRet x) B n (clr (.inr .pT))
      (setSt (List.replicate (r * (2 * S + 1)) true)
        (List.replicate S false ++ true :: List.replicate S false) N [] [] [] []
        (List.replicate (2 * S + 1) true) [])
      (setSt (List.replicate (r * (2 * S + 1)) true)
        (List.replicate S false ++ true :: List.replicate S false) N [] [] [] [] [] []) :=
    (exec_clr (body := body) (Ret := nlRet x) (B := B) (n := n) (.inr .pT) (by omega)
      (hb12.mono (show L ≤ B by omega))).cast (by stx)
  exact .seq g1 (.seq g2 (.seq g3 (.seq g4 (.seq g5 (.seq g6 (.seq g7 (.seq g8
    (.seq g9 (.seq g10 (.seq g11 (.seq g12 g13)))))))))))

/-! ### Runs of the setup -/

/-- **Runs of the setup routine.** For every input $x$, at depth $1$ and with a bound $B$ large
enough, the runs of `setupC C r` from the empty state end exactly in `setupState w (sctx C |x|)`,
with $w = r(2S + 1)$ for $S$ = `radius C |x|`. -/
theorem exec_setupC_iff {P : Type} {body : P → Cmd (CountReg ⊕ InstReg) NLOracle P} {B C r : ℕ}
    (x : List Bool)
    (hB : 100 + 4 * (r + 1) * (2 * radius C x.length + 2) + 4 * (Nat.size x.length + 1) ≤ B)
    (s' : Regs (CountReg ⊕ InstReg)) :
    Exec body (nlRet x) B 1 (setupC C r) (fun _ => []) s' ↔
      s' = setupState (r * (2 * radius C x.length + 1)) (sctx C x.length) := by
  obtain ⟨L, hbig, hk4, hBL⟩ : ∃ L : ℕ, 4 * (r + 1) * (2 * radius C x.length + 2) ≤ L ∧
      4 * (Nat.size x.length + 1) ≤ L ∧ L + 100 ≤ B := by
    refine ⟨4 * (r + 1) * (2 * radius C x.length + 2) + 4 * (Nat.size x.length + 1),
      Nat.le_add_right _ _, Nat.le_add_left _ _, ?_⟩
    omega
  have hS2 : 2 * radius C x.length + 2 ≤ L :=
    le_trans (Nat.le_mul_of_pos_left _ (show 0 < 4 * (r + 1) by omega)) hbig
  have hrS : r * (2 * radius C x.length + 2) ≤ L :=
    le_trans (Nat.mul_le_mul (show r ≤ 4 * (r + 1) by omega) (le_refl _)) hbig
  have hk : Nat.size x.length + 3 ≤ L := by omega
  have hst : (fun _ => []) = setSt ([] : List Bool) [] [] [] [] [] [] [] [] := by stx
  have hfin : setSt (List.replicate (r * (2 * radius C x.length + 1)) true)
      (List.replicate (radius C x.length) false ++ true ::
        List.replicate (radius C x.length) false)
      (bin (Nat.size x.length + 1) (x.length + 1)) [] [] [] [] [] []
      = setupState (r * (2 * radius C x.length + 1)) (sctx C x.length) := by
    funext q
    rcases q with q | q <;> cases q <;> simp [setSt, setupState, sctx]
  have hfwd : Exec body (nlRet x) B 1 (setupC C r) (setSt [] [] [] [] [] [] [] [] [])
      (setupState (r * (2 * radius C x.length + 1)) (sctx C x.length)) :=
    .seq (exec_probeC (L := L) (n := 2) (x := x) hk hBL (by omega))
      (.seq (exec_countC (L := L) (n := 2) (x := x) (by omega) hBL (by omega))
        ((exec_shapeC (L := L) (n := 1) (C := C) (r := r) (k := Nat.size x.length)
          (S := radius C x.length) (N := bin (Nat.size x.length + 1) (x.length + 1))
          (x := x) rfl (by simp; omega) (by omega) hS2 hrS hBL (by omega)).cast hfin))
  rw [hst]
  exact exec_iff_of_oraclesOnly (funct_read x) (det_setupC C r) hfwd

end Cslib.Complexity.Immerman
