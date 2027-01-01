/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.Reduction
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmeticFunProp

/-!
# An explicit form of the reduction to TQBF, in polynomial time

The reduction `Machine.reduce c b` writes the reachability formula of the step circuit of a code
`c`. This file restates that formula with natural-number indices only: the sizes (`mN`, `DN`,
`WN`, `GN`), the block positions and wire numbers, the gates of the step circuit with their
inputs numbered (`clInS`, …, `outCell`), and the whole prefix and matrix (`prefixN`, `matrixN`),
taking the lists `List.range m`, `List.range D`, … as arguments. Each piece is polynomial-time
(`IsPolyTime`), by `fun_prop` with the closure lemmas of
`CSLibExt.Computability.Complexity.PolynomialEncoding.FunProp` and `.BinaryArithmeticFunProp`. The
equality with `Machine.reduce` is in `CSLibExt.Complexity.TQBF.ReduceEq`, and the polynomial time
of `reduceN` itself in `CSLibExt.Complexity.TQBF.PSPACEHard`.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Machine.Explicit

open Cslib.Turing.MultiTapeTM Cslib.Complexity.TQBF.Reach Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt MetaMathlibExt.BitstringEncoding Cslib.Logic.LegacyPL

variable {k : ℕ} (c : Code k) (b : Bounds)

/-! ### Sizes and positions -/

/-- The number of input-head positions, $n + 2$. -/
def mN (n : ℕ) : ℕ := n + 2

/-- The window size, $2R + 1$ with $R = 2(c_1 n^d + c_2)$. -/
def DN (n : ℕ) : ℕ := 2 * (2 * b.space n) + 1

/-- The number of block bits, $N + m + 2 + 2kD$. -/
def WN (n : ℕ) : ℕ := c.stateBound + mN n + 2 + 2 * (k * DN b n)

/-- The number of internal wire codes, $16((E + m + k + D + 8)^2 + 1)^2$. -/
def GN (n : ℕ) : ℕ := 16 * ((c.table.length + mN n + k + DN b n + 8) ^ 2 + 1) ^ 2

/-- The first auxiliary variable, $2W + I(3W + 1)$. -/
def auxN (n : ℕ) : ℕ := 2 * WN c b n + b.levels n * (3 * WN c b n + 1)

/-- The first variable of the current block at depth $I$, $2W + (I - 1)(3W + 1) + W + 1$. -/
def xBN (n : ℕ) : ℕ := 2 * WN c b n + (b.levels n - 1) * (3 * WN c b n + 1) + WN c b n + 1

/-- The first variable of the next block at depth $I$, the current block's first variable
plus $W$. -/
def yBN (n : ℕ) : ℕ := xBN c b n + WN c b n

/-- The position of bit $b$ of cell $u$ of tape $i$: $N + m + 2 + 2(iD + u) + b$. -/
def cellN (n i u : ℕ) (bb : Bool) : ℕ :=
  c.stateBound + mN n + 2 + 2 * (i * DN b n + u) + bb.toNat

/-- The code of a signal $s$ with fields $(f_1, f_2, f_3)$: $\mathrm{code3}(2, f_1, f_2, f_3)$. -/
def sigC (s : Sig k) : ℕ := code3 2 s.fields.1 s.fields.2.1 s.fields.2.2

/-! ### Clauses -/

/-- **Tseitin clauses with a cond.** The Tseitin clauses of $y \leftrightarrow (o, L)$: for $o$ true
(AND) the clause $y \vee \bigvee \neg L$ and the clauses $\neg y \vee \ell$; for $o$ false (OR) the
clause $\neg y \vee \bigvee L$ and the clauses $\neg \ell \vee y$. -/
def defC (y : ℕ) (o : Bool) (L : List (ℕ × Bool)) : CNF :=
  cond o (((y, true) :: L.map fun l => (l.1, !l.2)) :: L.map fun l => [(y, false), l])
    (((y, false) :: L) :: L.map fun l => [(l.1, !l.2), (y, true)])

theorem defC_eq (y : ℕ) (o : Bool) (L : List (ℕ × Bool)) : defC y o L = defClauses y (o, L) := by
  cases o <;> rfl

theorem isPolyTime_defCBase : IsPolyTime (fun t : ℕ × Bool × List (ℕ × Bool) => defC t.1 t.2.1
    t.2.2) :=
  by unfold defC; fun_prop

@[fun_prop]
theorem isPolyTime_defC {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
    {y : α → ℕ} {o : α → Bool}
    {L : α → List (ℕ × Bool)} (hy : IsPolyTime y) (ho : IsPolyTime o) (hL : IsPolyTime L) :
    IsPolyTime (fun a => defC (y a) (o a) (L a)) :=
  isPolyTime_fun_comp isPolyTime_defCBase (isPolyTime_fun_pair hy (isPolyTime_fun_pair ho hL))

/-! ### The sizes are polynomial-time -/

section Sizes

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α] {f : α → ℕ}

@[fun_prop] theorem isPolyTime_space (hf : IsPolyTime f) :
    IsPolyTime (fun a => b.space (f a)) := by
  unfold Bounds.space; fun_prop
@[fun_prop] theorem isPolyTime_levels (hf : IsPolyTime f) :
    IsPolyTime (fun a => b.levels (f a)) := by
  unfold Bounds.levels; fun_prop
omit [Inhabited α] [PolyDecode α] in
@[fun_prop] theorem isPolyTime_mN (hf : IsPolyTime f) : IsPolyTime (fun a => mN (f a)) := by
  unfold mN; fun_prop
@[fun_prop] theorem isPolyTime_DN (hf : IsPolyTime f) : IsPolyTime (fun a => DN b (f a)) := by
  unfold DN; fun_prop
@[fun_prop] theorem isPolyTime_WN (hf : IsPolyTime f) : IsPolyTime (fun a => WN c b (f a)) := by
  unfold WN; fun_prop
@[fun_prop] theorem isPolyTime_GN (hf : IsPolyTime f) : IsPolyTime (fun a => GN c b (f a)) := by
  unfold GN; fun_prop
@[fun_prop] theorem isPolyTime_auxN (hf : IsPolyTime f) : IsPolyTime (fun a => auxN c b (f a)) := by
  unfold auxN; fun_prop
@[fun_prop] theorem isPolyTime_xBN (hf : IsPolyTime f) : IsPolyTime (fun a => xBN c b (f a)) := by
  unfold xBN; fun_prop
@[fun_prop] theorem isPolyTime_yBN (hf : IsPolyTime f) : IsPolyTime (fun a => yBN c b (f a)) := by
  unfold yBN; fun_prop

@[fun_prop] theorem isPolyTime_cellN {g h : α → ℕ} {bb : α → Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) (hh : IsPolyTime h) (hb : IsPolyTime bb) :
    IsPolyTime (fun a => cellN c b (f a) (g a) (h a) (bb a)) := by
  have hbt : IsPolyTime (fun a => (bb a).toNat) :=
    isPolyTime_congr (isPolyTime_fun_cond hb (isPolyTime_fun_const 1) (isPolyTime_fun_const 0))
      (fun a => by cases bb a <;> rfl)
  unfold cellN; fun_prop

@[fun_prop] theorem isPolyTime_code3 {t g h : α → ℕ} (ht : IsPolyTime t) (hf : IsPolyTime f)
    (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime (fun a => code3 (t a) (f a) (g a) (h a)) := by
  unfold code3; fun_prop

end Sizes

/-! ### The gates of the step circuit, numbered -/

/-- **The input symbol test.** Whether the input symbol at shifted position $p$ of $x$ is $a$: for
$a$ blank, $p = 0$ or $p > |x|$; for $a = b$, $1 \le p \le |x|$ and $x_{p-1} = b$. -/
def symIs (x : List Bool) (p : ℕ) : Option Bool → Bool
  | none => decide (p = 0) || decide (x.length < p)
  | some bb => !decide (p = 0) && decide (p ≤ x.length) && (x.getD (p - 1) false == bb)

theorem isPolyTime_symIs (a : Option Bool) : IsPolyTime (fun q : List Bool × ℕ => symIs q.1 q.2 a)
    := by
  cases a with
  | none => unfold symIs; fun_prop
  | some bb => unfold symIs; fun_prop

-- The clauses of the wire $\mathrm{inS}(a)$: OR of the input-head bits $p < m$ with symbol $a$.
def clInS (n : ℕ) (x : List Bool) (rm : List ℕ) (a : Option Bool) : CNF :=
  defC (auxN c b n + code3 0 (ob a) 0 0) false
    ((rm.filter fun p => symIs x p a).map fun p => (xBN c b n + (c.stateBound + p), true))

theorem isPolyTime_clInS (a : Option Bool) :
    IsPolyTime (fun e : ℕ × List Bool × List ℕ => clInS c b e.1 e.2.1 e.2.2 a) := by
  have := isPolyTime_symIs a
  have hs : IsPolyTime (fun q : (ℕ × List Bool × List ℕ) × ℕ => symIs q.1.2.1 q.2 a) :=
    isPolyTime_fun_comp (g := fun q : (ℕ × List Bool × List ℕ) × ℕ => (q.1.2.1, q.2)) this
      (by fun_prop)
  unfold clInS
  fun_prop

-- The literals reading a head symbol of tape $i$, numbered.
def readN (n i : ℕ) : Option Bool → List (ℕ × Bool)
  | none => [(xBN c b n + cellN c b n i (2 * b.space n) false, false)]
  | some bb => [(xBN c b n + cellN c b n i (2 * b.space n) false, true),
      (xBN c b n + cellN c b n i (2 * b.space n) true, bb)]

theorem isPolyTime_readN (i : ℕ) (w : Option Bool) : IsPolyTime (fun n => readN c b n i w) := by
  cases w <;> (unfold readN; fun_prop)

-- The clauses of the wire $\mathrm{sit}(t)$, numbered.
noncomputable def clSit (n : ℕ) (t : Fin c.table.length) : CNF :=
  if (c.table[t]).1.1 < c.stateBound ∧
      ∀ t' : Fin c.table.length, t' < t → (c.table[t']).1 ≠ (c.table[t]).1 then
    defC (auxN c b n + code3 1 t 0 0) true
      ([(xBN c b n + (c.table[t]).1.1, true),
        (auxN c b n + code3 0 (ob (c.table[t]).1.2.1) 0 0, true)] ++
        (List.finRange k).flatMap fun i : Fin k => readN c b n i.val ((c.table[t]).1.2.2 i))
  else defC (auxN c b n + code3 1 t 0 0) false []

theorem isPolyTime_clSit (t : Fin c.table.length) : IsPolyTime (fun n => clSit c b n t) := by
  unfold clSit
  split
  · have hr := isPolyTime_flatMap_const (List.finRange k)
      (h := fun (i : Fin k) n => readN c b n i.val ((c.table[t]).1.2.2 i))
      (fun i _ => isPolyTime_readN c b _ _)
    fun_prop
  · fun_prop

-- The clauses of the wire $\mathrm{sig}(s)$, numbered.
def clSig (n : ℕ) (s : Sig k) : CNF :=
  defC (auxN c b n + sigC s) false
    (((List.finRange c.table.length).filter fun t => sigB s (c.table[t]).2).map
      fun t : Fin c.table.length => (auxN c b n + code3 1 t.val 0 0, true))

theorem isPolyTime_clSig (s : Sig k) : IsPolyTime (fun n => clSig c b n s) := by
  have := isPolyTime_map_const ((List.finRange c.table.length).filter fun t => sigB s
      (c.table[t]).2)
    (h := fun (t : Fin c.table.length) n => (auxN c b n + code3 1 t.val 0 0, true))
    (fun _ _ => by fun_prop)
  unfold clSig
  fun_prop

-- The clauses of the wire $\mathrm{keep}(i, b)$, numbered.
def clKeep (n i : ℕ) (bb : Bool) : CNF :=
  defC (auxN c b n + code3 3 i bb.toNat 0) true
    [(auxN c b n + code3 2 5 i 0, false), (xBN c b n + cellN c b n i (2 * b.space n) bb, true)]

-- The clauses of the wire $\mathrm{hc}(i, b)$, numbered.
def clHc (n i : ℕ) : Bool → CNF
  | false => defC (auxN c b n + code3 4 i 0 0) false
      [(auxN c b n + code3 2 4 i 1, true), (auxN c b n + code3 2 4 i 2, true),
        (auxN c b n + code3 3 i 0 0, true)]
  | true => defC (auxN c b n + code3 4 i 1 0) false
      [(auxN c b n + code3 2 4 i 2, true), (auxN c b n + code3 3 i 1 0, true)]

-- The clauses of the wire $\mathrm{aL}(p)$, numbered.
def clAL (n p : ℕ) : CNF :=
  defC (auxN c b n + code3 5 p 0 0) true
    [(auxN c b n + code3 2 0 0 0, true), (xBN c b n + (c.stateBound + p), true)]

-- The clauses of the wire $\mathrm{aR}(p)$, numbered.
def clAR (n p : ℕ) : CNF :=
  defC (auxN c b n + code3 6 p 0 0) true
    [(auxN c b n + code3 2 1 0 0, true), (xBN c b n + (c.stateBound + p), true)]

-- The clauses of the wire $\mathrm{aS}(p)$, numbered.
def clAS (n p : ℕ) : CNF :=
  defC (auxN c b n + code3 7 p 0 0) true
    [(auxN c b n + code3 2 0 0 0, false), (auxN c b n + code3 2 1 0 0, false),
      (xBN c b n + (c.stateBound + p), true)]

-- The literal on bit $b$ of cell $v$ of tape $i$ after the write, numbered.
def oldN (n i v : ℕ) (bb : Bool) : ℕ × Bool :=
  cond (decide (v = (2 * b.space n))) (auxN c b n + code3 4 i bb.toNat 0, true)
    (xBN c b n + cellN c b n i v bb, true)

-- The clauses of the wire $\mathrm{cL}(i, u, b)$, numbered.
def clCL (n i u : ℕ) (bb : Bool) : CNF :=
  defC (auxN c b n + code3 8 i u bb.toNat) (!decide (u = 0))
    (cond (decide (u = 0)) [] [(auxN c b n + code3 2 2 i 0, true), oldN c b n i (u - 1) bb])

-- The clauses of the wire $\mathrm{cR}(i, u, b)$, numbered.
def clCR (n i u : ℕ) (bb : Bool) : CNF :=
  defC (auxN c b n + code3 9 i u bb.toNat) (!decide (u + 1 = DN b n))
    (cond (decide (u + 1 = DN b n)) []
      [(auxN c b n + code3 2 3 i 0, true), oldN c b n i (u + 1) bb])

-- The clauses of the wire $\mathrm{cS}(i, u, b)$, numbered.
def clCS (n i u : ℕ) (bb : Bool) : CNF :=
  defC (auxN c b n + code3 10 i u bb.toNat) true
    [(auxN c b n + code3 2 2 i 0, false), (auxN c b n + code3 2 3 i 0, false),
      oldN c b n i u bb]

-- The clauses of the wire $\mathrm{oK}$, numbered.
def clOK (n : ℕ) : CNF :=
  defC (auxN c b n + code3 11 0 0 0) true
    [(xBN c b n + (c.stateBound + mN n), true), (xBN c b n + (c.stateBound + mN n + 1), true)]

-- The clauses of the wire $\mathrm{oN}$, numbered.
def clON (n : ℕ) : CNF :=
  defC (auxN c b n + code3 12 0 0 0) true
    [(xBN c b n + (c.stateBound + mN n), false), (auxN c b n + code3 2 6 1 0, true)]

/-! ### Output gates, numbered -/

-- The output clauses of state bit $q$.
def outSt (n : ℕ) (q : Fin c.stateBound) : CNF :=
  defC (yBN c b n + q) false
    (((List.finRange c.table.length).filter
      fun t => decide ((c.table[t]).2.next = some (q : ℕ))).map
        fun t : Fin c.table.length => (auxN c b n + code3 1 t.val 0 0, true))

-- The literals contributed by input-head position $q$ to the output gate of position $p$. The input
-- head moves by `Code.Config.moveInput`.
def ipLits (n q p : ℕ) : List (ℕ × Bool) :=
  cond (decide (Code.Config.moveInput n q 0 = p)) [(auxN c b n + code3 5 q 0 0, true)] [] ++
    cond (decide (Code.Config.moveInput n q 2 = p)) [(auxN c b n + code3 6 q 0 0, true)] [] ++
    cond (decide (q = p)) [(auxN c b n + code3 7 q 0 0, true)] []

-- The output clauses of input-head bit $p$.
def outIp (n : ℕ) (rm : List ℕ) (p : ℕ) : CNF :=
  defC (yBN c b n + (c.stateBound + p)) false (rm.flatMap fun q => ipLits c b n q p)

-- The output clauses of bit $b$ of cell $u$ of tape $i$.
def outCell (n i u : ℕ) (bb : Bool) : CNF :=
  defC (yBN c b n + cellN c b n i u bb) false
    [(auxN c b n + code3 8 i u bb.toNat, true), (auxN c b n + code3 9 i u bb.toNat, true),
      (auxN c b n + code3 10 i u bb.toNat, true)]

-- The output clauses of the output-written bit.
def outOw (n : ℕ) : CNF :=
  defC (yBN c b n + (c.stateBound + mN n)) false
    [(xBN c b n + (c.stateBound + mN n), true), (auxN c b n + code3 2 6 0 0, true),
      (auxN c b n + code3 2 6 1 0, true)]

-- The output clauses of the first-output-bit bit.
def outOv (n : ℕ) : CNF :=
  defC (yBN c b n + (c.stateBound + mN n + 1)) false
    [(auxN c b n + code3 11 0 0 0, true), (auxN c b n + code3 12 0 0 0, true)]

/-! ### The pieces are polynomial-time -/

section Pieces

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α] {f g h : α → ℕ}
  {bb : α → Bool}

@[fun_prop] theorem isPolyTime_clKeep (hf : IsPolyTime f) (hg : IsPolyTime g) (hb : IsPolyTime bb) :
    IsPolyTime (fun a => clKeep c b (f a) (g a) (bb a)) := by unfold clKeep; fun_prop

theorem isPolyTime_clHc (i : ℕ) (bb : Bool) : IsPolyTime (fun n => clHc c b n i bb) := by
  cases bb <;> (unfold clHc; fun_prop)

@[fun_prop] theorem isPolyTime_clAL (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => clAL c b (f a) (g a)) := by unfold clAL; fun_prop
@[fun_prop] theorem isPolyTime_clAR (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => clAR c b (f a) (g a)) := by unfold clAR; fun_prop
@[fun_prop] theorem isPolyTime_clAS (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => clAS c b (f a) (g a)) := by unfold clAS; fun_prop

@[fun_prop] theorem isPolyTime_oldN {r : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hr : IsPolyTime r) (hb : IsPolyTime bb) :
    IsPolyTime (fun a => oldN c b (f a) (g a) (r a) (bb a)) := by
  unfold oldN; fun_prop

@[fun_prop] theorem isPolyTime_clCL (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h)
    (hb : IsPolyTime bb) : IsPolyTime (fun a => clCL c b (f a) (g a) (h a) (bb a)) := by
  unfold clCL; fun_prop
@[fun_prop] theorem isPolyTime_clCR (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h)
    (hb : IsPolyTime bb) : IsPolyTime (fun a => clCR c b (f a) (g a) (h a) (bb a)) := by
  unfold clCR; fun_prop
@[fun_prop] theorem isPolyTime_clCS (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h)
    (hb : IsPolyTime bb) : IsPolyTime (fun a => clCS c b (f a) (g a) (h a) (bb a)) := by
  unfold clCS; fun_prop
@[fun_prop] theorem isPolyTime_clOK (hf : IsPolyTime f) : IsPolyTime (fun a => clOK c b (f a)) := by
  unfold clOK; fun_prop
@[fun_prop] theorem isPolyTime_clON (hf : IsPolyTime f) : IsPolyTime (fun a => clON c b (f a)) := by
  unfold clON; fun_prop

theorem isPolyTime_outSt (q : Fin c.stateBound) : IsPolyTime (fun n => outSt c b n q) := by
  have := isPolyTime_map_const ((List.finRange c.table.length).filter
      fun t => decide ((c.table[t]).2.next = some (q : ℕ)))
    (h := fun (t : Fin c.table.length) n => (auxN c b n + code3 1 t.val 0 0, true))
    (fun _ _ => by fun_prop)
  unfold outSt
  fun_prop

@[fun_prop] theorem isPolyTime_moveInput {r : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hr : IsPolyTime r) : IsPolyTime (fun a => Code.Config.moveInput (f a) (g a) (r a)) := by
  have h : IsPolyTime fun a => cond (decide (r a = 0)) (g a - 1) (cond (decide (r a = 1)) (g a)
      (cond (decide (g a < f a)) (g a + 1) (f a + 1))) := by fun_prop
  refine isPolyTime_congr h fun a => ?_
  simp only [Code.Config.moveInput, Bool.cond_decide]
  split_ifs <;> omega

@[fun_prop] theorem isPolyTime_ipLits (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime (fun a => ipLits c b (f a) (g a) (h a)) := by
  unfold ipLits; fun_prop

@[fun_prop] theorem isPolyTime_outIp {rm : α → List ℕ} (hf : IsPolyTime f) (hr : IsPolyTime rm)
    (hg : IsPolyTime g) : IsPolyTime (fun a => outIp c b (f a) (rm a) (g a)) := by
  unfold outIp; fun_prop

@[fun_prop] theorem isPolyTime_outCell (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h)
    (hb : IsPolyTime bb) : IsPolyTime (fun a => outCell c b (f a) (g a) (h a) (bb a)) := by
  unfold outCell; fun_prop
@[fun_prop] theorem isPolyTime_outOw (hf : IsPolyTime f) : IsPolyTime (fun a => outOw c b (f a)) :=
    by
  unfold outOw; fun_prop
@[fun_prop] theorem isPolyTime_outOv (hf : IsPolyTime f) : IsPolyTime (fun a => outOv c b (f a)) :=
    by
  unfold outOv; fun_prop

@[fun_prop] theorem isPolyTime_lvlBase (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => lvlBase (f a) (g a)) := by unfold lvlBase; fun_prop

@[fun_prop] theorem isPolyTime_muxClauses {r q : α → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hr : IsPolyTime r) (hq : IsPolyTime q) :
    IsPolyTime (fun a => muxClauses (f a) (g a) (r a) (q a)) := by unfold muxClauses; fun_prop

end Pieces

/-! ### The formula -/

-- The clauses of the input-symbol wires.
def wInS (n : ℕ) (x : List Bool) (rm : List ℕ) : CNF := obs.flatMap fun a => clInS c b n x rm a

-- The clauses of the table-entry wires.
noncomputable def wSit (n : ℕ) : CNF :=
  (List.finRange c.table.length).flatMap fun t => clSit c b n t

-- The clauses of the signal wires.
def wSig (n : ℕ) : CNF := (allSig k).flatMap fun s => clSig c b n s

-- The clauses of the keep and head-cell wires.
def wKeepHc (n : ℕ) : CNF :=
  ((List.finRange k).flatMap fun i : Fin k => clKeep c b n i false ++ clKeep c b n i true) ++
    (List.finRange k).flatMap fun i : Fin k => clHc c b n i false ++ clHc c b n i true

-- The clauses of the input-head move wires.
def wA (n : ℕ) (rm : List ℕ) : CNF :=
  (rm.flatMap fun p => clAL c b n p) ++
    ((rm.flatMap fun p => clAR c b n p) ++ rm.flatMap fun p => clAS c b n p)

-- The clauses of the moved-cell wires.
def wCells (n : ℕ) (rD : List ℕ) : CNF :=
  ((List.finRange k).flatMap fun i : Fin k =>
      rD.flatMap fun u => clCL c b n i u false ++ clCL c b n i u true) ++
    (((List.finRange k).flatMap fun i : Fin k =>
      rD.flatMap fun u => clCR c b n i u false ++ clCR c b n i u true) ++
    (List.finRange k).flatMap fun i : Fin k =>
      rD.flatMap fun u => clCS c b n i u false ++ clCS c b n i u true)

-- The output clauses of the state bits.
def oSt (n : ℕ) : CNF := (List.finRange c.stateBound).flatMap fun q => outSt c b n q

-- The output clauses of the other bits.
def oRest (n : ℕ) (rm rD : List ℕ) : CNF :=
  (rm.flatMap fun p => outIp c b n rm p) ++ ((outOw c b n ++ outOv c b n) ++
    (List.finRange k).flatMap fun i : Fin k =>
      rD.flatMap fun u => outCell c b n i u false ++ outCell c b n i u true)

-- The step formula with natural-number indices: the Tseitin clauses of every internal wire, in
-- the order of `allNm`, then of every output bit, in increasing position.
noncomputable def stepN (n : ℕ) (x : List Bool) (rm rD : List ℕ) : CNF :=
  wInS c b n x rm ++ (wSit c b n ++ (wSig c b n ++ (wKeepHc c b n ++ (wA c b n rm ++
    (wCells c b n rD ++ ((clOK c b n ++ clON c b n) ++ (oSt c b n ++ oRest c b n rm rD)))))))

-- The clauses of the levels with natural-number indices.
def lvlN (n : ℕ) (rW rI : List ℕ) : CNF :=
  rI.flatMap fun r => rW.flatMap fun j =>
    muxClauses (lvlBase (WN c b n) r + WN c b n + 1 + j) (lvlBase (WN c b n) r + WN c b n)
      (lvlBase (WN c b n) r + j)
      (cond (decide (r = 0)) j (lvlBase (WN c b n) (r - 1) + WN c b n + 1 + j)) ++
    muxClauses (lvlBase (WN c b n) r + 2 * WN c b n + 1 + j) (lvlBase (WN c b n) r + WN c b n)
      (cond (decide (r = 0)) (WN c b n + j) (lvlBase (WN c b n) (r - 1) + 2 * WN c b n + 1 + j))
      (lvlBase (WN c b n) r + j)

-- The initial clauses: the block of the initial configuration, whose true bits are state $0$
-- (position $0$) and input head $1$ (position $N + 1$).
def initN (rW : List ℕ) : CNF :=
  rW.map fun j => [(j, decide (j = 0) || decide (j = c.stateBound + 1))]

-- The matrix of the reduction with natural-number indices.
noncomputable def matrixN (n : ℕ) (x : List Bool) (rm rD rW rI : List ℕ) : CNF :=
  (initN c rW ++ [[(WN c b n + (c.stateBound + mN n + 1), true)]]) ++
    (lvlN c b n rW rI ++ stepN c b n x rm rD)

-- The prefix of the reduction with natural-number indices.
def prefixN (n : ℕ) (rW r2W rI rG : List ℕ) : List (Bool × ℕ) :=
  r2W.map (fun v => (true, v)) ++
    ((rI.flatMap fun r => rW.map (fun v => (true, lvlBase (WN c b n) r + v)) ++
      (false, lvlBase (WN c b n) r + WN c b n) ::
        r2W.map (fun v => (true, lvlBase (WN c b n) r + WN c b n + 1 + v))) ++
      rG.map fun v => (true, auxN c b n + v))

/-- **The reduction with natural-number indices.** For $x$ of length $n$, writing $[0, a)$ for
`List.range a`: $\mathrm{reduceN}(x) = (\mathrm{prefixN}(n, [0, W), [0, 2W), [0, I), [0, G)),
\mathrm{matrixN}(n, x, [0, m), [0, D), [0, W), [0, I)))$. -/
noncomputable def reduceN (x : List Bool) : List (Bool × ℕ) × CNF :=
  (prefixN c b x.length (List.range (WN c b x.length)) (List.range (2 * WN c b x.length))
      (List.range (b.levels x.length)) (List.range (GN c b x.length)),
    matrixN c b x.length x (List.range (mN x.length)) (List.range (DN b x.length))
      (List.range (WN c b x.length)) (List.range (b.levels x.length)))

section Step

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α] {f : α → ℕ}
  {xs : α → List Bool}
  {rm rD : α → List ℕ}

@[fun_prop] theorem isPolyTime_wInS (hf : IsPolyTime f) (hx : IsPolyTime xs) (hm : IsPolyTime rm) :
    IsPolyTime (fun a => wInS c b (f a) (xs a) (rm a)) := by
  have h1 := isPolyTime_flatMap_const obs (h := fun o a => clInS c b (f a) (xs a) (rm a) o)
    (fun o _ => isPolyTime_congr (isPolyTime_fun_comp (g := fun a => (f a, xs a, rm a))
      (isPolyTime_clInS c b o) (isPolyTime_fun_pair hf (isPolyTime_fun_pair hx hm))) (fun a => rfl))
  unfold wInS
  exact h1

@[fun_prop] theorem isPolyTime_wSit (hf : IsPolyTime f) : IsPolyTime (fun a => wSit c b (f a)) := by
  have h := isPolyTime_flatMap_const (List.finRange c.table.length)
    (h := fun t a => clSit c b (f a) t) (fun t _ => isPolyTime_fun_comp (isPolyTime_clSit c b t) hf)
  unfold wSit
  exact h

@[fun_prop] theorem isPolyTime_wSig (hf : IsPolyTime f) : IsPolyTime (fun a => wSig c b (f a)) := by
  have h := isPolyTime_flatMap_const (allSig k)
    (h := fun s a => clSig c b (f a) s) (fun s _ => isPolyTime_fun_comp (isPolyTime_clSig c b s) hf)
  unfold wSig
  exact h

@[fun_prop] theorem isPolyTime_wKeepHc (hf : IsPolyTime f) : IsPolyTime (fun a => wKeepHc c b (f a))
    := by
  have h4 := isPolyTime_flatMap_const (List.finRange k)
    (h := fun (i : Fin k) a => clKeep c b (f a) i false ++ clKeep c b (f a) i true)
    (fun i _ => by fun_prop)
  have h5 := isPolyTime_flatMap_const (List.finRange k)
    (h := fun (i : Fin k) a => clHc c b (f a) i false ++ clHc c b (f a) i true)
    (fun i _ => isPolyTime_fun_append (isPolyTime_fun_comp (isPolyTime_clHc c b i false) hf)
      (isPolyTime_fun_comp (isPolyTime_clHc c b i true) hf))
  unfold wKeepHc
  exact isPolyTime_fun_append h4 h5

@[fun_prop] theorem isPolyTime_wA (hf : IsPolyTime f) (hm : IsPolyTime rm) :
    IsPolyTime (fun a => wA c b (f a) (rm a)) := by
  unfold wA; fun_prop

@[fun_prop] theorem isPolyTime_wCells (hf : IsPolyTime f) (hD : IsPolyTime rD) :
    IsPolyTime (fun a => wCells c b (f a) (rD a)) := by
  have h6 := isPolyTime_flatMap_const (List.finRange k)
    (h := fun (i : Fin k) a =>
      (rD a).flatMap fun u => clCL c b (f a) i u false ++ clCL c b (f a) i u true)
    (fun i _ => by fun_prop)
  have h7 := isPolyTime_flatMap_const (List.finRange k)
    (h := fun (i : Fin k) a =>
      (rD a).flatMap fun u => clCR c b (f a) i u false ++ clCR c b (f a) i u true)
    (fun i _ => by fun_prop)
  have h8 := isPolyTime_flatMap_const (List.finRange k)
    (h := fun (i : Fin k) a =>
      (rD a).flatMap fun u => clCS c b (f a) i u false ++ clCS c b (f a) i u true)
    (fun i _ => by fun_prop)
  unfold wCells
  exact isPolyTime_fun_append h6 (isPolyTime_fun_append h7 h8)

@[fun_prop] theorem isPolyTime_oSt (hf : IsPolyTime f) : IsPolyTime (fun a => oSt c b (f a)) := by
  have h := isPolyTime_flatMap_const (List.finRange c.stateBound)
    (h := fun q a => outSt c b (f a) q) (fun q _ => isPolyTime_fun_comp (isPolyTime_outSt c b q) hf)
  unfold oSt
  exact h

@[fun_prop] theorem isPolyTime_oRest (hf : IsPolyTime f) (hm : IsPolyTime rm) (hD : IsPolyTime rD) :
    IsPolyTime (fun a => oRest c b (f a) (rm a) (rD a)) := by
  have h10 := isPolyTime_flatMap_const (List.finRange k)
    (h := fun (i : Fin k) a =>
      (rD a).flatMap fun u => outCell c b (f a) i u false ++ outCell c b (f a) i u true)
    (fun i _ => by fun_prop)
  have h11 : IsPolyTime (fun a => (rm a).flatMap fun p => outIp c b (f a) (rm a) p) := by fun_prop
  have h12 : IsPolyTime (fun a => outOw c b (f a) ++ outOv c b (f a)) := by fun_prop
  unfold oRest
  exact isPolyTime_fun_append h11 (isPolyTime_fun_append h12 h10)

@[fun_prop] theorem isPolyTime_stepN' (hf : IsPolyTime f) (hx : IsPolyTime xs) (hm : IsPolyTime rm)
    (hD : IsPolyTime rD) : IsPolyTime (fun a => stepN c b (f a) (xs a) (rm a) (rD a)) := by
  unfold stepN; fun_prop

end Step

theorem isPolyTime_matrixN :
    IsPolyTime (fun e : ℕ × List Bool × List ℕ × List ℕ × List ℕ × List ℕ =>
    matrixN c b e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2) := by
  unfold matrixN initN lvlN
  fun_prop

theorem isPolyTime_prefixN : IsPolyTime (fun e : ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
    prefixN c b e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) := by
  unfold prefixN
  fun_prop

end Cslib.Complexity.TQBF.Machine.Explicit
