/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.StepCircuitCorrect
public import CSLibExt.Complexity.TQBF.Reachability
public import CSLibExt.Computability.Machines.Turing.MultiTape.CodeCompleteness
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace

/-!
# The reduction from a polynomial-space decider to TQBF

For a code `c` deciding a language `L` in space `c₁ n^d + c₂` and time `A 2^(n^D) + B`
(`Bounds`), `reduce c b x` is the canonical encoding of the Stockmeyer-Meyer reachability formula
(`CSLibExt.Complexity.TQBF.Reachability`) for the step circuit of `c` on `x`
(`CSLibExt.Complexity.TQBF.StepCircuit`), with window radius `2 (c₁ |x|^d + c₂)`,
`|x|^D + A + B + 1` levels, the block of the initial configuration as start and "the output starts
with true" as acceptance. `tqbfDec_reduce` proves `tqbfDec (reduce c b x) = indicator L x`:

* every configuration of the run is valid (`valid_iterate`): states lie in the code's state set,
  and by CSLib's space bound the head and every nonblank cell lie within distance `s` of the
  origin, so every nonblank cell is within `2 s` of the head;
* the step circuit therefore iterates the evaluator (`iterate_out_encF`), and after
  `2^I ≥ A 2^(n^D) + B` steps the run has halted with output `[indicator L x]`.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Machine

open Cslib.Turing.MultiTapeTM Cslib.Complexity.TQBF.Reach _root_.Turing
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete Cslib.Logic.LegacyPL

/-! ### Lists of all internal wires -/

/-- The optional bits, $[\mathrm{none}, \mathrm{some}\ \mathrm{false}, \mathrm{some}\
\mathrm{true}]$. -/
def obs : List (Option Bool) := [none, some false, some true]

private theorem mem_obs (a : Option Bool) : a ∈ obs := by rcases a with _ | _ | _ <;> simp [obs]

/-- The bits, $[\mathrm{false}, \mathrm{true}]$. -/
def bools : List Bool := [false, true]

private theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

/-- **All action signals.** The list of every signal for $k$ work tapes. -/
def allSig (k : ℕ) : List (Sig k) :=
  [.inL, .inR] ++ (List.finRange k).map .tL ++ (List.finRange k).map .tR ++
    (List.finRange k).flatMap (fun i => obs.map (.wr i)) ++ (List.finRange k).map .wrAny ++
    bools.map .out

private theorem mem_allSig {k : ℕ} (s : Sig k) : s ∈ allSig k := by
  cases s <;> simp [allSig, mem_obs, mem_bools]

/-- **All cell wires of one kind.** For a constructor $f$, the wires $f(i, u, b)$ for all tapes
$i$, window cells $u$ and bits $b$. -/
def cellNm {E m k D : ℕ} (f : Fin k → Fin D → Bool → Nm E m k D) : List (Nm E m k D) :=
  (List.finRange k).flatMap fun i => (List.finRange D).flatMap fun u => bools.map (f i u)

private theorem mem_cellNm {E m k D : ℕ} (f : Fin k → Fin D → Bool → Nm E m k D) (i : Fin k)
    (u : Fin D) (b : Bool) : f i u b ∈ cellNm f := by
  simp only [cellNm, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨i, u, b, mem_bools b, rfl⟩

/-- **All internal wires.** The internal wires of the step circuit, grouped by kind:
$\mathrm{inS}(a)$, $\mathrm{sit}(t)$, $\mathrm{sig}(s)$, $\mathrm{keep}(i, b)$, $\mathrm{hc}(i, b)$,
$\mathrm{aL}(p)$, $\mathrm{aR}(p)$, $\mathrm{aS}(p)$, $\mathrm{cL}(i, u, b)$, $\mathrm{cR}(i, u,
b)$,
$\mathrm{cS}(i, u, b)$, $\mathrm{oK}$, $\mathrm{oN}$, each over all its arguments. -/
def allNm (E m k D : ℕ) : List (Nm E m k D) :=
  obs.map .inS ++ (List.finRange E).map .sit ++ (allSig k).map .sig ++
    (List.finRange k).flatMap (fun i => bools.map (.keep i)) ++
    (List.finRange k).flatMap (fun i => bools.map (.hc i)) ++
    (List.finRange m).map .aL ++ (List.finRange m).map .aR ++ (List.finRange m).map .aS ++
    cellNm .cL ++ cellNm .cR ++ cellNm .cS ++ [.oK, .oN]

theorem mem_allNm {E m k D : ℕ} (a : Nm E m k D) : a ∈ allNm E m k D := by
  cases a with
  | inS a => simp [allNm, mem_obs]
  | sit t => simp [allNm]
  | sig s => simp [allNm, mem_allSig]
  | keep i b => simp [allNm, mem_bools]
  | hc i b => simp [allNm, mem_bools]
  | aL p => simp [allNm]
  | aR p => simp [allNm]
  | aS p => simp [allNm]
  | cL i u b => simp only [allNm, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr
      (mem_cellNm _ i u b))))
  | cR i u b => simp only [allNm, List.mem_append]; exact Or.inl (Or.inl (Or.inr
      (mem_cellNm _ i u b)))
  | cS i u b => simp only [allNm, List.mem_append]; exact Or.inl (Or.inr (mem_cellNm _ i u b))
  | oK => simp [allNm]
  | oN => simp [allNm]

/-! ### The step formula -/

namespace Prm

variable (P : Prm) (I : ℕ)

/-- **Location of an internal wire.** Wire $a$ is the variable $\mathrm{auxBase} + \mathrm{code}(a)$
of the reachability formula with $I$ levels. -/
def aloc (a : P.Nm') : ℕ := auxBase P.width I + a.code

/-- **The step formula.** The Tseitin encoding of the step circuit, with inputs the current block
and outputs the next block at depth $I$ of the reachability formula, and internal wires at
`aloc`. -/
noncomputable def stepCNF : CNF :=
  P.circ.cnf P.outG (allNm _ _ _ _) (List.finRange P.width) (xLoc P.width I) (P.aloc I) (yLoc
      P.width I)

theorem evalQBF_stepCNF (σ : ℕ → Bool) :
    EvalQBF (exBlock (auxBase P.width I) P.codes) (P.stepCNF I) σ ↔
      (fun j => σ (yLoc P.width I j)) = P.circ.out P.outG (fun j => σ (xLoc P.width I j)) := by
  have hx : ∀ j, xLoc P.width I j < auxBase P.width I := fun j => xLoc_lt P.width I j
  have hy : ∀ j, yLoc P.width I j < auxBase P.width I := fun j => yLoc_lt P.width I j
  rw [exBlock, stepCNF, Circuit.evalQBF_cnf _ _ mem_allNm List.mem_finRange
    (fun a b h => Nm.code_injective (by simpa [aloc] using h))
    (fun a => by
      simp only [List.mem_range'_1, aloc]
      have : a.code < P.codes := a.code_lt
      omega)
    (fun j => by simp only [List.mem_range'_1]; have := hx j; omega)
    (fun j => by simp only [List.mem_range'_1]; have := hy j; omega), funext_iff]
  rfl

private theorem lt_numVars_of_mem_stepCNF {c : CNFClause} (hc : c ∈ P.stepCNF I) {l : ℕ × Bool}
    (hl : l ∈ c) : l.1 < numVars P.width I P.codes := by
  unfold numVars
  rcases P.circ.mem_vars_cnf hc hl with ⟨j, hj⟩ | ⟨a, ha⟩ | ⟨j, hj⟩
  · have := xLoc_lt P.width I j
    simp only [auxBase] at *
    omega
  · have : a.code < P.codes := a.code_lt
    simp only [aloc] at ha
    omega
  · have := yLoc_lt P.width I j
    simp only [auxBase] at *
    omega

end Prm

/-! ### Runs of a space-bounded code -/

variable {k : ℕ} (c : Code k)

private theorem valid_iterate {x : List Bool} {s R : ℕ} (hs : c.toTM.RunsInSpace x s) (hR : 2 * s ≤
    R)
    (t : ℕ) :
    (Prm.mk k c x c.stateBound R).Valid ((Code.Config.step c x)^[t] Code.Config.init) := by
  have hrep := Code.represents_iterate c x t
  let p := _root_.Turing.MultiTapeNTM.ComputationPath.ofDeterministic c.toTM x t
  have hfit := p.storage_fitsIn
  have hlast : p.last = c.toTM.runFrom (c.toTM.initCfg x) t :=
    _root_.Turing.MultiTapeTM.computationPath_last_eq_runFrom p
  have hsp : ∀ i, p.spaceUsedByTape i ≤ s := fun i =>
    (Finset.single_le_sum (f := fun i => p.spaceUsedByTape i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (hs p)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [hrep.state] at hq
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Code.state_runFrom_mem_states c x t hq))
  · rw [hrep.inputPos]
    exact (c.toTM.runFrom (c.toTM.initCfg x) t).inputPos.isLt
  · intro i j hj
    have h := hrep.tapes i (j + (c.toTM.runFrom (c.toTM.initCfg x) t).workTapePos i)
    rw [add_sub_cancel_right] at h
    rw [← h]
    by_contra hne
    have h1 := hfit.cell_le i (j + (c.toTM.runFrom (c.toTM.initCfg x) t).workTapePos i)
      (by rw [hlast]; exact hne)
    have h2 := hfit.pos_le i
    rw [hlast] at h2
    have := hsp i
    have hj' : R < j.natAbs := hj
    change (j + _).natAbs ≤ p.spaceUsedByTape i at h1
    change (_root_.Turing.Cfg.workTapePos _ i).natAbs ≤ p.spaceUsedByTape i at h2
    omega

private theorem output_iterate {x : List Bool} {L : Set (List Bool)} (hd : Decides c.toTM L) {T t :
    ℕ}
    (hT : c.toTM.RunsInTime x T) (ht : T ≤ t) :
    ((Code.Config.step c x)^[t] Code.Config.init).output =
      [_root_.Turing.MultiTapeTM.indicator L x] := by
  rw [(Code.represents_iterate c x t).output,
    _root_.Turing.MultiTapeTM.runFrom_eq_of_halt _ _ ht (halted_runFrom_of_runsInTime hT)]
  exact (computes_iff_output_of_runsInTime hT).1 (hd x)

private theorem iterate_out_encF {x : List Bool} {s R : ℕ} (hs : c.toTM.RunsInSpace x s)
    (hR : 2 * s ≤ R) (t : ℕ) :
    ((Prm.mk k c x c.stateBound R).circ.out (Prm.mk k c x c.stateBound R).outG)^[t]
        ((Prm.mk k c x c.stateBound R).encF Code.Config.init) =
      (Prm.mk k c x c.stateBound R).encF ((Code.Config.step c x)^[t] Code.Config.init) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Prm.out_encF (valid_iterate c hs hR t),
      ← Function.iterate_succ_apply' (Code.Config.step c x)]

/-! ### The reduction -/

/-- **Resource constants.** Constants $c_1, c_2, d$ of a space bound $c_1 n^d + c_2$ and
$A, B, D$ of a time bound $A 2^{n^D} + B$. -/
structure Bounds where
  /-- Space coefficient. -/
  c₁ : ℕ
  /-- Space constant. -/
  c₂ : ℕ
  /-- Space exponent. -/
  d : ℕ
  /-- Time coefficient. -/
  A : ℕ
  /-- Time constant. -/
  B : ℕ
  /-- Time exponent. -/
  D : ℕ

/-- **Space bound.** $c_1 n^d + c_2$. -/
def Bounds.space (b : Bounds) (n : ℕ) : ℕ := b.c₁ * n ^ b.d + b.c₂

/-- **Number of levels.** $n^D + A + B + 1$, so that $2^{\mathrm{levels}} \ge A 2^{n^D} + B$
(`Bounds.time_le`). -/
def Bounds.levels (b : Bounds) (n : ℕ) : ℕ := n ^ b.D + b.A + b.B + 1

theorem Bounds.time_le (b : Bounds) (n : ℕ) : b.A * 2 ^ (n ^ b.D) + b.B ≤ 2 ^ b.levels n := by
  unfold Bounds.levels
  have hA : b.A < 2 ^ b.A := Nat.lt_two_pow_self
  have hB : b.B < 2 ^ b.B := Nat.lt_two_pow_self
  have h1 : b.A * 2 ^ (n ^ b.D) ≤ 2 ^ (n ^ b.D + b.A + b.B) := by
    calc b.A * 2 ^ (n ^ b.D) ≤ 2 ^ b.A * 2 ^ (n ^ b.D) := Nat.mul_le_mul_right _ hA.le
      _ = 2 ^ (n ^ b.D + b.A) := by rw [← pow_add, Nat.add_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : b.B ≤ 2 ^ (n ^ b.D + b.A + b.B) :=
    hB.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_succ]
  omega

/-- **Parameters of the step circuit on an input.** The code $c$, the input $x$, the state bound
of $c$ and the window radius $2(c_1 |x|^d + c_2)$. -/
def prmOf (b : Bounds) (x : List Bool) : Prm := ⟨k, c, x, c.stateBound, 2 * b.space x.length⟩

/-- **The reduction to TQBF.** For a code $c$ and resource constants $b$, the input $x$ is sent to
the canonical encoding of the reachability formula, with $\mathrm{levels}(|x|)$ levels, of the step
circuit of $c$ on $x$ with window radius $2(c_1|x|^d + c_2)$: start block the block of the
initial configuration, acceptance the unit clause "the output starts with true". -/
noncomputable def reduce (b : Bounds) (x : List Bool) : List Bool :=
  MetaMathlibExt.BitstringEncoding.bitEncode
    (qPrefix (prmOf c b x).width (b.levels x.length) (prmOf c b x).codes,
      qMatrix (prmOf c b x).width (b.levels x.length) ((prmOf c b x).encF Code.Config.init)
        [[(((Bit.ov : (prmOf c b x).BlockBit).idx : ℕ), true)]]
        ((prmOf c b x).stepCNF (b.levels x.length)))

private theorem tqbfDec_iff_aux {x : List Bool} {s R : ℕ} (hs : c.toTM.RunsInSpace x s)
    (hR : 2 * s ≤ R) (I : ℕ) :
    tqbfDec (MetaMathlibExt.BitstringEncoding.bitEncode
      (qPrefix (Prm.mk k c x c.stateBound R).width I (Prm.mk k c x c.stateBound R).codes,
        qMatrix (Prm.mk k c x c.stateBound R).width I
          ((Prm.mk k c x c.stateBound R).encF Code.Config.init)
          [[(((Bit.ov : (Prm.mk k c x c.stateBound R).BlockBit).idx : ℕ), true)]]
          ((Prm.mk k c x c.stateBound R).stepCNF I))) = true ↔
      ((Code.Config.step c x)^[2 ^ I] Code.Config.init).output.head? = some true := by
  have hacc : ∀ cl ∈ [[(((Bit.ov : (Prm.mk k c x c.stateBound R).BlockBit).idx : ℕ), true)]],
      ∀ l ∈ cl, l.1 < (Prm.mk k c x c.stateBound R).width := by
    intro cl hcl l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    subst hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    exact (Bit.ov : (Prm.mk k c x c.stateBound R).BlockBit).idx.isLt
  rw [tqbfDec_encode_iff _ _ _ _ _ _ _ hacc
    (fun cl hcl l hl => (Prm.mk k c x c.stateBound R).lt_numVars_of_mem_stepCNF I hcl hl)
    ((Prm.mk k c x c.stateBound R).evalQBF_stepCNF I)]
  simp only [CNF.satisfies_cons, CNF.satisfies_nil, and_true, CNFClause.satisfies_cons,
    CNFClause.satisfies_nil, or_false, CNFLiteral.satisfies_def, blkExt,
    (Bit.ov : (Prm.mk k c x c.stateBound R).BlockBit).idx.isLt, ↓reduceDIte]
  rw [iterate_out_encF c hs hR, Fin.eta, Prm.encF_idx]
  simp [Prm.enc]

/-- **Correctness of the reduction.** If the code $c$ decides $L$, is space bounded by
$c_1 n^d + c_2$ and time bounded by $A 2^{n^D} + B$, then TQBF accepts the reduction of $x$ exactly
when $x \in L$. -/
theorem tqbfDec_reduce {L : Set (List Bool)} (b : Bounds) (hd : Decides c.toTM L)
    (hs : SpaceBoundedBy c.toTM b.space)
    (ht : TimeBoundedBy c.toTM fun n => b.A * 2 ^ (n ^ b.D) + b.B) (x : List Bool) :
    tqbfDec (reduce c b x) = _root_.Turing.MultiTapeTM.indicator L x := by
  have H := tqbfDec_iff_aux c (hs x) (le_refl (2 * b.space x.length)) (b.levels x.length)
  rw [Bool.eq_iff_iff]
  unfold reduce prmOf
  rw [H, output_iterate c hd (ht x) (b.time_le x.length)]
  simp

end Cslib.Complexity.TQBF.Machine
