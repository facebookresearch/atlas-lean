/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.BlumShubSmale
public import Mathlib.Logic.Equiv.List

/-!
# Oracle machines and halting problems for Blum-Shub-Smale machines

On top of the execution model `BSS.Machine`, this module defines BSS-decidable and
BSS-semidecidable sets of real vectors, BSS-computable total functions and BSS many-one
reducibility, oracle BSS machines, which may in addition ask whether a vector lies in a fixed
oracle set, the BSS halting problem of constant-free machines and its iterates through oracles.

## Main definitions

* `BSS.IsDecidable`, `BSS.IsSemidecidable`, `BSS.IsComputable`, `BSS.ManyOneReducible`.
* `BSS.OracleInstruction`, `BSS.OracleMachine` and its execution `BSS.OracleMachine.step`,
  `BSS.OracleMachine.runFrom`, `BSS.OracleMachine.Computes`, `BSS.OracleMachine.haltingDomain`;
  `BSS.IsSemidecidableWith`.
* `BSS.Machine.programCode`, `BSS.OracleMachine.programCode`: codes of constant-free machines.
* `BSS.haltingProblem`, `BSS.haltingProblemWith`, `BSS.iteratedHaltingProblem`.

## Conventions

* Real vectors are lists of reals, as inputs and outputs of `BSS.Machine`.
* A constant-free machine is one with no real constants, `BSS.Machine k 0`.
* A pair of a code and a vector is the vector whose first entry is the code, a natural number,
  followed by the entries of the vector.
* A decision is reported by the output `[1]` for members and `[0]` for non-members.
* An oracle query asks whether the initial segment of the real tape, of the length held in an
  index register, lies in the oracle set, and branches on the answer.

Related: `BSS.Machine.haltingDomain`, `BSS.Machine.Computes`.

## References

* [T. Gärtner and M. Ziegler, *Real analytic machines and degrees*][gartnerZieglerRealAnalyticV3]
  (not read; unverified)
-/

public section

namespace BSS

variable {k c : ℕ}

/-- **BSS-decidable sets.** A set $S$ of real vectors, finite sequences of real numbers, is
BSS-decidable if some BSS machine halts on every input $\vec x$ with the output $(1)$ when
$\vec x \in S$ and with the output $(0)$ when $\vec x \notin S$. Reading the report of the machine
as these two outputs is introduced here.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
def IsDecidable (S : Set (List ℝ)) : Prop :=
  ∃ (k c : ℕ) (m : Machine k c), ∀ x, (x ∈ S → m.Computes x [1]) ∧ (x ∉ S → m.Computes x [0])

/-- **BSS-semidecidable sets.** A set $S$ of real vectors is BSS-semidecidable if some BSS machine
halts exactly on the inputs in $S$: it returns an output on every input in $S$, and on every other
input it runs forever or gets stuck.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
def IsSemidecidable (S : Set (List ℝ)) : Prop :=
  ∃ (k c : ℕ) (m : Machine k c), m.haltingDomain = S

/-- **BSS-computable total functions.** A function $f$ from real vectors to real vectors is
BSS-computable if some BSS machine halts on every input $\vec x$ with the output $f(\vec x)$.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
def IsComputable (f : List ℝ → List ℝ) : Prop :=
  ∃ (k c : ℕ) (m : Machine k c), ∀ x, m.Computes x (f x)

/-- **BSS many-one reducibility.** A set $S$ of real vectors is BSS many-one reducible to a set $T$
of real vectors, written $S \preceq T$, if $S = f^{-1}(T)$ for some function $f$ from real vectors
to real vectors computed by a BSS machine that halts on every input with the output $f(\vec x)$.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
def ManyOneReducible (S T : Set (List ℝ)) : Prop :=
  ∃ f, IsComputable f ∧ S = f ⁻¹' T

/-- **BSS-decidable sets unfolded.** A set $S$ of real vectors is BSS-decidable exactly when some
BSS machine halts on every input $\vec x$ with the output $(1)$ when $\vec x \in S$ and with the
output $(0)$ when $\vec x \notin S$.

Source: derived here. -/
theorem isDecidable_iff (S : Set (List ℝ)) :
    IsDecidable S ↔
      ∃ (k c : ℕ) (m : Machine k c), ∀ x, (x ∈ S → m.Computes x [1]) ∧ (x ∉ S → m.Computes x [0]) :=
  Iff.rfl

/-- **BSS-semidecidable sets unfolded.** A set $S$ of real vectors is BSS-semidecidable exactly
when it is the set of inputs on which some BSS machine returns an output.

Source: derived here. -/
theorem isSemidecidable_iff (S : Set (List ℝ)) :
    IsSemidecidable S ↔ ∃ (k c : ℕ) (m : Machine k c), m.haltingDomain = S :=
  Iff.rfl

/-- **BSS-computable functions unfolded.** A function $f$ from real vectors to real vectors is
BSS-computable exactly when some BSS machine halts on every input $\vec x$ with the output
$f(\vec x)$.

Source: derived here. -/
theorem isComputable_iff (f : List ℝ → List ℝ) :
    IsComputable f ↔ ∃ (k c : ℕ) (m : Machine k c), ∀ x, m.Computes x (f x) :=
  Iff.rfl

/-- **BSS many-one reducibility unfolded.** A set $S$ of real vectors is BSS many-one reducible to
a set $T$ of real vectors exactly when $S = f^{-1}(T)$ for some BSS-computable function $f$, one
that some BSS machine computes on every input.

Source: derived here. -/
theorem manyOneReducible_iff (S T : Set (List ℝ)) :
    ManyOneReducible S T ↔ ∃ f, IsComputable f ∧ S = f ⁻¹' T :=
  Iff.rfl

/-- **Instructions of an oracle BSS machine.** With $k + 1$ index registers and $c$ real
constants, an instruction of an oracle BSS machine is an instruction of a BSS machine or an
oracle query: given an index register holding a length $n$ and two instruction numbers, the
query asks whether the vector of the first $n$ real registers lies in the oracle set, and
continues at the first instruction number if it does and at the second otherwise.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
inductive OracleInstruction (k c : ℕ) where
  /-- An instruction of a BSS machine. -/
  | base (instruction : Instruction k c)
  /-- The query whether the first `length` real registers form a vector of the oracle set. -/
  | query (length : Fin (k + 1)) (yes no : ℕ)

/-- **Oracle BSS machines.** With $k + 1$ index registers and $c$ real constants, an oracle BSS
machine is a finite program of instructions of an oracle BSS machine, each an instruction of a
BSS machine or an oracle query, together with its $c$ real constants. It runs as a BSS machine,
and an oracle query asks whether a vector lies in a fixed oracle set.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
structure OracleMachine (k c : ℕ) where
  /-- The program. -/
  code : List (OracleInstruction k c)
  /-- The real constants. -/
  constants : Fin c → ℝ

/-- The plain instruction run in place of an oracle instruction at a step that is not a query:
the instruction itself, and a jump to instruction zero for a query, which the oracle step never
runs. This replacement is introduced here. -/
private def OracleInstruction.toInstruction : OracleInstruction k c → Instruction k c
  | .base instruction => instruction
  | .query _ _ _ => .jump 0

namespace OracleMachine

/-- **One step of an oracle BSS machine.** For an oracle set $O$ of real vectors and an oracle
BSS machine in a configuration whose instruction is an oracle query, with its length register
holding $n$: if $n \ge 0$, the machine continues at the first instruction number of the query when
the vector of its first $n$ real registers lies in $O$, and at the second otherwise, with the
registers unchanged; if $n < 0$, it gets stuck. At any other instruction, and when the program
counter is outside the program, it takes the step of a BSS machine.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
noncomputable def step (O : Set (List ℝ)) (m : OracleMachine k c) (s : Configuration k) :
    Result k := by
  classical
  exact match m.code[s.pc]? with
  | some (.query length yes no) =>
    match s.index length with
    | .ofNat n => .running { s with pc := if (List.range n).map s.tape ∈ O then yes else no }
    | .negSucc _ => .stuck
  | _ => (Machine.mk (m.code.map OracleInstruction.toInstruction) m.constants).step s

/-- **Runs of an oracle BSS machine.** For an oracle set $O$ of real vectors, an oracle BSS machine
started in a configuration and given a fuel $n$ executes at most $n$ steps, each a step of the
oracle machine for the oracle set $O$, stopping at the first halt or the first step that gets
stuck; with fuel $0$ it is still running in the configuration it started in.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
noncomputable def runFrom (O : Set (List ℝ)) (m : OracleMachine k c) (s : Configuration k)
    (fuel : ℕ) : Result k :=
  match fuel with
  | 0 => .running s
  | n + 1 =>
    match m.step O s with
    | .running next => m.runFrom O next n
    | .halted output => .halted output
    | .stuck => .stuck

/-- **Outputs of an oracle BSS machine.** For an oracle set $O$ of real vectors, an oracle BSS
machine computes the output $\vec y$ on the input $\vec x$ if, started with $\vec x$ on its real
tape and the length of $\vec x$ in index register zero, it halts with the output $\vec y$ after
finitely many steps of the oracle machine for the oracle set $O$.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
def Computes (O : Set (List ℝ)) (m : OracleMachine k c) (input output : List ℝ) : Prop :=
  ∃ fuel, m.runFrom O (Configuration.init input) fuel = .halted output

/-- **Halting domain of an oracle BSS machine.** For an oracle set $O$ of real vectors, the halting
domain of an oracle BSS machine is the set of inputs on which it returns an output, running with
the oracle set $O$; an input on which it gets stuck or runs forever is not in it.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
def haltingDomain (O : Set (List ℝ)) (m : OracleMachine k c) : Set (List ℝ) :=
  {input | ∃ output, m.Computes O input output}

variable {O : Set (List ℝ)} {m : OracleMachine k c} {s : Configuration k}

/-- **A query step whose vector lies in the oracle set.** For an oracle set $O$ of real vectors,
if the instruction of an oracle BSS machine at the current program counter is an oracle query
whose length register holds $n \ge 0$, and the vector of the first $n$ real registers lies in $O$,
then the step continues at the first instruction number of the query with the registers unchanged.

Source: derived here. -/
theorem step_query_of_mem {length : Fin (k + 1)} {yes no n : ℕ}
    (h : m.code[s.pc]? = some (.query length yes no)) (hn : s.index length = n)
    (hv : (List.range n).map s.tape ∈ O) : m.step O s = .running { s with pc := yes } := by
  unfold step
  simp [h, hn, hv]

/-- **A query step whose vector is not in the oracle set.** For an oracle set $O$ of real vectors,
if the instruction of an oracle BSS machine at the current program counter is an oracle query
whose length register holds $n \ge 0$, and the vector of the first $n$ real registers is not in
$O$, then the step continues at the second instruction number of the query with the registers
unchanged.

Source: derived here. -/
theorem step_query_of_not_mem {length : Fin (k + 1)} {yes no n : ℕ}
    (h : m.code[s.pc]? = some (.query length yes no)) (hn : s.index length = n)
    (hv : (List.range n).map s.tape ∉ O) : m.step O s = .running { s with pc := no } := by
  unfold step
  simp [h, hn, hv]

/-- **A query step with a negative length.** For an oracle set $O$ of real vectors, if the
instruction of an oracle BSS machine at the current program counter is an oracle query whose
length register holds a negative integer, then the step gets stuck.

Source: derived here. -/
theorem step_query_of_neg {length : Fin (k + 1)} {yes no : ℕ}
    (h : m.code[s.pc]? = some (.query length yes no)) (hn : s.index length < 0) :
    m.step O s = .stuck := by
  unfold step
  obtain ⟨j, hj⟩ := Int.exists_eq_neg_ofNat (le_of_lt hn)
  rcases j with _ | j
  · simp at hj; omega
  · simp only [h]
    rw [hj]
    rfl

/-- **A step at an instruction of a BSS machine.** For an oracle set $O$ of real vectors, if the
instruction of an oracle BSS machine at the current program counter is an instruction $i$ of a BSS
machine, then its step is the step of every BSS machine with the same real constants whose
instruction at that program counter is $i$.

Source: derived here. -/
theorem step_base {i : Instruction k c} (h : m.code[s.pc]? = some (.base i)) (p : Machine k c)
    (hp : p.code[s.pc]? = some i) (hc : p.constants = m.constants) : m.step O s = p.step s := by
  have hmap : (m.code.map OracleInstruction.toInstruction)[s.pc]? = some i := by
    simp [h, OracleInstruction.toInstruction]
  unfold step
  simp only [h]
  unfold Machine.step
  simp only [hmap, hp, hc]

/-- **A step outside the program.** For an oracle set $O$ of real vectors, if the program counter
of an oracle BSS machine is outside its program, then the step gets stuck.

Source: derived here. -/
theorem step_of_none (h : m.code[s.pc]? = none) : m.step O s = .stuck := by
  have hmap : (m.code.map OracleInstruction.toInstruction)[s.pc]? = none := by simp [h]
  unfold step
  simp only [h]
  unfold Machine.step
  simp only [hmap]

/-- **Runs with fuel zero.** For an oracle set $O$ of real vectors, an oracle BSS machine run from
a configuration with fuel $0$ is still running in that configuration.

Source: derived here. -/
theorem runFrom_zero : m.runFrom O s 0 = .running s := by
  unfold runFrom
  rfl

/-- **Runs with positive fuel.** For an oracle set $O$ of real vectors, an oracle BSS machine run
from a configuration with fuel $n + 1$ takes one step: if the step continues in a configuration,
the run continues from it with fuel $n$; if the step halts with an output, the run halts with that
output; and if the step gets stuck, so does the run.

Source: derived here. -/
theorem runFrom_succ (n : ℕ) :
    m.runFrom O s (n + 1) =
      match m.step O s with
      | .running next => m.runFrom O next n
      | .halted output => .halted output
      | .stuck => .stuck := by
  conv_lhs => unfold runFrom
  rfl

/-- **Outputs of an oracle machine unfolded.** For an oracle set $O$ of real vectors, an oracle BSS
machine computes the output $\vec y$ on the input $\vec x$ exactly when, for some fuel, its run
from the initial configuration of $\vec x$ halts with the output $\vec y$.

Source: derived here. -/
theorem computes_iff {input output : List ℝ} :
    m.Computes O input output ↔
      ∃ fuel, m.runFrom O (Configuration.init input) fuel = .halted output :=
  Iff.rfl

/-- **Membership in the halting domain of an oracle machine.** For an oracle set $O$ of real
vectors, an input lies in the halting domain of an oracle BSS machine exactly when the machine,
running with the oracle set $O$, computes some output on it.

Source: derived here. -/
theorem mem_haltingDomain {input : List ℝ} :
    input ∈ m.haltingDomain O ↔ ∃ output, m.Computes O input output :=
  Iff.rfl

end OracleMachine

/-- **Semidecidability relative to an oracle.** For a set $O$ of real vectors, a set $S$ of real
vectors is semidecidable by a BSS machine with oracle $O$ if some oracle BSS machine, whose oracle
queries ask whether a vector lies in $O$, halts exactly on the inputs in $S$.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.4 (BSS
machines and Definition 1.2))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
def IsSemidecidableWith (O S : Set (List ℝ)) : Prop :=
  ∃ (k c : ℕ) (m : OracleMachine k c), m.haltingDomain O = S

/-- **Semidecidability relative to an oracle unfolded.** For sets $O$ and $S$ of real vectors, $S$
is semidecidable by a BSS machine with oracle $O$ exactly when it is the halting domain, for the
oracle set $O$, of some oracle BSS machine.

Source: derived here. -/
theorem isSemidecidableWith_iff (O S : Set (List ℝ)) :
    IsSemidecidableWith O S ↔ ∃ (k c : ℕ) (m : OracleMachine k c), m.haltingDomain O = S :=
  Iff.rfl

namespace OracleInstruction

/-- The number of a register address: `2 * n` for the direct address `n` and `2 * i + 1` for the
address held in index register `i`. This numbering is introduced here. -/
private def addressCode : Address k → ℕ
  | .direct n => 2 * n
  | .indirect i => 2 * i.val + 1

/-- The number of an arithmetic operation. This numbering is introduced here. -/
private def arithmeticCode : Arithmetic → ℕ
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3

/-- The number of a comparison. This numbering is introduced here. -/
private def comparisonCode : Comparison → ℕ
  | .eq => 0
  | .lt => 1

/-- The tag and the numbered fields of an instruction of a constant-free oracle machine. A load
has a real constant to name, so a constant-free machine has none. This numbering is introduced
here. -/
private def fieldsCode : OracleInstruction k 0 → ℕ × List ℕ
  | .base (.load _ constant) => constant.elim0
  | .base (.copy dst src) => (1, [addressCode dst, addressCode src])
  | .base (.arith op dst lhs rhs) =>
    (2, [arithmeticCode op, addressCode dst, addressCode lhs, addressCode rhs])
  | .base (.branch cmp lhs rhs yes no) =>
    (3, [comparisonCode cmp, addressCode lhs, addressCode rhs, yes, no])
  | .base (.clearIndex dst) => (4, [dst.val])
  | .base (.copyIndex dst src) => (5, [dst.val, src.val])
  | .base (.incrementIndex dst) => (6, [dst.val])
  | .base (.decrementIndex dst) => (7, [dst.val])
  | .base (.branchIndex cmp lhs rhs yes no) =>
    (8, [comparisonCode cmp, lhs.val, rhs.val, yes, no])
  | .base (.jump target) => (9, [target])
  | .base (.halt length) => (10, [length.val])
  | .query length yes no => (11, [length.val, yes, no])

private theorem addressCode_inj {a b : Address k} : addressCode a = addressCode b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  cases a <;> cases b <;> simp only [addressCode] at h
  · congr 1; omega
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

private theorem arithmeticCode_inj {a b : Arithmetic} :
    arithmeticCode a = arithmeticCode b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  cases a <;> cases b <;> simp_all [arithmeticCode]

private theorem comparisonCode_inj {a b : Comparison} :
    comparisonCode a = comparisonCode b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  cases a <;> cases b <;> simp_all [comparisonCode]

private theorem fieldsCode_injective : Function.Injective (fieldsCode (k := k)) := by
  intro a b h
  rcases a with a | ⟨l, y, n⟩ <;> rcases b with b | ⟨l', y', n'⟩
  · cases a <;> cases b <;>
      first
      | exact (‹Fin 0›).elim0
      | simp_all [fieldsCode, addressCode_inj, arithmeticCode_inj, comparisonCode_inj, Fin.val_inj]
  · cases a <;> first | exact (‹Fin 0›).elim0 | simp_all [fieldsCode]
  · cases b <;> first | exact (‹Fin 0›).elim0 | simp_all [fieldsCode]
  · simp_all [fieldsCode, Fin.val_inj]

end OracleInstruction

namespace OracleMachine

/-- **Codes of constant-free oracle machines.** A constant-free oracle BSS machine, one with no
real constants and $k + 1$ index registers, is encoded by a natural number, its code, computed
from $k$ and the numbers of its instructions; distinct machines have distinct codes. The
numbering is introduced here.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Example 1.5(a) (the
halting problem of constant-free machines))][gartnerZieglerRealAnalyticV3] (not read; unverified).
-/
def programCode (m : OracleMachine k 0) : ℕ :=
  Encodable.encode (k, m.code.map OracleInstruction.fieldsCode)

/-- **Codes of constant-free oracle machines are injective.** Two constant-free oracle BSS
machines, possibly with different numbers of index registers, with the same code are equal.

Source: derived here. -/
theorem programCode_injective :
    Function.Injective fun m : (Σ k, OracleMachine k 0) ↦ m.2.programCode := by
  rintro ⟨k, ⟨code, constants⟩⟩ ⟨k', ⟨code', constants'⟩⟩ h
  simp only [programCode] at h
  obtain ⟨rfl, hcode⟩ := Prod.mk.inj (Encodable.encode_injective h)
  have hc : code = code' :=
    (List.map_injective_iff.mpr OracleInstruction.fieldsCode_injective) hcode
  subst hc
  have hk : constants = constants' := funext fun i ↦ i.elim0
  subst hk
  rfl

end OracleMachine

namespace Machine

/-- **Codes of constant-free BSS machines.** A constant-free BSS machine, one with no real
constants and $k + 1$ index registers, is encoded by a natural number, its code: the code of the
oracle machine with the same instructions and no oracle query. Distinct machines have distinct
codes. The numbering is introduced here.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Example 1.5(a) (the
halting problem of constant-free machines))][gartnerZieglerRealAnalyticV3] (not read; unverified).
-/
def programCode (m : Machine k 0) : ℕ :=
  (OracleMachine.mk (m.code.map .base) m.constants).programCode

/-- **Codes of constant-free BSS machines unfolded.** The code of a constant-free BSS machine, one
with no real constants and $k + 1$ index registers, is the code of the constant-free oracle BSS
machine with the same instructions, each as an instruction of the oracle machine, and no oracle
query.

Source: derived here. -/
theorem programCode_eq (m : Machine k 0) :
    m.programCode = (OracleMachine.mk (m.code.map .base) m.constants).programCode := by
  unfold programCode
  rfl

/-- **Codes of constant-free BSS machines are injective.** Two constant-free BSS machines,
possibly with different numbers of index registers, with the same code are equal.

Source: derived here. -/
theorem programCode_injective :
    Function.Injective fun m : (Σ k, Machine k 0) ↦ m.2.programCode := by
  rintro ⟨k, ⟨code, constants⟩⟩ ⟨k', ⟨code', constants'⟩⟩ h
  have h' := OracleMachine.programCode_injective (a₁ := ⟨k, ⟨code.map .base, constants⟩⟩)
    (a₂ := ⟨k', ⟨code'.map .base, constants'⟩⟩) h
  obtain ⟨rfl, h''⟩ := Sigma.mk.inj h'
  have hcode : code.map OracleInstruction.base = code'.map OracleInstruction.base := by
    have := congrArg OracleMachine.code (eq_of_heq h'')
    simpa using this
  have hc : code = code' :=
    (List.map_injective_iff.mpr fun _ _ h ↦ OracleInstruction.base.inj h) hcode
  subst hc
  have hk : constants = constants' := funext fun i ↦ i.elim0
  subst hk
  rfl

end Machine

/-- **The BSS halting problem.** The BSS halting problem $\mathbb{H}$ is the set of real vectors
$(\langle \mathcal{M} \rangle, \vec x)$, the code $\langle \mathcal{M} \rangle$ of a constant-free
BSS machine $\mathcal{M}$, a natural number, followed by the entries of an input $\vec x$ on which
$\mathcal{M}$ halts. A constant-free machine has no real constants; real constants can be passed as
part of the input.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Example 1.5(a) (the
halting problem of constant-free machines))][gartnerZieglerRealAnalyticV3] (not read; unverified).
-/
def haltingProblem : Set (List ℝ) :=
  {v | ∃ (k : ℕ) (m : Machine k 0) (x : List ℝ), x ∈ m.haltingDomain ∧
    v = (m.programCode : ℝ) :: x}

/-- **The halting problem relative to an oracle.** For a set $O$ of real vectors, the halting
problem $\mathbb{H}^O$ relative to $O$ is the set of real vectors $(\langle \mathcal{M} \rangle,
\vec x)$, the code $\langle \mathcal{M} \rangle$ of a constant-free oracle BSS machine
$\mathcal{M}$, a natural number, followed by the entries of an input $\vec x$ on which
$\mathcal{M}$ halts when its oracle queries ask whether a vector lies in $O$.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.5 (the
arithmetical hierarchy for BSS machines, Fact 1.3, with the iterated halting
problem))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
def haltingProblemWith (O : Set (List ℝ)) : Set (List ℝ) :=
  {v | ∃ (k : ℕ) (m : OracleMachine k 0) (x : List ℝ), x ∈ m.haltingDomain O ∧
    v = (m.programCode : ℝ) :: x}

/-- **The iterated BSS halting problems.** The iterated BSS halting problems are $\mathbb{H}$, the
BSS halting problem of constant-free machines, then $\mathbb{H}^{\mathbb{H}}$, the halting problem
of constant-free oracle BSS machines whose oracle queries ask about $\mathbb{H}$, then
$\mathbb{H}^{\mathbb{H}^{\mathbb{H}}}$ with the oracle $\mathbb{H}^{\mathbb{H}}$, and so on: the
iterate number $n + 1$ is the halting problem relative to the iterate number $n$.

Source: as defined on the repository page [Blum-Shub-Smale machines and their halting problems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md),
which credits [T. Gärtner and M. Ziegler, *Real analytic machines and degrees* (Section 1.5 (the
arithmetical hierarchy for BSS machines, Fact 1.3, with the iterated halting
problem))][gartnerZieglerRealAnalyticV3] (not read; unverified). -/
def iteratedHaltingProblem : ℕ → Set (List ℝ)
  | 0 => haltingProblem
  | n + 1 => haltingProblemWith (iteratedHaltingProblem n)

/-- **Membership in the BSS halting problem.** A real vector lies in the BSS halting problem
$\mathbb{H}$ exactly when it is $(\langle \mathcal{M} \rangle, \vec x)$, the code of a constant-free
BSS machine $\mathcal{M}$ followed by the entries of an input $\vec x$ on which $\mathcal{M}$
halts.

Source: derived here. -/
theorem mem_haltingProblem {v : List ℝ} :
    v ∈ haltingProblem ↔
      ∃ (k : ℕ) (m : Machine k 0) (x : List ℝ), x ∈ m.haltingDomain ∧
        v = (m.programCode : ℝ) :: x :=
  Iff.rfl

/-- **Membership in the halting problem relative to an oracle.** For a set $O$ of real vectors, a
real vector lies in the halting problem $\mathbb{H}^O$ exactly when it is
$(\langle \mathcal{M} \rangle, \vec x)$, the code of a constant-free oracle BSS machine
$\mathcal{M}$ followed by the entries of an input $\vec x$ on which $\mathcal{M}$ halts with oracle
$O$.

Source: derived here. -/
theorem mem_haltingProblemWith {O : Set (List ℝ)} {v : List ℝ} :
    v ∈ haltingProblemWith O ↔
      ∃ (k : ℕ) (m : OracleMachine k 0) (x : List ℝ), x ∈ m.haltingDomain O ∧
        v = (m.programCode : ℝ) :: x :=
  Iff.rfl

/-- **The first iterated halting problem.** The iterate number $0$ of the BSS halting problems is
the BSS halting problem $\mathbb{H}$ of constant-free machines.

Source: derived here. -/
theorem iteratedHaltingProblem_zero : iteratedHaltingProblem 0 = haltingProblem := by
  unfold iteratedHaltingProblem
  rfl

/-- **The next iterated halting problem.** For a natural number $n$, the iterate number $n + 1$ of
the BSS halting problems is the halting problem relative to the oracle given by the iterate number
$n$.

Source: derived here. -/
theorem iteratedHaltingProblem_succ (n : ℕ) :
    iteratedHaltingProblem (n + 1) = haltingProblemWith (iteratedHaltingProblem n) := by
  conv_lhs => unfold iteratedHaltingProblem

end BSS
