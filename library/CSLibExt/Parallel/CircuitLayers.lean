/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Depth
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Clocked parallel evaluation and circuit unrolling

The interconnect is an explicitly timed multicast primitive, not an implementation of routing on
an arbitrary topology. Each processor stores one Boolean. Its round directory specifies one gate
and up to two source addresses. No directory entry depends on the data. There is one simultaneous
send, followed by the stipulated transport latency and one local update.
-/

@[expose] public section

namespace Cslib.Circuits.ParallelBits

open Boolean

/-- **Instruction directory for a synchronous bit round.**
Each processor indexed by $V$ is assigned a constant, negation, conjunction or disjunction.
Its fixed list of source addresses has length equal to that gate's arity, at most two. Different
processors can subscribe to the same sender. A directory is prepared before the input is loaded.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text relates NC to efficient parallel computation by assigning processors to circuit nodes
and unrolling parallel time into layers. This fixed-arity De Morgan instruction table is the
representation defined here. -/
structure Row (V : Type) where
  op : Boolean.Op
  port : Fin (Boolean.signature.Arity op) → V

private abbrev Dir (V : Type) := V → Row V
private def update {V} (r : Dir V) (s : V → Bool) (v : V) : Bool :=
  interpretation (r v).op (s ∘ (r v).port)

private inductive Bus (V : Type) where
  | ready (todo : List (Dir V)) (bits : V → Bool)
  | flying (left : ℕ) (r : Dir V) (todo : List (Dir V))
      (messages : (v : V) → Fin (signature.Arity (r v).op) → Bool)

private def tick {V} (lat : ℕ) : Bus V → Bus V
  | .ready [] s => .ready [] s
  | .ready (r :: rs) s => .flying lat r rs (fun v => s ∘ (r v).port)
  | .flying (j+1) r rs mail => .flying j r rs mail
  | .flying 0 r rs mail => .ready rs (fun v => interpretation (r v).op (mail v))

private theorem deliver {V} (lat j : ℕ) (r : Dir V) (rs : List (Dir V)) (mail) :
    (tick lat)^[j+1] (.flying j r rs mail) =
      .ready rs (fun v => interpretation (r v).op (mail v)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih

private theorem timed {V} (lat : ℕ) (rs : List (Dir V)) (s : V → Bool) :
    (tick lat)^[(lat+2)*rs.length] (.ready rs s) =
      .ready [] (rs.foldl (fun a r => update r a) s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons, Nat.mul_succ, Function.iterate_add_apply]
    rw [Function.iterate_succ_apply (tick lat) (lat+1)]
    exact (congrArg _ (deliver ..)).trans (ih _)

/-- **Contents of a processor after a charged multicast schedule.**
Start the processors with bits $s$, run a fixed list of directories, and read processor $v$ after
$(L+2)D$ ticks, where $D$ is the list length. Each round uses one dispatch tick, $L$ transit ticks,
and one local gate tick. Simultaneous delivery to every listed subscriber is the network
assumption; it does not assert this latency for a particular physical interconnect.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text relates NC to efficient parallel computation by assigning processors to circuit nodes
and unrolling parallel time into layers. The source assumes logarithmic message delivery; the
exact $(L+2)D$ tick convention with dispatch and local work is defined here. -/
@[no_expose] def received {V} (L : ℕ) (rs : List (V → Row V)) (s : V → Bool) (v : V) : Bool :=
  match (tick L)^[(L+2)*rs.length] (.ready rs s) with
  | .ready _ out => out v
  | .flying .. => false

private theorem received_eq {V} (L : ℕ) (rs : List (Dir V)) (s : V → Bool) (v) :
    received L rs s v = rs.foldl (fun a r => update r a) s v := by rw [received, timed]

private def directory {n g} (p : Program signature n g) : Dir (Wire n g)
  | .input i => ⟨.and, fun _ => .input i⟩
  | .gate j => ⟨(p.lines j).op, (p.lines j).wires⟩

private def depthRule : Interpretation signature ℕ := fun op ds =>
  (Fin.foldl (signature.Arity op) (fun a i => max a (ds i)) 0) + 1
private theorem depths_eval {n g} (p : Program signature n g) :
    p.eval depthRule (fun _ => 0) = p.depths := by
  induction p with
  | empty => rfl
  | gate p line ih => simp only [Program.eval, Program.depths, ih]; rfl
private theorem line_height {n g} (p : Program signature n g) (j : Fin g) :
    (p.lines j).depth p.wireDepths = p.depths j := by
  have h := p.lines_eval depthRule (fun _ => 0) j
  rw [depths_eval] at h; exact h

private theorem settles {n g} (p : Program signature n g) (x : Fin n → Bool) (t : ℕ) (w : Wire n g)
    (h : p.wireDepths w ≤ t) : (update (directory p))^[t] (Wire.elim x (fun _ => false)) w =
      p.trace interpretation x w := by
  induction t generalizing w with
  | zero => cases w with
    | input i => rfl
    | gate j =>
      change p.depths j ≤ 0 at h; rw [← line_height] at h
      exact False.elim ((p.lines j).depth_pos _ |>.not_ge h)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    cases w with
    | input i => simpa [update, directory, interpretation] using ih (.input i) (by simp)
    | gate j =>
      change p.depths j ≤ t+1 at h; rw [← line_height, Line.depth_le_add_one_iff] at h
      change interpretation (p.lines j).op _ = p.eval interpretation x j
      rw [← p.lines_eval interpretation x j]
      exact congrArg _ (funext fun a => ih ((p.lines j).wires a) (h a))

private theorem repeat_eq {V} (t : ℕ) (r : Dir V) (s : V → Bool) :
    (List.replicate t r).foldl (fun a d => update d a) s = (update r)^[t] s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

/-- **Parallel evaluation of an acyclic bounded-fan-in circuit.**
For a De Morgan circuit with $n$ input wires, $g$ internal gates and output depth $D$, configure
$n+g$ one-bit processors, one per input or gate. Input processors retain their bits; the others
start at zero. The compiled list has exactly $D$ rounds. With simultaneous multicast latency
$L=\lceil\log_2(n+g)\rceil$ every output agrees after $(L+2)D$ ticks for every input. Preparation
of the directories is outside the per-input clock; no uniformity of a circuit family is assumed.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text relates NC to efficient parallel computation by assigning processors to circuit nodes
and unrolling parallel time into layers. The exact $n+g$-processor fixed-description
construction and $(\lceil\log_2(n+g)\rceil+2)D$ post-setup clock are proved here; no logspace
generator is supplied. -/
theorem compile_parallel {n o} (c : Circuit signature n o) :
    ∃ rs : List (Wire n c.size → Row (Wire n c.size)), rs.length = c.depth ∧
      ∀ x j, received (Nat.clog 2 (n + c.size)) rs (Wire.elim x (fun _ => false)) (c.outputs j) =
        c.eval interpretation x j := by
  refine ⟨List.replicate c.depth (directory c.program), List.length_replicate .., fun x j => ?_⟩
  rw [received_eq, repeat_eq]
  exact settles c.program x c.depth _ (c.outputDepths_le_depth j)

-- Build the gates for one round without allowing a later processor to see an earlier write.
private def batch {n g} (p : Program signature n g) : (m : ℕ) →
    (Fin m → Line signature n g) → Program signature n (g+m)
  | 0, _ => p
  | m+1, r => (batch p m (r ∘ Fin.castSucc)).gate
      ⟨(r (Fin.last m)).op, fun i => ((r (Fin.last m)).wires i).castAdd m⟩

private theorem batch_old {n g} {U : Type} (I : Interpretation signature U) (x : Fin n → U)
    (p : Program signature n g) (m : ℕ) (r) (w : Wire n g) :
    (batch p m r).trace I x (w.castAdd m) = p.trace I x w := by
  induction m with
  | zero => cases w <;> rfl
  | succ m ih =>
    have eq : w.castAdd (m+1) = (w.castAdd m).castSucc := by cases w <;> rfl
    rw [eq, batch, Program.trace_gate_castSucc, ih]

private theorem batch_new {n g} {U : Type} (I : Interpretation signature U) (x : Fin n → U)
    (p : Program signature n g) (m : ℕ) (r) (j : Fin m) :
    (batch p m r).eval I x (j.natAdd g) = (r j).eval I x (p.eval I x) := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change ((batch p m _).gate _).eval I x (Fin.last _) = _
      rw [Program.eval_gate_last]; apply congrArg (I _)
      exact funext fun i => batch_old I x p m _ ((r (Fin.last m)).wires i)
    · have eq : i.castSucc.natAdd g = (i.natAdd g).castSucc := Fin.ext rfl
      rw [eq, batch, Program.eval_gate_castSucc]; exact ih _ i

private theorem wireHeight {n g} (p : Program signature n g) (w : Wire n g) :
    p.trace depthRule (fun _ => 0) w = p.wireDepths w := by
  cases w with
  | input _ => rfl
  | gate j => exact congrFun (depths_eval p) j

private def extend {n N} (c : Circuit signature n N) (r : Fin N → Row (Fin N)) :
    Circuit signature n N :=
  ⟨batch c.program N (fun v => ⟨(r v).op, c.outputs ∘ (r v).port⟩),
    fun v => .gate (v.natAdd c.size)⟩
private theorem extend_eval {n N} (c : Circuit signature n N) (r) (x : Fin n → Bool) (j) :
    (extend c r).eval interpretation x j = update r (c.eval interpretation x) j :=
  batch_new ..
private theorem extend_depth {n N} (c : Circuit signature n N) (r) :
    (extend c r).depth ≤ c.depth+1 := by
  apply ((extend c r).depth_le_iff).mpr; intro j
  let line : Line signature n c.size := ⟨(r j).op, c.outputs ∘ (r j).port⟩
  have h := batch_new depthRule (fun _ => 0) c.program N
    (fun v => (⟨(r v).op, c.outputs ∘ (r v).port⟩ : Line signature n c.size)) j
  rw [depths_eval, depths_eval] at h
  change (batch _ _ _).depths _ ≤ _
  rw [h]; apply (line.depth_le_add_one_iff _).mpr
  exact fun i => c.outputDepths_le_depth _

/-- **Unrolling synchronous processor rounds into a bounded-fan-in circuit.**
Start $N$ one-bit processors on $N$ supplied bits. Each of $D$ fixed directories routes at most
two old bits to each processor for one De Morgan operation. A single acyclic circuit with $ND$
internal gates and depth at most $D$ produces all final bits for every starting word. Circuit
wires implement communication; input wires are free, and the directory may vary between rounds.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text relates NC to efficient parallel computation by assigning processors to circuit nodes
and unrolling parallel time into layers. For the fixed two-input directories here, the exact
$ND$ binary-gate budget, depth bound and semantic equality are proved here, without claiming
uniform generation. -/
theorem unroll_parallel {N} (rs : List (Fin N → Row (Fin N))) :
    ∃ c : Circuit signature N N, c.size = N * rs.length ∧ c.depth ≤ rs.length ∧
      ∀ x j, c.eval interpretation x j = received (Nat.clog 2 N) rs x j := by
  have aux {n} (a : Circuit signature n N) : ∃ c : Circuit signature n N,
      c.size = a.size + N * rs.length ∧ c.depth ≤ a.depth + rs.length ∧
      ∀ x j, c.eval interpretation x j =
        rs.foldl (fun s r => update r s) (a.eval interpretation x) j := by
    induction rs generalizing a with
    | nil => exact ⟨a, by simp, by simp, by simp⟩
    | cons r rs ih =>
      obtain ⟨c, hs, hd, hv⟩ := ih (extend a r)
      refine ⟨c, ?_, ?_, fun x j => ?_⟩
      · change c.size = a.size + N * (rs.length + 1)
        change c.size = (a.size + N) + N * rs.length at hs; rw [Nat.mul_succ]; omega
      · have := extend_depth a r; simp only [List.length_cons]; omega
      · simpa only [List.foldl_cons, funext (extend_eval a r x)] using hv x j
  obtain ⟨c, hs, hd, hv⟩ := aux (Circuit.id signature N)
  refine ⟨c, by simpa using hs, ?_, fun x j => ?_⟩
  · have zero : (Circuit.id signature N).depth = 0 := by
      apply Nat.eq_zero_of_le_zero; apply ((Circuit.id signature N).depth_le_iff).mpr
      simp [Circuit.id]
    simpa [zero] using hd
  · rw [received_eq]; exact hv x j

/-- **Polynomial size and polylogarithmic depth give polylogarithmic charged time.**
Let $B=1+\lceil\log_2(n+2)\rceil$ for an input length $n$. If the number $P$ of installed
processors is at most $(n+2)^a$ and the directory has at most $B^d$ rounds, its tick budget is
at most $(a+2)B^{d+1}$. The delivery latency in this clock is $\lceil\log_2 P\rceil$; producing
the directory is a separate setup cost, not a per-input computation.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text relates NC to efficient parallel computation by assigning processors to circuit nodes
and unrolling parallel time into layers. The explicit $(a+2)B^{d+1}$ bound with
$B=1+\lceil\log_2(n+2)\rceil$ is proved here, not asserted by the book. -/
theorem polylog_ticks (n P D a d : ℕ) (hp : P ≤ (n + 2) ^ a)
    (hd : D ≤ (1 + Nat.clog 2 (n + 2)) ^ d) :
    (Nat.clog 2 P + 2) * D ≤ (a + 2) * (1 + Nat.clog 2 (n + 2)) ^ (d + 1) := by
  let l := Nat.clog 2 (n + 2)
  have H : Nat.clog 2 P ≤ l * a := by
    apply Nat.clog_le_of_le_pow; rw [Nat.pow_mul]
    exact hp.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) a)
  have h : Nat.clog 2 P + 2 ≤ (a + 2) * (1 + l) := by nlinarith
  calc (Nat.clog 2 P + 2) * D ≤ ((a + 2) * (1 + l)) * (1 + l)^d := Nat.mul_le_mul h hd
       _ = _ := by change _ = (a+2)*(1+l)^(d+1); ring

/-- **A charged round uses precisely the subscribed previous bits.**
For arbitrary processor indices, fixed directories, and fixed latency $L$, the result at a chosen
processor is obtained by folding the directories in order. In each round the gate takes its
arguments from the preceding snapshot, never from a partial update of the current one.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text relates NC to efficient parallel computation by assigning processors to circuit nodes
and unrolling parallel time into layers. The exact fold of charged synchronous rounds with
old-snapshot reads is proved here. -/
theorem received_fold {V} (L : ℕ) (rs : List (V → Row V)) (s : V → Bool) (v : V) :
    received L rs s v = rs.foldl (fun z r i => interpretation (r i).op (z ∘ (r i).port)) s v :=
  received_eq ..

end Cslib.Circuits.ParallelBits
