/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.AccessControl.HRU.Basic
public import CSLibExt.TheoryOfComputation.CounterMachineHalting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fin.VecNotation

/-!
# Safety is undecidable for protection systems

The theorem of Harrison, Ruzzo and Ullman that safety is undecidable: no multi-stack Turing
machine decides, given a finite description of a protection system, of an initial configuration
and of a generic right, whether that configuration is safe for that right.

## Main definitions

* `SafetyInput`: a finite description of an instance, made of the number of generic rights minus
  one, a list of commands (`CommandDescription`, with operations `OperationDescription`), an
  initial configuration (`ConfigurationDescription`) whose names are natural numbers, and the
  designated right.
* `SafetyInput.system` and `SafetyInput.Safe`: the protection system an instance describes, and
  the safety of its initial configuration for its designated right.

## Main statements

* `not_tm2Decidable_safety`: no multi-stack Turing machine decides `SafetyInput.Safe`.

## Implementation notes

Harrison, Ruzzo and Ullman reduce the halting problem of Turing machines to unsafety. The proof
here reduces instead the halting problem of one fixed counter-machine program, which
`Cslib.Decidability.exists_not_tm2Decidable_dom_counterEval` shows undecidable; the program's
input is written into the initial configuration. As in their proof, the machine is simulated in
the access matrix, each move by a run of one command, and the designated right is entered exactly
when the machine halts. For a program with `L` instructions, a control subject `c` holds in
`(c, c)` the right numbered by the program counter, or `L` once the machine has halted. Each
register is a chain of subjects stacked on `c`: one right points from `c` to the top of the
chain, and another links `c` to the bottom of the chain and each subject below the top to the one
above it. Incrementing a register creates a fresh subject on top of its chain, decrementing
destroys the top, and a test for zero checks whether the pointer is at `c`. Unless the machine
halts, every configuration reachable from the initial one represents a state of its run, and only
the command for halted states can enter the designated right.

## References

* [M. A. Harrison, W. L. Ruzzo and J. D. Ullman,
  *Protection in operating systems*][harrison1976protection]
-/

public section

namespace Cslib.Security.AccessControl.HRU

/-- Finite operation syntax: a tag, a right index, and two parameter indices. Tags
`0, 1, 2, 3, 4, 5` mean enter, delete, create subject, destroy subject, create object,
and destroy object, respectively. Unary operations use the first parameter index. -/
abbrev OperationDescription := Fin 6 × ℕ × ℕ × ℕ

/-- A command description consists of its arity minus one, its positive membership tests
`(right, subject parameter, object parameter)`, and its ordered operation body. -/
abbrev CommandDescription := ℕ × List (ℕ × ℕ × ℕ) × List OperationDescription

/-- Finite initial data: subject names, object names, and occupied matrix entries
`(subject, object, right)`. Subjects outside the object list and entries outside the
subject/object domain are discarded. -/
abbrev ConfigurationDescription := List ℕ × List ℕ × List (ℕ × ℕ × ℕ)

/-- A safety input gives the number of generic rights minus one, a finite command list,
a finite initial configuration, and the designated right index. All right indices are
read modulo the alphabet size, and parameter indices modulo the command arity. -/
abbrev SafetyInput := ℕ × List CommandDescription × ConfigurationDescription × ℕ

-- `Fin.ofNat (n + 1) x`, the residue of `x` modulo `n + 1`, with its `NeZero` instance given
-- explicitly by the core instance `Nat.instNeZeroSucc`, so that no definition below abstracts
-- an auxiliary proof.
def ofNatSucc (n x : ℕ) : Fin (n + 1) :=
  @Fin.ofNat (n + 1) (@Nat.instNeZeroSucc n) x

theorem ConfigurationDescription.objects_finite (d : ConfigurationDescription) :
    {o | o ∈ d.2.1}.Finite :=
  d.2.1.finite_toSet

theorem ConfigurationDescription.subjects_subset_objects (d : ConfigurationDescription) :
    ∀ x ∈ {s | s ∈ d.1 ∧ s ∈ d.2.1}, x ∈ d.2.1 :=
  fun _ h ↦ h.2

theorem ConfigurationDescription.mem_of_mem_matrix (k : ℕ) (d : ConfigurationDescription)
    {s o : ℕ} {r : Fin (k + 1)}
    (h : r ∈ {r | (s ∈ d.1 ∧ s ∈ d.2.1) ∧ o ∈ d.2.1 ∧
      ∃ t ∈ d.2.2, t.1 = s ∧ t.2.1 = o ∧ ofNatSucc k t.2.2 = r}) :
    s ∈ {s | s ∈ d.1 ∧ s ∈ d.2.1} ∧ o ∈ {o | o ∈ d.2.1} :=
  ⟨h.1, h.2.1⟩

def OperationDescription.decode (k a : ℕ) (d : OperationDescription) :
    PrimOp (Fin (k + 1)) (Fin (a + 1)) :=
  let r := ofNatSucc k d.2.1
  let s := ofNatSucc a d.2.2.1
  let o := ofNatSucc a d.2.2.2
  if d.1.val = 0 then .enter r s o
  else if d.1.val = 1 then .delete r s o
  else if d.1.val = 2 then .createSubject s
  else if d.1.val = 3 then .destroySubject s
  else if d.1.val = 4 then .createObject s
  else .destroyObject s

def CommandDescription.decode (k : ℕ) (d : CommandDescription) : Command (Fin (k + 1)) where
  arity := d.1 + 1
  condition := d.2.1.map fun t ↦
    (ofNatSucc k t.1, ofNatSucc d.1 t.2.1, ofNatSucc d.1 t.2.2)
  body := d.2.2.map (OperationDescription.decode k d.1)

def ConfigurationDescription.decode (k : ℕ) (d : ConfigurationDescription) :
    Configuration (Fin (k + 1)) ℕ where
  subjects := {s | s ∈ d.1 ∧ s ∈ d.2.1}
  objects := {o | o ∈ d.2.1}
  objects_finite := ConfigurationDescription.objects_finite d
  subjects_subset_objects := ConfigurationDescription.subjects_subset_objects d
  matrix := fun s o ↦ {r | (s ∈ d.1 ∧ s ∈ d.2.1) ∧ o ∈ d.2.1 ∧
    ∃ t ∈ d.2.2, t.1 = s ∧ t.2.1 = o ∧ ofNatSucc k t.2.2 = r}
  mem_of_mem_matrix := ConfigurationDescription.mem_of_mem_matrix k d

def SafetyInput.system (d : SafetyInput) : ProtectionSystem (Fin (d.1 + 1)) where
  commands := (d.2.1.map (CommandDescription.decode d.1)).toFinset

def SafetyInput.Safe (d : SafetyInput) : Prop :=
  ¬d.system.Unsafe (ofNatSucc d.1 d.2.2.2)
    (ConfigurationDescription.decode d.1 d.2.2.1)

open Cslib.Decidability Cslib.CounterMachineEquivalenceWanted

/-! ### Primitive operations on configurations named by natural numbers -/

-- A run of `enter` and `delete` operations whose operands are current names always exists.
private theorem exists_mtr_of_enter_delete {R : Type*} (S : Set ℕ) :
    ∀ (ops : List (PrimOp R ℕ)) (Q : Configuration R ℕ), Q.subjects = S → Q.objects = S →
      (∀ op ∈ ops, ∃ r a b, a ∈ S ∧ b ∈ S ∧ (op = .enter r a b ∨ op = .delete r a b)) →
      ∃ Q', PrimOp.lts.MTr Q ops Q'
  | [], Q, _, _, _ => ⟨Q, .refl⟩
  | op :: ops, Q, hS, hO, h => by
    obtain ⟨r, a, b, ha, hb, rfl | rfl⟩ := h op List.mem_cons_self
    · obtain ⟨Q₁, h₁⟩ := PrimOp.exists_yields_enter r Q (hS ▸ ha) (hO ▸ hb)
      obtain ⟨hS₁, hO₁, -⟩ := PrimOp.mem_matrix_of_enter h₁
      obtain ⟨Q', h'⟩ := exists_mtr_of_enter_delete S ops Q₁ (hS₁.trans hS) (hO₁.trans hO)
        fun op hop ↦ h op (List.mem_cons_of_mem _ hop)
      exact ⟨Q', .stepL h₁ h'⟩
    · obtain ⟨Q₁, h₁⟩ := PrimOp.exists_yields_delete r Q (hS ▸ ha) (hO ▸ hb)
      obtain ⟨hS₁, hO₁, -⟩ := PrimOp.mem_matrix_of_delete h₁
      obtain ⟨Q', h'⟩ := exists_mtr_of_enter_delete S ops Q₁ (hS₁.trans hS) (hO₁.trans hO)
        fun op hop ↦ h op (List.mem_cons_of_mem _ hop)
      exact ⟨Q', .stepL h₁ h'⟩

private theorem val_ofNatSucc {k n : ℕ} (h : n < k + 1) : (ofNatSucc k n).val = n := by
  unfold ofNatSucc
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt h

/-! ### Counter machines in the access matrix

A machine state is represented around a control subject `c`. With `L` instructions and the
registers below `B`, the right `i ≤ L` in `(c, c)` is the program counter `min pc L`, the right
`L + 1` is the designated right, and for each register `j < B` the right `L + 2 + j` points
from `c` to the top of a chain of subjects stacked on `c` whose length is the register's content,
while the right `L + 2 + B + j` links `c` to the bottom of that chain and each subject below its
top to the one above it. -/

-- `Link c l a b`: `a` is just below `b` in the chain `l`, listed from its top, above `c`.
private def Link (c : ℕ) : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => False
  | t :: l, a, b => (a = l.headD c ∧ b = t) ∨ Link c l a b

private theorem Link.mem_right {c : ℕ} : ∀ {l : List ℕ} {a b : ℕ}, Link c l a b → b ∈ l
  | [], _, _, h => h.elim
  | _ :: _, _, _, .inl ⟨_, rfl⟩ => List.mem_cons_self
  | _ :: _, _, _, .inr h => List.mem_cons_of_mem _ (Link.mem_right h)

private theorem Link.mem_left {c : ℕ} : ∀ {l : List ℕ} {a b : ℕ}, Link c l a b → a = c ∨ a ∈ l
  | [], _, _, h => h.elim
  | [_], _, _, .inl ⟨rfl, _⟩ => Or.inl rfl
  | _ :: _ :: _, _, _, .inl ⟨rfl, _⟩ => Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
  | _ :: _, _, _, .inr h => (Link.mem_left h).imp_right (List.mem_cons_of_mem _)

private theorem headD_eq_or_mem (c : ℕ) (l : List ℕ) : l.headD c = c ∨ l.headD c ∈ l := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a l => exact Or.inr List.mem_cons_self

-- The configuration `Q` represents the registers `regs` and the control state `ctl`.
private structure Rep (L B k : ℕ) (Q : Configuration (Fin (k + 1)) ℕ) (c : ℕ)
    (ch : ℕ → List ℕ) (regs : ℕ → ℕ) (ctl : ℕ) : Prop where
  ctl_le : ctl ≤ L
  length_eq : ∀ j < B, (ch j).length = regs j
  nodup : ∀ j < B, (ch j).Nodup
  notMem : ∀ j < B, c ∉ ch j
  uniq : ∀ j < B, ∀ j' < B, ∀ a, a ∈ ch j → a ∈ ch j' → j = j'
  mem_subjects : ∀ a, a ∈ Q.subjects ↔ a = c ∨ ∃ j < B, a ∈ ch j
  mem_objects : ∀ a, a ∈ Q.objects ↔ a = c ∨ ∃ j < B, a ∈ ch j
  ctl_mem : ∀ (r : Fin (k + 1)) a b, r.val ≤ L →
    (r ∈ Q.matrix a b ↔ r.val = ctl ∧ a = c ∧ b = c)
  halt_mem : ∀ (r : Fin (k + 1)) a b, r.val = L + 1 → r ∉ Q.matrix a b
  top_mem : ∀ (r : Fin (k + 1)) a b, ∀ j < B, r.val = L + 2 + j →
    (r ∈ Q.matrix a b ↔ a = c ∧ b = (ch j).headD c)
  link_mem : ∀ (r : Fin (k + 1)) a b, ∀ j < B, r.val = L + 2 + B + j →
    (r ∈ Q.matrix a b ↔ Link c (ch j) a b)

section Rep

private theorem Rep.subjects_eq_objects {L B k c ctl : ℕ} {ch : ℕ → List ℕ} {regs : ℕ → ℕ}
    {Q : Configuration (Fin (k + 1)) ℕ} (hQ : Rep L B k Q c ch regs ctl) :
    Q.subjects = Q.objects :=
  Set.ext fun a ↦ (hQ.mem_subjects a).trans (hQ.mem_objects a).symm

private theorem Rep.mem_of_mem {L B k c ctl j a : ℕ} {ch : ℕ → List ℕ} {regs : ℕ → ℕ}
    {Q : Configuration (Fin (k + 1)) ℕ} (hQ : Rep L B k Q c ch regs ctl) (hj : j < B)
    (ha : a = c ∨ a ∈ ch j) : a ∈ Q.subjects :=
  (hQ.mem_subjects a).2 (ha.imp_right fun h ↦ ⟨j, hj, h⟩)

private theorem Rep.regs_congr {L B k c ctl : ℕ} {ch : ℕ → List ℕ} {regs regs' : ℕ → ℕ}
    {Q : Configuration (Fin (k + 1)) ℕ} (hQ : Rep L B k Q c ch regs ctl)
    (h : ∀ j < B, regs j = regs' j) : Rep L B k Q c ch regs' ctl :=
  { hQ with length_eq := fun j hj ↦ (hQ.length_eq j hj).trans (h j hj) }

private theorem Rep.ctl_inv {L B k c ctl i a b : ℕ} {ch : ℕ → List ℕ} {regs : ℕ → ℕ}
    {Q : Configuration (Fin (k + 1)) ℕ} (hQ : Rep L B k Q c ch regs ctl) {r : Fin (k + 1)}
    (hr : r.val = i) (hi : i ≤ L) (h : r ∈ Q.matrix a b) : i = ctl ∧ a = c ∧ b = c := by
  have := (hQ.ctl_mem r a b (hr ▸ hi)).1 h
  rwa [hr] at this

-- A zero test: if the pointer of register `j` is at `c`, its chain is empty.
private theorem Rep.zero_inv {L B k c ctl j : ℕ} {ch : ℕ → List ℕ} {regs : ℕ → ℕ}
    {Q : Configuration (Fin (k + 1)) ℕ} (hQ : Rep L B k Q c ch regs ctl) (hj : j < B)
    {r : Fin (k + 1)} (hr : r.val = L + 2 + j) (h : r ∈ Q.matrix c c) : ch j = [] := by
  have hc := ((hQ.top_mem r c c j hj hr).1 h).2
  cases hch : ch j with
  | nil => rfl
  | cons t l =>
    rw [hch, List.headD_cons] at hc
    exact absurd (hch ▸ hc ▸ List.mem_cons_self) (hQ.notMem j hj)

-- A nonzero test: the pointer of register `j` is at the top `y` of its chain, linked from `z`.
private theorem Rep.pos_inv {L B k c ctl j y z : ℕ} {ch : ℕ → List ℕ} {regs : ℕ → ℕ}
    {Q : Configuration (Fin (k + 1)) ℕ} (hQ : Rep L B k Q c ch regs ctl) (hj : j < B)
    {r₁ r₂ : Fin (k + 1)} (hr₁ : r₁.val = L + 2 + j) (hr₂ : r₂.val = L + 2 + B + j)
    (h₁ : r₁ ∈ Q.matrix c y) (h₂ : r₂ ∈ Q.matrix z y) : ∃ l, ch j = y :: l ∧ z = l.headD c := by
  have hy := ((hQ.top_mem r₁ c y j hj hr₁).1 h₁).2
  have hl := (hQ.link_mem r₂ z y j hj hr₂).1 h₂
  have hnd := hQ.nodup j hj
  cases hch : ch j with
  | nil => rw [hch] at hl; exact hl.elim
  | cons t l =>
    rw [hch, List.headD_cons] at hy
    subst hy
    rw [hch] at hl hnd
    rcases hl with ⟨hz, -⟩ | hl
    · exact ⟨l, rfl, hz⟩
    · exact absurd hl.mem_right (List.nodup_cons.1 hnd).1

-- Changing the control state from `i` to `t`.
private theorem Rep.ctl_step {L B k c i t : ℕ} {ch : ℕ → List ℕ} {regs : ℕ → ℕ}
    {Q Q' : Configuration (Fin (k + 1)) ℕ} {ri rt : Fin (k + 1)}
    (hQ : Rep L B k Q c ch regs i) (hri : ri.val = i) (hrt : rt.val = t) (ht : t ≤ L)
    (h : PrimOp.lts.MTr Q [.delete ri c c, .enter rt c c] Q') : Rep L B k Q' c ch regs t := by
  simp only [LTS.MTr.cons_iff, LTS.MTr.nil_iff] at h
  obtain ⟨Q₁, h₁, Q₂, h₂, rfl⟩ := h
  obtain ⟨hS₁, hO₁, hm₁⟩ := PrimOp.mem_matrix_of_delete h₁
  obtain ⟨hS₂, hO₂, hm₂⟩ := PrimOp.mem_matrix_of_enter h₂
  have hi := hQ.ctl_le
  refine ⟨ht, hQ.length_eq, hQ.nodup, hQ.notMem, hQ.uniq, fun a ↦ ?_, fun a ↦ ?_,
    fun r a b hr ↦ ?_, fun r a b hr ↦ ?_, fun r a b j hj hr ↦ ?_, fun r a b j hj hr ↦ ?_⟩
  · rw [hS₂, hS₁]
    exact hQ.mem_subjects a
  · rw [hO₂, hO₁]
    exact hQ.mem_objects a
  · have := hQ.ctl_mem r a b hr
    simp only [hm₂, hm₁, Fin.ext_iff, hri, hrt]
    grind
  · have := hQ.halt_mem r a b hr
    simp only [hm₂, hm₁, Fin.ext_iff, hri, hrt]
    grind
  · have := hQ.top_mem r a b j hj hr
    simp only [hm₂, hm₁, Fin.ext_iff, hri, hrt]
    grind
  · have := hQ.link_mem r a b j hj hr
    simp only [hm₂, hm₁, Fin.ext_iff, hri, hrt]
    grind

-- Incrementing register `j`: a fresh subject `n` goes on top of its chain.
private theorem Rep.inc_step {L B k c i j n : ℕ} {ch : ℕ → List ℕ} {regs : ℕ → ℕ}
    {Q Q' : Configuration (Fin (k + 1)) ℕ} {rl rp : Fin (k + 1)}
    (hQ : Rep L B k Q c ch regs i) (hj : j < B) (hrl : rl.val = L + 2 + B + j)
    (hrp : rp.val = L + 2 + j)
    (h : PrimOp.lts.MTr Q [.createSubject n, .enter rl ((ch j).headD c) n,
      .delete rp c ((ch j).headD c), .enter rp c n] Q') :
    Rep L B k Q' c (Function.update ch j (n :: ch j)) (Function.update regs j (regs j + 1)) i := by
  simp only [LTS.MTr.cons_iff, LTS.MTr.nil_iff] at h
  obtain ⟨Q₁, h₁, Q₂, h₂, Q₃, h₃, Q₄, h₄, rfl⟩ := h
  obtain ⟨hn, hS₁, hO₁, hm₁⟩ := PrimOp.mem_matrix_of_createSubject h₁
  obtain ⟨hS₂, hO₂, hm₂⟩ := PrimOp.mem_matrix_of_enter h₂
  obtain ⟨hS₃, hO₃, hm₃⟩ := PrimOp.mem_matrix_of_delete h₃
  obtain ⟨hS₄, hO₄, hm₄⟩ := PrimOp.mem_matrix_of_enter h₄
  have hnc : n ≠ c := fun h ↦ hn ((hQ.mem_objects n).2 (Or.inl h))
  have hnch : ∀ j' < B, n ∉ ch j' := fun j' hj' h ↦ hn ((hQ.mem_objects n).2 (Or.inr ⟨j', hj', h⟩))
  have hi := hQ.ctl_le
  have key : ∀ j' < B, ∀ a, a ∈ Function.update ch j (n :: ch j) j' ↔
      (j' = j ∧ a = n) ∨ a ∈ ch j' := by
    intro j' hj' a
    rcases eq_or_ne j' j with rfl | hjj
    · simp only [Function.update_self, List.mem_cons, true_and]
    · simp only [Function.update_of_ne hjj, hjj, false_and, false_or]
  have hnames : ∀ a, (a = n ∨ a = c ∨ ∃ j' < B, a ∈ ch j') ↔
      a = c ∨ ∃ j' < B, a ∈ Function.update ch j (n :: ch j) j' := by
    intro a
    constructor
    · rintro (h | h | ⟨j', hj', h⟩)
      · exact Or.inr ⟨j, hj, (key j hj a).2 (Or.inl ⟨rfl, h⟩)⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', hj', (key j' hj' a).2 (Or.inr h)⟩
    · rintro (h | ⟨j', hj', h⟩)
      · exact Or.inr (Or.inl h)
      · rcases (key j' hj' a).1 h with ⟨-, h⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨j', hj', h⟩)
  refine ⟨hQ.ctl_le, fun j' hj' ↦ ?_, fun j' hj' ↦ ?_, fun j' hj' ↦ ?_,
    fun j₁ hj₁ j₂ hj₂ a ha₁ ha₂ ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun r a b hr ↦ ?_,
    fun r a b hr ↦ ?_, fun r a b j' hj' hr ↦ ?_, fun r a b j' hj' hr ↦ ?_⟩
  · rcases eq_or_ne j' j with rfl | hjj
    · simp [hQ.length_eq j' hj']
    · simp [Function.update_of_ne hjj, hQ.length_eq j' hj']
  · rcases eq_or_ne j' j with rfl | hjj
    · simp only [Function.update_self, List.nodup_cons]
      exact ⟨hnch j' hj', hQ.nodup j' hj'⟩
    · rw [Function.update_of_ne hjj]
      exact hQ.nodup j' hj'
  · rcases eq_or_ne j' j with rfl | hjj
    · simp only [Function.update_self, List.mem_cons, not_or]
      exact ⟨hnc.symm, hQ.notMem j' hj'⟩
    · rw [Function.update_of_ne hjj]
      exact hQ.notMem j' hj'
  · rcases (key j₁ hj₁ a).1 ha₁ with ⟨e₁, en₁⟩ | h₁ <;>
      rcases (key j₂ hj₂ a).1 ha₂ with ⟨e₂, en₂⟩ | h₂
    · rw [e₁, e₂]
    · exact (hnch j₂ hj₂ (en₁ ▸ h₂)).elim
    · exact (hnch j₁ hj₁ (en₂ ▸ h₁)).elim
    · exact hQ.uniq j₁ hj₁ j₂ hj₂ a h₁ h₂
  · rw [hS₄, hS₃, hS₂, hS₁, Set.mem_insert_iff, hQ.mem_subjects]
    exact hnames a
  · rw [hO₄, hO₃, hO₂, hO₁, Set.mem_insert_iff, hQ.mem_objects]
    exact hnames a
  · have := hQ.ctl_mem r a b hr
    simp only [hm₄, hm₃, hm₂, hm₁, Fin.ext_iff, hrl, hrp]
    grind
  · have := hQ.halt_mem r a b hr
    simp only [hm₄, hm₃, hm₂, hm₁, Fin.ext_iff, hrl, hrp]
    grind
  · have := hQ.top_mem r a b j' hj' hr
    simp only [hm₄, hm₃, hm₂, hm₁, Fin.ext_iff, hrl, hrp]
    rcases eq_or_ne j' j with rfl | hjj
    · simp only [Function.update_self, List.headD_cons]
      grind
    · rw [Function.update_of_ne hjj]
      grind
  · have := hQ.link_mem r a b j' hj' hr
    simp only [hm₄, hm₃, hm₂, hm₁, Fin.ext_iff, hrl, hrp]
    rcases eq_or_ne j' j with rfl | hjj
    · simp only [Function.update_self, Link]
      grind
    · rw [Function.update_of_ne hjj]
      grind

-- Decrementing register `j`, whose chain is `t :: l`: its top `t` is destroyed.
private theorem Rep.dec_step {L B k c i j t : ℕ} {l : List ℕ} {ch : ℕ → List ℕ}
    {regs : ℕ → ℕ} {Q Q' : Configuration (Fin (k + 1)) ℕ} {rp : Fin (k + 1)}
    (hQ : Rep L B k Q c ch regs i) (hj : j < B) (hch : ch j = t :: l)
    (hrp : rp.val = L + 2 + j)
    (h : PrimOp.lts.MTr Q [.enter rp c (l.headD c), .destroySubject t] Q') :
    Rep L B k Q' c (Function.update ch j l) (Function.update regs j (regs j - 1)) i := by
  simp only [LTS.MTr.cons_iff, LTS.MTr.nil_iff] at h
  obtain ⟨Q₁, h₁, Q₂, h₂, rfl⟩ := h
  obtain ⟨hS₁, hO₁, hm₁⟩ := PrimOp.mem_matrix_of_enter h₁
  obtain ⟨hS₂, hO₂, hm₂⟩ := PrimOp.mem_matrix_of_destroySubject h₂
  have hnd := hQ.nodup j hj
  rw [hch, List.nodup_cons] at hnd
  have htc : t ≠ c := fun h ↦ hQ.notMem j hj (by rw [hch, h]; exact List.mem_cons_self)
  have hcl : c ∉ l := fun h ↦ hQ.notMem j hj (by rw [hch]; exact List.mem_cons_of_mem _ h)
  have htj : ∀ j' < B, j' ≠ j → t ∉ ch j' := fun j' hj' hjj h ↦
    hjj (hQ.uniq j' hj' j hj t h (by rw [hch]; exact List.mem_cons_self))
  have hpt : l.headD c ≠ t := by
    rcases headD_eq_or_mem c l with h | h
    · rw [h]
      exact htc.symm
    · exact fun e ↦ hnd.1 (e ▸ h)
  have hheadt : ∀ j' < B, j' ≠ j → (ch j').headD c ≠ t := by
    intro j' hj' hjj
    rcases headD_eq_or_mem c (ch j') with h | h
    · rw [h]
      exact htc.symm
    · exact fun e ↦ htj j' hj' hjj (e ▸ h)
  have hlinkt : ∀ j' < B, ∀ a b, Link c (Function.update ch j l j') a b → a ≠ t ∧ b ≠ t := by
    intro j' hj' a b hab
    rcases eq_or_ne j' j with rfl | hjj
    · rw [Function.update_self] at hab
      refine ⟨?_, fun e ↦ hnd.1 (e ▸ hab.mem_right)⟩
      rcases hab.mem_left with h | h
      · rw [h]
        exact htc.symm
      · exact fun e ↦ hnd.1 (e ▸ h)
    · rw [Function.update_of_ne hjj] at hab
      refine ⟨?_, fun e ↦ htj j' hj' hjj (e ▸ hab.mem_right)⟩
      rcases hab.mem_left with h | h
      · rw [h]
        exact htc.symm
      · exact fun e ↦ htj j' hj' hjj (e ▸ h)
  have hi := hQ.ctl_le
  have key : ∀ j' < B, ∀ a, a ∈ Function.update ch j l j' ↔ a ∈ ch j' ∧ a ≠ t := by
    intro j' hj' a
    rcases eq_or_ne j' j with rfl | hjj
    · rw [Function.update_self, hch, List.mem_cons]
      exact ⟨fun h ↦ ⟨Or.inr h, fun e ↦ hnd.1 (e ▸ h)⟩, fun ⟨h, hne⟩ ↦ h.resolve_left hne⟩
    · rw [Function.update_of_ne hjj]
      exact ⟨fun h ↦ ⟨h, fun e ↦ htj j' hj' hjj (e ▸ h)⟩, And.left⟩
  have hnames : ∀ a, ((a = c ∨ ∃ j' < B, a ∈ ch j') ∧ a ≠ t) ↔
      a = c ∨ ∃ j' < B, a ∈ Function.update ch j l j' := by
    intro a
    constructor
    · rintro ⟨h | ⟨j', hj', h⟩, hne⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', hj', (key j' hj' a).2 ⟨h, hne⟩⟩
    · rintro (h | ⟨j', hj', h⟩)
      · exact ⟨Or.inl h, h ▸ htc.symm⟩
      · obtain ⟨h, hne⟩ := (key j' hj' a).1 h
        exact ⟨Or.inr ⟨j', hj', h⟩, hne⟩
  refine ⟨hQ.ctl_le, fun j' hj' ↦ ?_, fun j' hj' ↦ ?_, fun j' hj' ↦ ?_,
    fun j₁ hj₁ j₂ hj₂ a ha₁ ha₂ ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun r a b hr ↦ ?_,
    fun r a b hr ↦ ?_, fun r a b j' hj' hr ↦ ?_, fun r a b j' hj' hr ↦ ?_⟩
  · rcases eq_or_ne j' j with rfl | hjj
    · have := hQ.length_eq j' hj'
      rw [hch, List.length_cons] at this
      simp only [Function.update_self]
      omega
    · simp [Function.update_of_ne hjj, hQ.length_eq j' hj']
  · rcases eq_or_ne j' j with rfl | hjj
    · rw [Function.update_self]
      exact hnd.2
    · rw [Function.update_of_ne hjj]
      exact hQ.nodup j' hj'
  · exact fun h ↦ hQ.notMem j' hj' ((key j' hj' c).1 h).1
  · exact hQ.uniq j₁ hj₁ j₂ hj₂ a ((key j₁ hj₁ a).1 ha₁).1 ((key j₂ hj₂ a).1 ha₂).1
  · rw [hS₂, hS₁, Set.mem_sdiff, Set.mem_singleton_iff, hQ.mem_subjects]
    exact hnames a
  · rw [hO₂, hO₁, Set.mem_sdiff, Set.mem_singleton_iff, hQ.mem_objects]
    exact hnames a
  · have := hQ.ctl_mem r a b hr
    simp only [hm₂, hm₁, Fin.ext_iff, hrp]
    grind
  · have := hQ.halt_mem r a b hr
    simp only [hm₂, hm₁, Fin.ext_iff, hrp]
    grind
  · have := hQ.top_mem r a b j' hj' hr
    simp only [hm₂, hm₁, Fin.ext_iff, hrp]
    rcases eq_or_ne j' j with rfl | hjj
    · rw [hch, List.headD_cons] at this
      simp only [Function.update_self]
      grind
    · have := hheadt j' hj' hjj
      rw [Function.update_of_ne hjj]
      grind
  · have hl := hQ.link_mem r a b j' hj' hr
    have hlt := hlinkt j' hj' a b
    simp only [hm₂, hm₁, Fin.ext_iff, hrp]
    rcases eq_or_ne j' j with rfl | hjj
    · rw [hch] at hl
      simp only [Function.update_self] at hlt ⊢
      simp only [Link] at hl
      grind
    · rw [Function.update_of_ne hjj] at hlt ⊢
      grind

end Rep

/-! ### The reduction from counter machines

All commands take three parameters, the first being the control subject; a zero test and the
halt command use only the first. -/

-- For instruction `i` of a program with `L` instructions and registers below `B`: incrementing
-- register `j`, with parameters the control subject, the top of the chain and a fresh name.
private def incDesc (L B i j : ℕ) : CommandDescription :=
  (2, [(i, 0, 0), (L + 2 + j, 0, 1)],
    [(2, 0, 2, 0), (0, L + 2 + B + j, 1, 2), (1, L + 2 + j, 0, 1), (0, L + 2 + j, 0, 2),
      (1, i, 0, 0), (0, i + 1, 0, 0)])

-- Register `j` is empty: go to the control state `q`.
private def zeroDesc (L i j q : ℕ) : CommandDescription :=
  (2, [(i, 0, 0), (L + 2 + j, 0, 0)], [(1, i, 0, 0), (0, q, 0, 0)])

-- Register `j` is not empty: go to the next instruction.
private def posDesc (L B i j : ℕ) : CommandDescription :=
  (2, [(i, 0, 0), (L + 2 + j, 0, 2), (L + 2 + B + j, 1, 2)], [(1, i, 0, 0), (0, i + 1, 0, 0)])

-- Register `j` is not empty: destroy the top of its chain and go to the next instruction.
private def decDesc (L B i j : ℕ) : CommandDescription :=
  (2, [(i, 0, 0), (L + 2 + j, 0, 2), (L + 2 + B + j, 1, 2)],
    [(0, L + 2 + j, 0, 1), (3, 0, 2, 0), (1, i, 0, 0), (0, i + 1, 0, 0)])

-- The machine has halted: enter the designated right.
private def haltDesc (L : ℕ) : CommandDescription := (2, [(L, 0, 0)], [(0, L + 1, 0, 0)])

private def instrDescs (L B i : ℕ) : CounterInstr → List CommandDescription
  | .inc j => [incDesc L B i j]
  | .dec j => [zeroDesc L i j (i + 1), decDesc L B i j]
  | .jz j q => [zeroDesc L i j (min q L), posDesc L B i j]

private def cmdDescs (prog : List CounterInstr) : List CommandDescription :=
  haltDesc prog.length ::
    prog.zipIdx.flatMap fun p ↦ instrDescs prog.length (regBound prog) p.2 p.1

private def maxRight (prog : List CounterInstr) : ℕ := prog.length + 1 + 2 * regBound prog

-- The initial configuration on input `x`: register `0` is the chain `x, …, 1` above `0`.
private def initDesc (L B x : ℕ) : ConfigurationDescription :=
  (List.range (x + 1), List.range (x + 1),
    (0, 0, 0) :: (0, x, L + 2) :: ((List.range (B - 1)).map (fun j ↦ (0, 0, L + 3 + j)) ++
      (List.range x).map fun m ↦ (m, m + 1, L + 2 + B)))

private def safetyInputOf (prog : List CounterInstr) (x : ℕ) : SafetyInput :=
  (maxRight prog, cmdDescs prog, initDesc prog.length (regBound prog) x, prog.length + 1)

private def simSystem (prog : List CounterInstr) : ProtectionSystem (Fin (maxRight prog + 1)) :=
  ⟨((cmdDescs prog).map (CommandDescription.decode (maxRight prog))).toFinset⟩

private def RepState (prog : List CounterInstr) (Q : Configuration (Fin (maxRight prog + 1)) ℕ)
    (s : CounterState) : Prop :=
  ∃ c ch, Rep prog.length (regBound prog) (maxRight prog) Q c ch s.regs (min s.pc prog.length)

private theorem val_ofNatSucc_maxRight {prog : List CounterInstr} {n : ℕ}
    (h : n ≤ prog.length + 1 + 2 * regBound prog) : (ofNatSucc (maxRight prog) n).val = n :=
  val_ofNatSucc (Nat.lt_succ_of_le h)

/-! #### Runs of the commands simulate the machine -/

private theorem le_pc_of_holds_haltDesc {prog : List CounterInstr}
    {Q : Configuration (Fin (maxRight prog + 1)) ℕ} {s : CounterState} {c : ℕ}
    {ch : ℕ → List ℕ}
    (hR : Rep prog.length (regBound prog) (maxRight prog) Q c ch s.regs (min s.pc prog.length))
    (x : Fin 3 → ℕ)
    (hH : (CommandDescription.decode (maxRight prog) (haltDesc prog.length)).Holds x Q) :
    prog.length ≤ s.pc := by
  have h₁ : ofNatSucc (maxRight prog) prog.length ∈ Q.matrix (x 0) (x 0) :=
    hH _ List.mem_cons_self
  have := (hR.ctl_inv (val_ofNatSucc_maxRight (by omega)) le_rfl h₁).1
  omega

private theorem step_zeroDesc {prog : List CounterInstr}
    {Q Q' : Configuration (Fin (maxRight prog + 1)) ℕ} {s : CounterState} {c : ℕ}
    {ch : ℕ → List ℕ}
    (hR : Rep prog.length (regBound prog) (maxRight prog) Q c ch s.regs (min s.pc prog.length))
    {i j q : ℕ} (hi : i < prog.length) (hj : j < regBound prog) (hq : q ≤ prog.length)
    (x : Fin 3 → ℕ)
    (hH : (CommandDescription.decode (maxRight prog) (zeroDesc prog.length i j q)).Holds x Q)
    (hrun : PrimOp.lts.MTr Q ((CommandDescription.decode (maxRight prog)
      (zeroDesc prog.length i j q)).body.map (PrimOp.map x)) Q') :
    s.pc = i ∧ s.regs j = 0 ∧
      Rep prog.length (regBound prog) (maxRight prog) Q' c ch s.regs q := by
  have h₁ : ofNatSucc (maxRight prog) i ∈ Q.matrix (x 0) (x 0) := hH _ List.mem_cons_self
  have h₂ : ofNatSucc (maxRight prog) (prog.length + 2 + j) ∈ Q.matrix (x 0) (x 0) :=
    hH _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hi', hx0, -⟩ := hR.ctl_inv (val_ofNatSucc_maxRight (by omega)) hi.le h₁
  rw [hx0] at h₂
  have hch := hR.zero_inv hj (val_ofNatSucc_maxRight (by omega)) h₂
  have hrun' : PrimOp.lts.MTr Q [.delete (ofNatSucc (maxRight prog) i) (x 0) (x 0),
      .enter (ofNatSucc (maxRight prog) q) (x 0) (x 0)] Q' := hrun
  rw [hx0] at hrun'
  rw [← hi'] at hR
  refine ⟨by omega, ?_, hR.ctl_step (val_ofNatSucc_maxRight (by omega))
    (val_ofNatSucc_maxRight (by omega)) hq hrun'⟩
  rw [← hR.length_eq j hj, hch, List.length_nil]

private theorem step_posDesc {prog : List CounterInstr}
    {Q Q' : Configuration (Fin (maxRight prog + 1)) ℕ} {s : CounterState} {c : ℕ}
    {ch : ℕ → List ℕ}
    (hR : Rep prog.length (regBound prog) (maxRight prog) Q c ch s.regs (min s.pc prog.length))
    {i j : ℕ} (hi : i < prog.length) (hj : j < regBound prog) (x : Fin 3 → ℕ)
    (hH : (CommandDescription.decode (maxRight prog)
      (posDesc prog.length (regBound prog) i j)).Holds x Q)
    (hrun : PrimOp.lts.MTr Q ((CommandDescription.decode (maxRight prog)
      (posDesc prog.length (regBound prog) i j)).body.map (PrimOp.map x)) Q') :
    s.pc = i ∧ s.regs j ≠ 0 ∧
      Rep prog.length (regBound prog) (maxRight prog) Q' c ch s.regs (i + 1) := by
  have h₁ : ofNatSucc (maxRight prog) i ∈ Q.matrix (x 0) (x 0) := hH _ List.mem_cons_self
  have h₂ : ofNatSucc (maxRight prog) (prog.length + 2 + j) ∈ Q.matrix (x 0) (x 2) :=
    hH _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h₃ : ofNatSucc (maxRight prog) (prog.length + 2 + regBound prog + j) ∈
      Q.matrix (x 1) (x 2) :=
    hH _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hi', hx0, -⟩ := hR.ctl_inv (val_ofNatSucc_maxRight (by omega)) hi.le h₁
  rw [hx0] at h₂
  obtain ⟨l, hch, -⟩ := hR.pos_inv hj (val_ofNatSucc_maxRight (by omega))
    (val_ofNatSucc_maxRight (by omega)) h₂ h₃
  have hrun' : PrimOp.lts.MTr Q [.delete (ofNatSucc (maxRight prog) i) (x 0) (x 0),
      .enter (ofNatSucc (maxRight prog) (i + 1)) (x 0) (x 0)] Q' := hrun
  rw [hx0] at hrun'
  rw [← hi'] at hR
  refine ⟨by omega, ?_, hR.ctl_step (val_ofNatSucc_maxRight (by omega))
    (val_ofNatSucc_maxRight (by omega)) (by omega) hrun'⟩
  rw [← hR.length_eq j hj, hch, List.length_cons]
  omega

private theorem step_decDesc {prog : List CounterInstr}
    {Q Q' : Configuration (Fin (maxRight prog + 1)) ℕ} {s : CounterState} {c : ℕ}
    {ch : ℕ → List ℕ}
    (hR : Rep prog.length (regBound prog) (maxRight prog) Q c ch s.regs (min s.pc prog.length))
    {i j : ℕ} (hi : i < prog.length) (hj : j < regBound prog) (x : Fin 3 → ℕ)
    (hH : (CommandDescription.decode (maxRight prog)
      (decDesc prog.length (regBound prog) i j)).Holds x Q)
    (hrun : PrimOp.lts.MTr Q ((CommandDescription.decode (maxRight prog)
      (decDesc prog.length (regBound prog) i j)).body.map (PrimOp.map x)) Q') :
    s.pc = i ∧ ∃ ch', Rep prog.length (regBound prog) (maxRight prog) Q' c ch'
      (Function.update s.regs j (s.regs j - 1)) (i + 1) := by
  have h₁ : ofNatSucc (maxRight prog) i ∈ Q.matrix (x 0) (x 0) := hH _ List.mem_cons_self
  have h₂ : ofNatSucc (maxRight prog) (prog.length + 2 + j) ∈ Q.matrix (x 0) (x 2) :=
    hH _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h₃ : ofNatSucc (maxRight prog) (prog.length + 2 + regBound prog + j) ∈
      Q.matrix (x 1) (x 2) :=
    hH _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hi', hx0, -⟩ := hR.ctl_inv (val_ofNatSucc_maxRight (by omega)) hi.le h₁
  rw [hx0] at h₂
  obtain ⟨l, hch, hx1⟩ := hR.pos_inv hj (val_ofNatSucc_maxRight (by omega))
    (val_ofNatSucc_maxRight (by omega)) h₂ h₃
  have hrun' : PrimOp.lts.MTr Q ([.enter (ofNatSucc (maxRight prog) (prog.length + 2 + j))
      (x 0) (x 1), .destroySubject (x 2)] ++ [.delete (ofNatSucc (maxRight prog) i) (x 0) (x 0),
      .enter (ofNatSucc (maxRight prog) (i + 1)) (x 0) (x 0)]) Q' := hrun
  obtain ⟨Q₂, h₂', h₄⟩ := LTS.MTr.split hrun'
  rw [hx0, hx1] at h₂'
  rw [hx0] at h₄
  rw [← hi'] at hR
  have hR₂ := hR.dec_step hj hch (val_ofNatSucc_maxRight (by omega)) h₂'
  exact ⟨by omega, _, hR₂.ctl_step (val_ofNatSucc_maxRight (by omega))
    (val_ofNatSucc_maxRight (by omega)) (by omega) h₄⟩

private theorem step_incDesc {prog : List CounterInstr}
    {Q Q' : Configuration (Fin (maxRight prog + 1)) ℕ} {s : CounterState} {c : ℕ}
    {ch : ℕ → List ℕ}
    (hR : Rep prog.length (regBound prog) (maxRight prog) Q c ch s.regs (min s.pc prog.length))
    {i j : ℕ} (hi : i < prog.length) (hj : j < regBound prog) (x : Fin 3 → ℕ)
    (hH : (CommandDescription.decode (maxRight prog)
      (incDesc prog.length (regBound prog) i j)).Holds x Q)
    (hrun : PrimOp.lts.MTr Q ((CommandDescription.decode (maxRight prog)
      (incDesc prog.length (regBound prog) i j)).body.map (PrimOp.map x)) Q') :
    s.pc = i ∧ ∃ ch', Rep prog.length (regBound prog) (maxRight prog) Q' c ch'
      (Function.update s.regs j (s.regs j + 1)) (i + 1) := by
  have h₁ : ofNatSucc (maxRight prog) i ∈ Q.matrix (x 0) (x 0) := hH _ List.mem_cons_self
  have h₂ : ofNatSucc (maxRight prog) (prog.length + 2 + j) ∈ Q.matrix (x 0) (x 1) :=
    hH _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hi', hx0, -⟩ := hR.ctl_inv (val_ofNatSucc_maxRight (by omega)) hi.le h₁
  rw [hx0] at h₂
  obtain ⟨-, hx1⟩ := (hR.top_mem _ _ _ j hj (val_ofNatSucc_maxRight (by omega))).1 h₂
  have hrun' : PrimOp.lts.MTr Q ([.createSubject (x 2),
      .enter (ofNatSucc (maxRight prog) (prog.length + 2 + regBound prog + j)) (x 1) (x 2),
      .delete (ofNatSucc (maxRight prog) (prog.length + 2 + j)) (x 0) (x 1),
      .enter (ofNatSucc (maxRight prog) (prog.length + 2 + j)) (x 0) (x 2)] ++
      [.delete (ofNatSucc (maxRight prog) i) (x 0) (x 0),
      .enter (ofNatSucc (maxRight prog) (i + 1)) (x 0) (x 0)]) Q' := hrun
  obtain ⟨Q₄, h₄, h₆⟩ := LTS.MTr.split hrun'
  rw [hx0, hx1] at h₄
  rw [hx0] at h₆
  rw [← hi'] at hR
  have hR₄ := hR.inc_step hj (val_ofNatSucc_maxRight (by omega))
    (val_ofNatSucc_maxRight (by omega)) h₄
  exact ⟨by omega, _, hR₄.ctl_step (val_ofNatSucc_maxRight (by omega))
    (val_ofNatSucc_maxRight (by omega)) (by omega) h₆⟩

-- One run of a command of the system from a configuration representing a state `s` represents
-- the next state of the machine, unless `s` has halted.
private theorem le_pc_or_rep_counterStep {prog : List CounterInstr}
    {Q Q' : Configuration (Fin (maxRight prog + 1)) ℕ} {s : CounterState} (hQ : RepState prog Q s)
    {d : CommandDescription} (hd : d ∈ cmdDescs prog)
    (x : Fin (CommandDescription.decode (maxRight prog) d).arity → ℕ)
    (hH : (CommandDescription.decode (maxRight prog) d).Holds x Q)
    (hrun : PrimOp.lts.MTr Q
      ((CommandDescription.decode (maxRight prog) d).body.map (PrimOp.map x)) Q') :
    prog.length ≤ s.pc ∨ RepState prog Q' (counterStep prog s) := by
  obtain ⟨c, ch, hR⟩ := hQ
  simp only [cmdDescs, List.mem_cons, List.mem_flatMap] at hd
  rcases hd with rfl | ⟨⟨ins, i⟩, hmem, hd⟩
  · exact Or.inl (le_pc_of_holds_haltDesc hR x hH)
  right
  rw [List.mk_mem_zipIdx_iff_getElem?] at hmem
  have hi : i < prog.length := (List.getElem?_eq_some_iff.1 hmem).1
  have hj : instrReg ins < regBound prog := instrReg_lt (List.mem_of_getElem? hmem)
  cases ins with
  | inc j =>
    simp only [instrReg] at hj
    simp only [instrDescs, List.mem_singleton] at hd
    subst hd
    obtain ⟨hpc, ch', hR'⟩ := step_incDesc hR hi hj x hH hrun
    refine ⟨c, ch', ?_⟩
    have hcs : counterStep prog s = ⟨i + 1, Function.update s.regs j (s.regs j + 1)⟩ := by
      unfold counterStep
      rw [hpc, hmem]
    rw [hcs, show min (i + 1) prog.length = i + 1 by omega]
    exact hR'
  | dec j =>
    simp only [instrReg] at hj
    simp only [instrDescs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · obtain ⟨hpc, hz, hR'⟩ := step_zeroDesc hR hi hj (by omega) x hH hrun
      refine ⟨c, ch, ?_⟩
      have hcs : counterStep prog s = ⟨i + 1, Function.update s.regs j (s.regs j - 1)⟩ := by
        unfold counterStep
        rw [hpc, hmem]
      rw [hcs, show min (i + 1) prog.length = i + 1 by omega]
      refine hR'.regs_congr fun j' _ ↦ ?_
      change s.regs j' = Function.update s.regs j (s.regs j - 1) j'
      rcases eq_or_ne j' j with rfl | hjj
      · rw [Function.update_self, hz]
      · rw [Function.update_of_ne hjj]
    · obtain ⟨hpc, ch', hR'⟩ := step_decDesc hR hi hj x hH hrun
      refine ⟨c, ch', ?_⟩
      have hcs : counterStep prog s = ⟨i + 1, Function.update s.regs j (s.regs j - 1)⟩ := by
        unfold counterStep
        rw [hpc, hmem]
      rw [hcs, show min (i + 1) prog.length = i + 1 by omega]
      exact hR'
  | jz j q =>
    simp only [instrReg] at hj
    simp only [instrDescs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · obtain ⟨hpc, hz, hR'⟩ := step_zeroDesc hR hi hj (min_le_right _ _) x hH hrun
      refine ⟨c, ch, ?_⟩
      have hcs : counterStep prog s = ⟨q, s.regs⟩ := by
        unfold counterStep
        rw [hpc, hmem]
        dsimp only
        rw [ite_eq_left hz]
      rw [hcs]
      exact hR'
    · obtain ⟨hpc, hz, hR'⟩ := step_posDesc hR hi hj x hH hrun
      refine ⟨c, ch, ?_⟩
      have hcs : counterStep prog s = ⟨i + 1, s.regs⟩ := by
        unfold counterStep
        rw [hpc, hmem]
        dsimp only
        rw [ite_eq_right hz]
      rw [hcs, show min (i + 1) prog.length = i + 1 by omega]
      exact hR'

private theorem map_eq_enter {R α β : Type*} {f : α → β} {op : PrimOp R α} {r : R} {a b : β}
    (h : op.map f = .enter r a b) : ∃ a' b', op = .enter r a' b' := by
  cases op with
  | enter r' s o =>
    simp only [PrimOp.map, PrimOp.enter.injEq] at h
    exact ⟨s, o, by rw [h.1]⟩
  | _ => simp [PrimOp.map] at h

private theorem decode_eq_enter {k a : ℕ} {od : OperationDescription} {r : Fin (k + 1)}
    {s o : Fin (a + 1)} (h : OperationDescription.decode k a od = .enter r s o) :
    r = ofNatSucc k od.2.1 := by
  obtain ⟨⟨_ | _ | _ | _ | _ | _ | t, ht⟩, rr, ss, oo⟩ := od
  · simp only [OperationDescription.decode, ↓reduceIte, PrimOp.enter.injEq] at h
    exact h.1.symm
  all_goals first | omega | simp [OperationDescription.decode] at h

-- No command simulating an instruction enters the designated right.
private theorem not_enter_halt {prog : List CounterInstr} {i : ℕ} {ins : CounterInstr}
    (hi : i < prog.length) (hj : instrReg ins < regBound prog) {d : CommandDescription}
    (hd : d ∈ instrDescs prog.length (regBound prog) i ins) {od : OperationDescription}
    (hod : od ∈ d.2.2) :
    od.2.1 ≤ prog.length + 1 + 2 * regBound prog ∧ od.2.1 ≠ prog.length + 1 := by
  cases ins with
  | inc j =>
    simp only [instrDescs, List.mem_singleton] at hd
    subst hd
    simp only [instrReg] at hj
    simp only [incDesc, List.mem_cons, List.not_mem_nil, or_false] at hod
    rcases hod with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (dsimp only; omega)
  | dec j =>
    simp only [instrDescs, List.mem_cons, List.not_mem_nil, or_false] at hd
    simp only [instrReg] at hj
    rcases hd with rfl | rfl
    · simp only [zeroDesc, List.mem_cons, List.not_mem_nil, or_false] at hod
      rcases hod with rfl | rfl
      all_goals (dsimp only; omega)
    · simp only [decDesc, List.mem_cons, List.not_mem_nil, or_false] at hod
      rcases hod with rfl | rfl | rfl | rfl
      all_goals (dsimp only; omega)
  | jz j q =>
    simp only [instrDescs, List.mem_cons, List.not_mem_nil, or_false] at hd
    simp only [instrReg] at hj
    rcases hd with rfl | rfl
    · simp only [zeroDesc, List.mem_cons, List.not_mem_nil, or_false] at hod
      rcases hod with rfl | rfl
      all_goals (dsimp only; omega)
    · simp only [posDesc, List.mem_cons, List.not_mem_nil, or_false] at hod
      rcases hod with rfl | rfl
      all_goals (dsimp only; omega)

-- If a configuration represents a state and leaks the designated right, that state has halted.
private theorem halted_of_leaks {prog : List CounterInstr}
    {Q : Configuration (Fin (maxRight prog + 1)) ℕ} {s : CounterState} (hQ : RepState prog Q s)
    {α : Command (Fin (maxRight prog + 1))} (hα : α ∈ (simSystem prog).commands)
    (h : α.Leaks (ofNatSucc (maxRight prog) (prog.length + 1)) Q) : prog.length ≤ s.pc := by
  obtain ⟨c, ch, hR⟩ := hQ
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hα)
  obtain ⟨x, hH, pre, op, post, hbody, Q₁, Q₂, -, hop, a, b, h₁, h₂⟩ := h
  have hop_mem : op ∈ (CommandDescription.decode (maxRight prog) d).body := by
    rw [hbody]
    exact List.mem_append_right _ List.mem_cons_self
  simp only [cmdDescs, List.mem_cons, List.mem_flatMap] at hd
  rcases hd with rfl | ⟨⟨ins, i⟩, hmem, hd⟩
  · exact le_pc_of_holds_haltDesc hR x hH
  exfalso
  rw [List.mk_mem_zipIdx_iff_getElem?] at hmem
  have hi : i < prog.length := (List.getElem?_eq_some_iff.1 hmem).1
  have hj : instrReg ins < regBound prog := instrReg_lt (List.mem_of_getElem? hmem)
  obtain ⟨od, hod, rfl⟩ := List.mem_map.1 hop_mem
  obtain ⟨a', b', he⟩ := map_eq_enter (hop.eq_enter_of_notMem_of_mem h₁ h₂)
  have hr := decode_eq_enter he
  obtain ⟨hle, hne⟩ := not_enter_halt hi hj hd hod
  have := congrArg Fin.val hr
  rw [val_ofNatSucc_maxRight (by omega), val_ofNatSucc_maxRight hle] at this
  exact hne this.symm

/-! #### The machine is simulated by runs of the commands -/

private theorem mem_simSystem {prog : List CounterInstr} {d : CommandDescription}
    (hd : d ∈ cmdDescs prog) :
    CommandDescription.decode (maxRight prog) d ∈ (simSystem prog).commands :=
  List.mem_toFinset.2 (List.mem_map_of_mem hd)

private theorem canReach_of_cmd {prog : List CounterInstr}
    {Q Q' : Configuration (Fin (maxRight prog + 1)) ℕ} {s : CounterState} (hQ : RepState prog Q s)
    (hpc : s.pc < prog.length) {d : CommandDescription} (hd : d ∈ cmdDescs prog)
    (x : Fin (CommandDescription.decode (maxRight prog) d).arity → ℕ)
    (hH : (CommandDescription.decode (maxRight prog) d).Holds x Q)
    (hrun : PrimOp.lts.MTr Q
      ((CommandDescription.decode (maxRight prog) d).body.map (PrimOp.map x)) Q') :
    ∃ Q', (simSystem prog).lts.CanReach Q Q' ∧ RepState prog Q' (counterStep prog s) :=
  ⟨Q', ⟨[⟨_, x⟩], LTS.MTr.single _ ⟨mem_simSystem hd, Or.inr ⟨hH, hrun⟩⟩⟩,
    (le_pc_or_rep_counterStep hQ hd x hH hrun).resolve_left (by omega)⟩

-- Every step of a running machine is simulated by a run of a command.
private theorem exists_canReach_counterStep {prog : List CounterInstr}
    {Q : Configuration (Fin (maxRight prog + 1)) ℕ}
    {s : CounterState} (hQ : RepState prog Q s) (hpc : s.pc < prog.length) :
    ∃ Q', (simSystem prog).lts.CanReach Q Q' ∧ RepState prog Q' (counterStep prog s) := by
  obtain ⟨c, ch, hR⟩ := id hQ
  rw [show min s.pc prog.length = s.pc from min_eq_left hpc.le] at hR
  obtain ⟨ins, hins⟩ : ∃ ins, prog[s.pc]? = some ins := ⟨_, List.getElem?_eq_getElem hpc⟩
  have hmem : (ins, s.pc) ∈ prog.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 hins
  have hj : instrReg ins < regBound prog := instrReg_lt (List.mem_of_getElem? hins)
  have hSO := hR.subjects_eq_objects
  have hc : c ∈ Q.subjects := hR.mem_of_mem (j := 0) (Nat.succ_pos _) (Or.inl rfl)
  have hctl : ∀ a b, ofNatSucc (maxRight prog) s.pc ∈ Q.matrix a b ↔ a = c ∧ b = c := by
    intro a b
    rw [hR.ctl_mem _ a b (by rw [val_ofNatSucc_maxRight (by omega)]; omega),
      val_ofNatSucc_maxRight (by omega)]
    simp only [true_and]
  -- The conditions of the zero and nonzero tests of register `j`.
  have hzero : ∀ j, j < regBound prog → s.regs j = 0 →
      ofNatSucc (maxRight prog) (prog.length + 2 + j) ∈ Q.matrix c c := by
    intro j hj hz
    have hch : ch j = [] := List.eq_nil_of_length_eq_zero ((hR.length_eq j hj).trans hz)
    exact (hR.top_mem _ c c j hj (val_ofNatSucc_maxRight (by omega))).2 ⟨rfl, by rw [hch]; rfl⟩
  have hpos : ∀ j, j < regBound prog → s.regs j ≠ 0 → ∃ t l, ch j = t :: l ∧
      ofNatSucc (maxRight prog) (prog.length + 2 + j) ∈ Q.matrix c t ∧
      ofNatSucc (maxRight prog) (prog.length + 2 + regBound prog + j) ∈
        Q.matrix (l.headD c) t := by
    intro j hj hz
    cases hch : ch j with
    | nil => exact absurd ((hR.length_eq j hj).symm.trans (by rw [hch]; rfl)) hz
    | cons t l =>
      refine ⟨t, l, rfl,
        (hR.top_mem _ c t j hj (val_ofNatSucc_maxRight (by omega))).2 ⟨rfl, by rw [hch]; rfl⟩,
        (hR.link_mem _ _ t j hj (val_ofNatSucc_maxRight (by omega))).2
          (by rw [hch]; exact Or.inl ⟨rfl, rfl⟩)⟩
  have hctlrun : ∀ (Q₀ : Configuration (Fin (maxRight prog + 1)) ℕ) (S : Set ℕ),
      Q₀.subjects = S → Q₀.objects = S → c ∈ S → ∀ q,
      ∃ Q', PrimOp.lts.MTr Q₀ [.delete (ofNatSucc (maxRight prog) s.pc) c c,
        .enter (ofNatSucc (maxRight prog) q) c c] Q' := by
    intro Q₀ S hS hO hcS q
    refine exists_mtr_of_enter_delete S _ Q₀ hS hO fun op hop ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact ⟨_, _, _, hcS, hcS, Or.inr rfl⟩
    · exact ⟨_, _, _, hcS, hcS, Or.inl rfl⟩
  cases ins with
  | inc j =>
    simp only [instrReg] at hj
    have hd : incDesc prog.length (regBound prog) s.pc j ∈ cmdDescs prog :=
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, hmem, List.mem_singleton_self _⟩)
    obtain ⟨n, hn⟩ := Q.objects_finite.exists_notMem
    have ht : (ch j).headD c ∈ Q.subjects := hR.mem_of_mem hj (headD_eq_or_mem c (ch j))
    obtain ⟨Q₁, h₁⟩ := PrimOp.exists_yields_createSubject Q hn
    obtain ⟨-, hS₁, hO₁, -⟩ := PrimOp.mem_matrix_of_createSubject h₁
    have hn' : n ∈ insert n Q.subjects := Set.mem_insert _ _
    have ht' := Set.mem_insert_of_mem n ht
    have hc' := Set.mem_insert_of_mem n hc
    obtain ⟨Q', h'⟩ := exists_mtr_of_enter_delete (insert n Q.subjects)
      [.enter (ofNatSucc (maxRight prog) (prog.length + 2 + regBound prog + j))
          ((ch j).headD c) n,
        .delete (ofNatSucc (maxRight prog) (prog.length + 2 + j)) c ((ch j).headD c),
        .enter (ofNatSucc (maxRight prog) (prog.length + 2 + j)) c n,
        .delete (ofNatSucc (maxRight prog) s.pc) c c,
        .enter (ofNatSucc (maxRight prog) (s.pc + 1)) c c] Q₁ hS₁ (by rw [hO₁, hSO])
      (by
        intro op hop
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, _, _, ht', hn', Or.inl rfl⟩
        · exact ⟨_, _, _, hc', ht', Or.inr rfl⟩
        · exact ⟨_, _, _, hc', hn', Or.inl rfl⟩
        · exact ⟨_, _, _, hc', hc', Or.inr rfl⟩
        · exact ⟨_, _, _, hc', hc', Or.inl rfl⟩)
    have hc₁ : ofNatSucc (maxRight prog) s.pc ∈ Q.matrix c c := (hctl c c).2 ⟨rfl, rfl⟩
    have ht₁ : ofNatSucc (maxRight prog) (prog.length + 2 + j) ∈ Q.matrix c ((ch j).headD c) :=
      (hR.top_mem _ c _ j hj (val_ofNatSucc_maxRight (by omega))).2 ⟨rfl, rfl⟩
    exact canReach_of_cmd hQ hpc hd ![c, (ch j).headD c, n]
      (List.forall_mem_cons.2 ⟨hc₁, List.forall_mem_cons.2 ⟨ht₁, List.forall_mem_nil _⟩⟩)
      (.stepL h₁ h')
  | dec j =>
    simp only [instrReg] at hj
    by_cases hz : s.regs j = 0
    · have hd : zeroDesc prog.length s.pc j (s.pc + 1) ∈ cmdDescs prog :=
        List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, hmem, List.mem_cons_self⟩)
      obtain ⟨Q', h'⟩ := hctlrun Q Q.subjects rfl hSO.symm hc (s.pc + 1)
      exact canReach_of_cmd hQ hpc hd ![c, c, c] (List.forall_mem_cons.2 ⟨(hctl c c).2 ⟨rfl, rfl⟩,
        List.forall_mem_cons.2 ⟨hzero j hj hz, List.forall_mem_nil _⟩⟩) h'
    · have hd : decDesc prog.length (regBound prog) s.pc j ∈ cmdDescs prog :=
        List.mem_cons_of_mem _
          (List.mem_flatMap.2 ⟨_, hmem, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      obtain ⟨t, l, hch, h₂, h₃⟩ := hpos j hj hz
      have hl : l.headD c ∈ Q.subjects := by
        rcases headD_eq_or_mem c l with h | h
        · rw [h]
          exact hc
        · exact hR.mem_of_mem hj (Or.inr (by rw [hch]; exact List.mem_cons_of_mem _ h))
      have htS : t ∈ Q.subjects := hR.mem_of_mem hj (Or.inr (by rw [hch]; exact List.mem_cons_self))
      have htc : t ≠ c := fun h ↦ hR.notMem j hj (by rw [hch, h]; exact List.mem_cons_self)
      obtain ⟨Q₁, h₁⟩ := PrimOp.exists_yields_enter
        (ofNatSucc (maxRight prog) (prog.length + 2 + j)) Q hc (hSO ▸ hl)
      obtain ⟨hS₁, hO₁, -⟩ := PrimOp.mem_matrix_of_enter h₁
      obtain ⟨Q₂, h₂'⟩ := PrimOp.exists_yields_destroySubject (s := t) Q₁ (hS₁ ▸ htS)
      obtain ⟨hS₂, hO₂, -⟩ := PrimOp.mem_matrix_of_destroySubject h₂'
      obtain ⟨Q', h'⟩ := hctlrun Q₂ (Q.subjects \ {t}) (by rw [hS₂, hS₁])
        (by rw [hO₂, hO₁, hSO]) ⟨hc, fun h ↦ htc h.symm⟩ (s.pc + 1)
      exact canReach_of_cmd hQ hpc hd ![c, l.headD c, t] (List.forall_mem_cons.2
        ⟨(hctl c c).2 ⟨rfl, rfl⟩, List.forall_mem_cons.2 ⟨h₂, List.forall_mem_cons.2
          ⟨h₃, List.forall_mem_nil _⟩⟩⟩) (.stepL h₁ (.stepL h₂' h'))
  | jz j q =>
    simp only [instrReg] at hj
    by_cases hz : s.regs j = 0
    · have hd : zeroDesc prog.length s.pc j (min q prog.length) ∈ cmdDescs prog :=
        List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, hmem, List.mem_cons_self⟩)
      obtain ⟨Q', h'⟩ := hctlrun Q Q.subjects rfl hSO.symm hc (min q prog.length)
      exact canReach_of_cmd hQ hpc hd ![c, c, c] (List.forall_mem_cons.2 ⟨(hctl c c).2 ⟨rfl, rfl⟩,
        List.forall_mem_cons.2 ⟨hzero j hj hz, List.forall_mem_nil _⟩⟩) h'
    · have hd : posDesc prog.length (regBound prog) s.pc j ∈ cmdDescs prog :=
        List.mem_cons_of_mem _
          (List.mem_flatMap.2 ⟨_, hmem, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      obtain ⟨t, l, -, h₂, h₃⟩ := hpos j hj hz
      obtain ⟨Q', h'⟩ := hctlrun Q Q.subjects rfl hSO.symm hc (s.pc + 1)
      exact canReach_of_cmd hQ hpc hd ![c, l.headD c, t] (List.forall_mem_cons.2
        ⟨(hctl c c).2 ⟨rfl, rfl⟩, List.forall_mem_cons.2 ⟨h₂, List.forall_mem_cons.2
          ⟨h₃, List.forall_mem_nil _⟩⟩⟩) h'

-- A configuration representing a halted state leaks the designated right.
private theorem leaks_of_halted {prog : List CounterInstr}
    {Q : Configuration (Fin (maxRight prog + 1)) ℕ} {s : CounterState} (hQ : RepState prog Q s)
    (hpc : prog.length ≤ s.pc) :
    (simSystem prog).Leaks (ofNatSucc (maxRight prog) (prog.length + 1)) Q := by
  obtain ⟨c, ch, hR⟩ := hQ
  have hc : c ∈ Q.subjects := hR.mem_of_mem (j := 0) (Nat.succ_pos _) (Or.inl rfl)
  obtain ⟨Q₂, h₂⟩ := PrimOp.exists_yields_enter (ofNatSucc (maxRight prog) (prog.length + 1)) Q hc
    (hR.subjects_eq_objects ▸ hc)
  have hL : ofNatSucc (maxRight prog) prog.length ∈ Q.matrix c c :=
    (hR.ctl_mem _ c c (by rw [val_ofNatSucc_maxRight (by omega)])).2
      ⟨by rw [val_ofNatSucc_maxRight (by omega)]; omega, rfl, rfl⟩
  exact ⟨_, mem_simSystem (List.mem_cons_self (a := haltDesc prog.length)), fun _ ↦ c,
    List.forall_mem_cons.2 ⟨hL, List.forall_mem_nil _⟩, [], _, [], rfl, Q, Q₂, .refl, h₂, c, c,
    hR.halt_mem _ c c (val_ofNatSucc_maxRight (by omega)),
    ((PrimOp.mem_matrix_of_enter h₂).2.2 c c _).2 (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-! #### The initial configuration -/

private def chain : ℕ → List ℕ
  | 0 => []
  | m + 1 => (m + 1) :: chain m

private theorem mem_chain {a : ℕ} : ∀ {x : ℕ}, a ∈ chain x ↔ 0 < a ∧ a ≤ x
  | 0 => by simp only [chain, List.not_mem_nil, false_iff]; omega
  | x + 1 => by rw [chain, List.mem_cons, mem_chain]; omega

private theorem length_chain : ∀ x, (chain x).length = x
  | 0 => rfl
  | x + 1 => by rw [chain, List.length_cons, length_chain x]

private theorem nodup_chain : ∀ x, (chain x).Nodup
  | 0 => List.nodup_nil
  | x + 1 => List.nodup_cons.2 ⟨fun h ↦ by have := (mem_chain.1 h).2; omega, nodup_chain x⟩

private theorem headD_chain (x : ℕ) : (chain x).headD 0 = x := by
  cases x <;> rfl

private theorem link_chain {a b : ℕ} : ∀ {x : ℕ}, Link 0 (chain x) a b ↔ a + 1 = b ∧ b ≤ x
  | 0 => by simp only [chain, Link, false_iff]; omega
  | x + 1 => by rw [chain, Link, headD_chain, link_chain]; omega

private theorem mem_initDesc_matrix {k L B x a b : ℕ} (hB : 0 < B) (hk : L + 1 + 2 * B ≤ k)
    (r : Fin (k + 1)) :
    r ∈ (ConfigurationDescription.decode k (initDesc L B x)).matrix a b ↔
      (a = 0 ∧ b = 0 ∧ r.val = 0) ∨ (a = 0 ∧ b = x ∧ r.val = L + 2) ∨
        (∃ j < B - 1, a = 0 ∧ b = 0 ∧ r.val = L + 3 + j) ∨
          (a + 1 = b ∧ b ≤ x ∧ r.val = L + 2 + B) := by
  simp only [ConfigurationDescription.decode, initDesc, Set.mem_ofPred_eq, List.mem_range,
    List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨-, -, t, ht, rfl, rfl, rfl⟩
    rcases ht with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨m, hm, rfl⟩
    · exact Or.inl ⟨rfl, rfl, val_ofNatSucc (by dsimp only; omega)⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, val_ofNatSucc (by dsimp only; omega)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl, val_ofNatSucc (by dsimp only; omega)⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨rfl, by dsimp only; omega, val_ofNatSucc (by dsimp only; omega)⟩))
  · rintro (⟨rfl, rfl, hr⟩ | ⟨rfl, rfl, hr⟩ | ⟨j, hj, rfl, rfl, hr⟩ | ⟨rfl, hb, hr⟩)
    · exact ⟨⟨by omega, by omega⟩, by omega, _, Or.inl rfl, rfl, rfl,
        Fin.ext (by rw [val_ofNatSucc (by dsimp only; omega), hr])⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, _, Or.inr (Or.inl rfl), rfl, rfl,
        Fin.ext (by rw [val_ofNatSucc (by dsimp only; omega), hr])⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, _, Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)), rfl, rfl,
        Fin.ext (by rw [val_ofNatSucc (by dsimp only; omega), hr])⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, _, Or.inr (Or.inr (Or.inr ⟨a, by omega, rfl⟩)),
        rfl, rfl, Fin.ext (by rw [val_ofNatSucc (by dsimp only; omega), hr])⟩

private theorem rep_init (prog : List CounterInstr) (x : ℕ) :
    RepState prog (ConfigurationDescription.decode (maxRight prog)
      (initDesc prog.length (regBound prog) x)) (counterInit [x]) := by
  have hB : 0 < regBound prog := Nat.succ_pos _
  have hk : prog.length + 1 + 2 * regBound prog ≤ maxRight prog := le_rfl
  have hnames : ∀ a, a < x + 1 ↔ a = 0 ∨ ∃ j < regBound prog,
      a ∈ (if j = 0 then chain x else []) := by
    intro a
    constructor
    · intro ha
      rcases Nat.eq_zero_or_pos a with h | h
      · exact Or.inl h
      · exact Or.inr ⟨0, hB, by rw [ite_eq_left rfl, mem_chain]; omega⟩
    · rintro (h | ⟨j, -, hj⟩)
      · omega
      · rcases j with _ | j
        · rw [ite_eq_left rfl, mem_chain] at hj
          omega
        · simp at hj
  refine ⟨0, fun j ↦ if j = 0 then chain x else [], ?_⟩
  rw [show min (counterInit [x]).pc prog.length = 0 from Nat.zero_min _]
  refine ⟨Nat.zero_le _, fun j _ ↦ ?_, fun j _ ↦ ?_, fun j _ ↦ ?_,
    fun j _ j' _ a ha ha' ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun r a b hr ↦ ?_,
    fun r a b hr ↦ ?_, fun r a b j hj hr ↦ ?_, fun r a b j hj hr ↦ ?_⟩
  · rcases j with _ | j
    · simp [counterInit, length_chain]
    · simp [counterInit]
  · rcases j with _ | j
    · simpa using nodup_chain x
    · simp
  · rcases j with _ | j
    · simp [mem_chain]
    · simp
  · rcases j with _ | j <;> rcases j' with _ | j'
    · rfl
    · simp at ha'
    · simp at ha
    · simp at ha
  · simp only [ConfigurationDescription.decode, initDesc, Set.mem_ofPred_eq, List.mem_range,
      and_self]
    exact hnames a
  · simp only [ConfigurationDescription.decode, initDesc, Set.mem_ofPred_eq, List.mem_range]
    exact hnames a
  · rw [mem_initDesc_matrix hB hk]
    constructor
    · rintro (⟨h₁, h₂, h₃⟩ | ⟨-, -, h⟩ | ⟨j, -, -, -, h⟩ | ⟨-, -, h⟩)
      · exact ⟨h₃, h₁, h₂⟩
      all_goals omega
    · rintro ⟨h₁, h₂, h₃⟩
      exact Or.inl ⟨h₂, h₃, h₁⟩
  · rw [mem_initDesc_matrix hB hk]
    rintro (⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨j, -, -, -, h⟩ | ⟨-, -, h⟩) <;> omega
  · rw [mem_initDesc_matrix hB hk]
    rcases j with _ | j
    · rw [ite_eq_left rfl, headD_chain]
      constructor
      · rintro (⟨-, -, h⟩ | ⟨h₁, h₂, -⟩ | ⟨j, -, -, -, h⟩ | ⟨-, -, h⟩)
        · omega
        · exact ⟨h₁, h₂⟩
        · omega
        · omega
      · rintro ⟨h₁, h₂⟩
        exact Or.inr (Or.inl ⟨h₁, h₂, by omega⟩)
    · rw [ite_eq_right (Nat.succ_ne_zero j), List.headD_nil]
      constructor
      · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨j', -, h₁, h₂, -⟩ | ⟨-, -, h⟩)
        · omega
        · omega
        · exact ⟨h₁, h₂⟩
        · omega
      · rintro ⟨h₁, h₂⟩
        exact Or.inr (Or.inr (Or.inl ⟨j, by omega, h₁, h₂, by omega⟩))
  · rw [mem_initDesc_matrix hB hk]
    rcases j with _ | j
    · rw [ite_eq_left rfl, link_chain]
      constructor
      · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨j, hj', -, -, h⟩ | ⟨h₁, h₂, -⟩)
        · omega
        · omega
        · omega
        · exact ⟨h₁, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂, by omega⟩))
    · rw [ite_eq_right (Nat.succ_ne_zero j)]
      simp only [Link, iff_false]
      rintro (⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨j', hj', -, -, h⟩ | ⟨-, -, h⟩) <;> omega

/-! #### Safety and halting -/

private theorem exists_canReach_counterExecN (prog : List CounterInstr) (x : ℕ) : ∀ t, ∃ Q,
    (simSystem prog).lts.CanReach (ConfigurationDescription.decode (maxRight prog)
      (initDesc prog.length (regBound prog) x)) Q ∧
      RepState prog Q (counterExecN prog t (counterInit [x]))
  | 0 => ⟨_, LTS.CanReach.refl _ _, rep_init prog x⟩
  | t + 1 => by
    obtain ⟨Q, hQ, hR⟩ := exists_canReach_counterExecN prog x t
    by_cases hpc : prog.length ≤ (counterExecN prog t (counterInit [x])).pc
    · rw [counterExecN_stable hpc]
      exact ⟨Q, hQ, hR⟩
    · obtain ⟨Q', hQ', hR'⟩ := exists_canReach_counterStep hR (by omega)
      rw [counterExecN_add]
      exact ⟨Q', hQ.trans hQ', hR'⟩

private theorem rep_or_halted_of_mTr {prog : List CounterInstr} {x : ℕ}
    {Q Q' : Configuration (Fin (maxRight prog + 1)) ℕ}
    {μs : List (Σ α : Command (Fin (maxRight prog + 1)), Fin α.arity → ℕ)}
    (h : (simSystem prog).lts.MTr Q μs Q') :
    ((∃ t, RepState prog Q (counterExecN prog t (counterInit [x]))) ∨
        ∃ t, prog.length ≤ (counterExecN prog t (counterInit [x])).pc) →
      (∃ t, RepState prog Q' (counterExecN prog t (counterInit [x]))) ∨
        ∃ t, prog.length ≤ (counterExecN prog t (counterInit [x])).pc := by
  induction h with
  | refl => exact id
  | @stepL Q₁ μ Q₂ μs Q₃ htr _ ih =>
    refine fun hinv ↦ ih ?_
    rcases hinv with ⟨t, hR⟩ | hh
    · rcases μ with ⟨α, y⟩
      obtain ⟨hα, hY⟩ := htr
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hα)
      rcases hY with ⟨-, rfl⟩ | ⟨hH, hrun⟩
      · exact Or.inl ⟨t, hR⟩
      · rcases le_pc_or_rep_counterStep hR hd y hH hrun with hpc | hR'
        · exact Or.inr ⟨t, hpc⟩
        · exact Or.inl ⟨t + 1, by rw [counterExecN_add]; exact hR'⟩
    · exact Or.inr hh

private theorem unsafe_iff (prog : List CounterInstr) (x : ℕ) :
    (simSystem prog).Unsafe (ofNatSucc (maxRight prog) (prog.length + 1))
        (ConfigurationDescription.decode (maxRight prog)
          (initDesc prog.length (regBound prog) x)) ↔
      ∃ t, prog.length ≤ (counterExecN prog t (counterInit [x])).pc := by
  constructor
  · rintro ⟨Q, ⟨μs, hmtr⟩, α, hα, hleak⟩
    rcases rep_or_halted_of_mTr hmtr (Or.inl ⟨0, rep_init prog x⟩) with ⟨t, hR⟩ | hh
    · exact ⟨t, halted_of_leaks hR hα hleak⟩
    · exact hh
  · rintro ⟨t, ht⟩
    obtain ⟨Q, hQ, hR⟩ := exists_canReach_counterExecN prog x t
    exact ProtectionSystem.Unsafe.of_canReach hQ
      (ProtectionSystem.Leaks.unsafe (leaks_of_halted hR ht))

private theorem primrec_safetyInputOf (prog : List CounterInstr) :
    Primrec (safetyInputOf prog) := by
  have hr : Primrec fun x : ℕ ↦ List.range (x + 1) := Primrec.list_range.comp Primrec.succ
  have he : Primrec fun x : ℕ ↦ ((0, 0, 0) : ℕ × ℕ × ℕ) :: (0, x, prog.length + 2) ::
      ((List.range (regBound prog - 1)).map (fun j ↦ (0, 0, prog.length + 3 + j)) ++
        (List.range x).map fun m ↦ (m, m + 1, prog.length + 2 + regBound prog)) :=
    Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 0) (Primrec.pair Primrec.id (Primrec.const _)))
      (Primrec.list_append.comp (Primrec.const _) (Primrec.list_map Primrec.list_range
        (Primrec.pair Primrec.snd (Primrec.pair (Primrec.succ.comp Primrec.snd)
          (Primrec.const _))).to₂)))
  exact Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _)
    (Primrec.pair (Primrec.pair hr (Primrec.pair hr he)) (Primrec.const _)))

/-- **Safety is undecidable for protection systems.** No multi-stack Turing machine decides
whether the given finite initial configuration of the given protection system is safe for
the designated generic right. Safety is exactly the negation of `ProtectionSystem.Unsafe`,
including leaks within executable command prefixes and absence of the right immediately
before its entry.

The input uses the standard primitive-recursive encodings of finite products, lists,
natural numbers, and `Fin 6`; its interpretation is the explicit finite syntax above.
Each input has a finite nonempty right alphabet `Fin (k + 1)`, and names are natural numbers,
so fresh subjects and objects are unbounded. Commands have positive arity; a zero-arity
command has no tests or operations and can be omitted without affecting safety.

Source: M. A. Harrison, W. L. Ruzzo and J. D. Ullman, "Protection in operating systems",
*Communications of the ACM* 19(8):461–471, 1976, Theorem 2. Its halting-problem reduction
uses the undecidability formalized by `Cslib.Decidability.not_tm2Decidable_halts`. -/
theorem not_tm2Decidable_safety : ¬Cslib.Decidability.TM2Decidable SafetyInput.Safe := by
  intro h
  obtain ⟨prog, hprog⟩ := exists_not_tm2Decidable_dom_counterEval
  refine hprog (tm2Decidable_of_manyOneReducible
    ⟨safetyInputOf prog, (primrec_safetyInputOf prog).to_comp, fun x ↦ ?_⟩ h.not)
  change (counterEval prog [x]).Dom ↔ ¬(safetyInputOf prog x).Safe
  rw [counterEval_dom_iff, ← unsafe_iff prog x]
  exact Classical.not_not.symm

end Cslib.Security.AccessControl.HRU
