/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Serializability
public import CSLibExt.Complexity.NPComplete.MultiversionSerializabilityDefs
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Data.List.GetD

/-!
# Multiversion histories with terminal events

An event is either a data access occurrence or a transaction's terminal event.
The strict parts of two partial orders record program order and history order.
Version labels keep the producing transaction, while the events retain their identities.
-/

@[expose] public section

namespace Cslib.Databases.MultiversionHistory

open Sum

/-- A family of $n$ transactions on items of type $X$, with finite data occurrences $E$.
Each occurrence has a distinct operation record. An occurrence identifier distinguishes
repeated reads and need not reflect any ordering. There is one terminal slot per transaction.
Its Boolean tag selects commit or abort. The strict internal order compares events only
within one transaction and puts its terminal after every data access. Each transaction
writes a given item at most once.

Source: [P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery
in Database Systems* (authors' free edition, Section 5.2, pp. 146–147, definition of a
complete multiversion history, the following paragraph, and the initialization
footnote)][bernstein1987concurrency] (not read; unverified). -/
structure Transactions (n : ℕ) (X E : Type*) [Finite E] where
  /-- The operations indexed by occurrence. -/
  op : E ↪ Op n X
  /-- The terminal tag is true for commit and false for abort. -/
  commit : Fin n → Bool
  /-- The strict part is the union of the transaction orders. -/
  internal : PartialOrder (E ⊕ Fin n)
  /-- No internal comparison crosses transactions. -/
  same : ∀ a b, internal.lt a b →
    Sum.elim (fun e ↦ (op e).txn) id a = Sum.elim (fun e ↦ (op e).txn) id b
  /-- The terminal follows all operations of its transaction. -/
  last : ∀ e, internal.lt (inl e) (inr (op e).txn)
  /-- Two writes by the same transaction to the same item coincide. -/
  once : ∀ e f, (op e).access = .write → (op f).access = .write →
    (op e).txn = (op f).txn → (op e).item = (op f).item → e = f

variable {n m : ℕ} {X E : Type*} [Finite E]

/-- A complete history orders the same events as the transaction family, after labeling
each data access with the version created by its source write. Every read has a strictly
earlier producer, including reads of initial versions supplied by an ordinary initializing
transaction. An internally preceding write of the item forces a read of that write.
A committed reader of another transaction's version must commit after its producer.

Source: [P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery
in Database Systems* (authors' free edition, Section 5.2, pp. 146–147, definition of a
complete multiversion history, the following paragraph, and the initialization
footnote)][bernstein1987concurrency] (not read; unverified). -/
structure Complete (T : Transactions n X E) where
  /-- Its strict part orders the translated event occurrences. -/
  order : PartialOrder (E ⊕ Fin n)
  /-- Each internal order is preserved. -/
  preserves : ∀ a b, T.internal.lt a b → order.lt a b
  /-- The producer of each version, indexed by occurrence. -/
  source : E → E
  /-- A producer is a write. -/
  writes : ∀ e, (T.op (source e)).access = .write
  /-- The version belongs to the accessed item. -/
  item : ∀ e, (T.op (source e)).item = (T.op e).item
  /-- Each write creates its own version. -/
  self : ∀ e, (T.op e).access = .write → source e = e
  /-- A read follows its source in the history. -/
  earlier : ∀ r, (T.op r).access = .read → order.lt (inl (source r)) (inl r)
  /-- The prior own write condition uses the internal order. -/
  own : ∀ w r, (T.op w).access = .write → (T.op r).access = .read →
    (T.op w).item = (T.op r).item → T.internal.lt (inl w) (inl r) → source r = w
  /-- A foreign producer commits before a committed reader. -/
  commits : ∀ r, (T.op r).access = .read → (T.op (source r)).txn ≠ (T.op r).txn →
    T.commit (T.op r).txn = true →
    T.commit (T.op (source r)).txn = true ∧
      order.lt (inr (T.op (source r)).txn) (inr (T.op r).txn)

variable {T : Transactions n X E}

/-- Attach the source transaction to the item of each operation. The transaction,
step and access are unchanged, as are all terminal slots with their original tags. -/
def Complete.translate (H : Complete T) : E ⊕ Fin n → Op n (X × Fin n) ⊕ Fin n :=
  Sum.map (fun e ↦ ⟨(T.op e).txn, (T.op e).step, (T.op e).access,
    (T.op e).item, (T.op (H.source e)).txn⟩) id

/-- Translation keeps occurrences distinct, including reads of the same version. -/
theorem Complete.translate_injective (H : Complete T) : Function.Injective H.translate := by
  apply Sum.map_injective.mpr
  refine ⟨fun a b h ↦ T.op.injective ?_, Function.injective_id⟩
  exact congrArg (fun op : Op n (X × Fin n) ↦
    (⟨op.txn, op.step, op.access, op.item.1⟩ : Op n X)) h

/-- A write by transaction $i$ to $x$ creates the version $(x,i)$. -/
theorem Complete.translate_write (H : Complete T) (w : E) (hw : (T.op w).access = .write) :
    H.translate (inl w) =
      inl ⟨(T.op w).txn, (T.op w).step, .write, (T.op w).item, (T.op w).txn⟩ := by
  simp [translate, hw, H.self w hw]

/-- A history is a complete history restricted to a lower set of events, retaining
every predecessor. On this subtype the order and the translated labels are inherited.

Source: [P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery
in Database Systems* (authors' free edition, Section 5.2, pp. 146–147, definition of a
complete multiversion history, the following paragraph, and the initialization
footnote)][bernstein1987concurrency] (not read; unverified). -/
abbrev History (H : Complete T) := @LowerSet (E ⊕ Fin n) H.order.toLE

namespace History

variable {H : Complete T} (K : History H)

/-- The retained events of the complete history. -/
abbrev events : Set (E ⊕ Fin n) := @LowerSet.carrier _ H.order.toLE K

/-- The order induced by the complete history on the retained occurrences. -/
abbrev order : PartialOrder K.events := by
  letI := H.order
  infer_instance

/-- A transaction is committed precisely when its commit event is present. -/
def Committed (i : Fin n) : Prop := inr i ∈ K.events ∧ T.commit i = true

/-- A transaction is aborted precisely when its abort event is present. -/
def Aborted (i : Fin n) : Prop := inr i ∈ K.events ∧ T.commit i = false

/-- The terminal slot is present exactly for committed or aborted transactions. -/
theorem terminal_mem_iff (i : Fin n) :
    inr i ∈ K.events ↔ K.Committed i ∨ K.Aborted i := by
  cases h : T.commit i <;> simp [Committed, Aborted, h]

/-- A transaction cannot be both committed and aborted. -/
theorem not_aborted_of_committed {i : Fin n} (hc : K.Committed i) : ¬ K.Aborted i :=
  fun ha ↦ Bool.noConfusion (hc.2.symm.trans ha.2)

private theorem predecessor {e f : E ⊕ Fin n} (h : H.order.lt e f) (hf : f ∈ K.events) :
    e ∈ K.events :=
  (@isLowerSet_iff_forall_lt _ H.order _).mp (@LowerSet.lower' _ H.order.toLE K) h hf

/-- A retained read has exactly one retained write of its version, and that write
precedes the read in the restricted history. -/
theorem existsUnique_producer (r : E) (hr : (T.op r).access = .read)
    (hmem : inl r ∈ K.events) :
    ∃! w, (T.op w).access = .write ∧ (T.op w).item = (T.op r).item ∧
      (T.op w).txn = (T.op (H.source r)).txn ∧
        ∃ hw : inl w ∈ K.events, K.order.lt ⟨inl w, hw⟩ ⟨inl r, hmem⟩ := by
  have hp := H.earlier r hr
  have hw := K.predecessor hp hmem
  refine ⟨H.source r, ⟨H.writes r, H.item r, rfl, hw, hp⟩, ?_⟩
  rintro w ⟨ha, hi, ht, _⟩
  exact T.once w _ ha (H.writes r) ht (hi.trans (H.item r).symm)

/-- For any read of a committed transaction its producer is committed as well. -/
theorem committed_source (r : E) (hr : (T.op r).access = .read)
    (hc : K.Committed (T.op r).txn) : K.Committed (T.op (H.source r)).txn := by
  by_cases eq : (T.op (H.source r)).txn = (T.op r).txn
  · rwa [eq]
  obtain ⟨ht, hp⟩ := H.commits r hr eq hc.2
  exact ⟨K.predecessor hp hc.1, ht⟩

end History

section Schedule

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability

/-- List the data actions of a family on natural-numbered items in the positions given
by a bijection. Terminals are omitted and repeated accesses retain separate positions. -/
def Transactions.schedule (T : Transactions n ℕ E) (p : E ≃ Fin m) : Schedule :=
  List.ofFn fun k ↦
    let a := T.op (p.symm k)
    (a.txn.val, a.item, decide (a.access = .write))

/-- Assign each valid position its producer's position. Only out-of-range positions
receive no value. -/
def Complete.assignment {T : Transactions n ℕ E} (H : Complete T) (p : E ≃ Fin m)
    (k : ℕ) : Option ℕ :=
  if h : k < m then some (p (H.source (p.symm ⟨k, h⟩))).val else none

variable {T : Transactions n ℕ E} (H : Complete T) (p : E ≃ Fin m)

private theorem action_schedule (T : Transactions n ℕ E) (e : E) :
    action (T.schedule p) (p e).val =
      ((T.op e).txn.val, (T.op e).item, decide ((T.op e).access = .write)) := by
  unfold action Transactions.schedule
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp

/-- On natural-numbered items and any bijective numbering of data occurrences, the
producer assignment is a schedule interpretation exactly when the position of each
read follows that of its producer. -/
theorem Complete.isInterpretation_iff :
    IsInterpretation (T.schedule p) (H.assignment p) ↔
      ∀ r, (T.op r).access = .read → p (H.source r) < p r := by
  have atPos (r : E) : H.assignment p (p r).val = some (p (H.source r)).val := by
    simp [assignment]
  constructor
  · intro h r hr
    exact (h (p r).val (by simp [Transactions.schedule])
      (by simp [action_schedule, hr]) _ (atPos r)).1
  · intro h k hk
    have hm : k < m := by simpa [Transactions.schedule] using hk
    obtain ⟨r, hr⟩ := p.surjective ⟨k, hm⟩
    rw [← show (p r).val = k from congrArg Fin.val hr, atPos, action_schedule]
    intro hread q hq
    have ha : (T.op r).access = .read := by
      cases he : (T.op r).access <;> simp [he] at hread ⊢
    obtain rfl := Option.some.inj hq
    rw [action_schedule]
    exact ⟨h r ha, by simp [H.writes], H.item r⟩

/-- Any numbering of the data accesses respecting history order gives a schedule
interpretation using actual producers for all reads of natural-numbered items. -/
theorem Complete.isInterpretation_of_order
    (hp : ∀ e f, H.order.lt (inl e) (inl f) → p e < p f) :
    IsInterpretation (T.schedule p) (H.assignment p) :=
  (H.isInterpretation_iff p).mpr fun r hr ↦ hp _ _ (H.earlier r hr)

end Schedule

end Cslib.Databases.MultiversionHistory
