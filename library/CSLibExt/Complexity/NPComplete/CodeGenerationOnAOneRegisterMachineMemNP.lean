/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachineDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.List.Nodup
import Mathlib.Order.WellFounded
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Code generation on a one-register machine belongs to NP

Neither the vertex count nor the instruction budget is a unary bound. Only nonleaves need
computing: in dependency order, three instructions per nonleaf suffice. A shorter budget can
be met on a yes-instance by using the given program itself.

A row records the instruction tag and the vertex in the register just afterwards. Prior STORE
rows describe memory apart from leaves. Every nonleaf must occur in the trace: on a DAG this
follows from computing the roots, and conversely, a legal trace covering all nonleaves rules
out cycles. Thus the verifier needs neither a separate acyclicity algorithm nor a loop over
isolated vertices.

The certificate also supplies a table of positions for the arc list and the program. Checking
that each positive position has a predecessor (witnessed by the length of a list) prevents a
missing row from escaping inspection. The table and trace together use at most
`256 * (x.length + 1) ^ 2` bits on a suitable witness for each yes-input `x`. The verifier uses
`FrameLoop` on the original input, so even noncanonical numerals are compared by value.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Instance := CodeGenerationOnAOneRegisterMachineInstance
private abbrev Rows := List (ℕ × ℕ)
private abbrev Table := List (ℕ × List ℕ)
private abbrev Cert := Table × Rows

private def leaf (E : Rows) (v : ℕ) : Prop := ∀ a ∈ E, a.1 = v → False
private def root (E : Rows) (v : ℕ) : Prop := ∀ a ∈ E, a.2 = v → False
private def initial (i : Instance) : MachineState i.1 :=
  (none, {v | ∀ w, ¬ (Graph i).Adj v w})

private def bounded (i : Instance) : Prop := ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1

private theorem leaf_iff {i : Instance} (hb : bounded i) (v : Fin i.1) :
    leaf i.2.1 v ↔ ∀ w, ¬ (Graph i).Adj v w := by
  constructor
  · exact fun h w hw => h (v, w) hw rfl
  · rintro h ⟨a, b⟩ he rfl
    exact h ⟨b, (hb _ he).2⟩ he

private theorem root_iff {i : Instance} (hb : bounded i) (v : Fin i.1) :
    root i.2.1 v ↔ ∀ w, ¬ (Graph i).Adj w v := by
  constructor
  · exact fun h w hw => h (w, v) hw rfl
  · rintro h ⟨a, b⟩ he rfl
    exact h ⟨a, (hb _ he).1⟩ he

private def degree (E : Rows) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, a.1 = b.1 → a.1 = c.1 →
    a.2 = b.2 ∨ a.2 = c.2 ∨ b.2 = c.2

private theorem degree_iff {i : Instance} (hb : bounded i) :
    degree i.2.1 ↔ ∀ v, {u | (Graph i).Adj v u}.ncard ≤ 2 := by
  constructor
  · intro h v
    apply le_of_not_gt
    rw [Set.two_lt_ncard_iff]
    rintro ⟨a, b, c, ha, hbb, hc, hab, hac, hbc⟩
    rcases h (v, a) ha (v, b) hbb (v, c) hc rfl rfl with e | e | e
    · exact hab (Fin.ext e)
    · exact hac (Fin.ext e)
    · exact hbc (Fin.ext e)
  · rintro h ⟨v, a⟩ ha ⟨w, b⟩ hbb ⟨x, c⟩ hc hv hw
    change v = w at hv
    change v = x at hw
    subst w x
    by_contra! hn
    apply (not_lt.mpr (h ⟨v, (hb _ ha).1⟩))
    rw [Set.two_lt_ncard_iff]
    exact ⟨⟨a, (hb _ ha).2⟩, ⟨b, (hb _ hbb).2⟩, ⟨c, (hb _ hc).2⟩,
      ha, hbb, hc, fun e => hn.1 (congrArg Fin.val e), fun e => hn.2.1 (congrArg Fin.val e),
      fun e => hn.2.2 (congrArg Fin.val e)⟩

/-! ### A short computation when the budget is large -/

private def run (i : Instance) (s : MachineState i.1) (n : ℕ) (t : ℕ → MachineState i.1) : Prop :=
  t 0 = s ∧ ∀ j < n, ∃ a, Step i (t j) a (t (j + 1))

private theorem prepend {i : Instance} {s s' : MachineState i.1} {a : Instruction i.1}
    {n : ℕ} {t : ℕ → MachineState i.1} (ha : Step i s a s') (ht : run i s' n t) :
    ∃ u, run i s (n + 1) u ∧ u (n + 1) = t n := by
  let u (j : ℕ) : MachineState i.1 := Nat.casesOn j s t
  refine ⟨u, ⟨rfl, ?_⟩, rfl⟩
  rintro (_ | j) hj
  · exact ⟨a, show Step i s a (t 0) from ht.1.symm ▸ ha⟩
  · exact ht.2 j (Nat.lt_of_succ_lt_succ hj)

private theorem shortRun {i : Instance} (hw : WellFormed i) (M : Set (Fin i.1))
    (hm : (initial i).2 ⊆ M) (r : Option (Fin i.1)) :
    ∃ n t, run i (r, M) n t ∧ n ≤ 3 * Mᶜ.ncard ∧ ∀ v, v ∈ (t n).2 := by
  classical
  by_cases h : Mᶜ.Nonempty
  · let R := Function.swap (Relation.TransGen (Graph i).Adj)
    have : IsTrans _ R := ⟨fun _ _ _ a b => Relation.TransGen.trans b a⟩
    have : Std.Irrefl R := ⟨hw.2.2.1⟩
    have wf := Finite.wellFounded_of_trans_of_irrefl R
    let v := wf.min Mᶜ h
    have hv : v ∉ M := wf.min_mem _ h
    have hd : ∀ w, (Graph i).Adj v w → w ∈ M := by
      intro w hwv
      by_contra hn
      exact wf.not_lt_min Mᶜ (show w ∈ Mᶜ from hn) (Relation.TransGen.single hwv)
    obtain ⟨w, hwv⟩ : ∃ w, (Graph i).Adj v w := by
      by_contra! hn
      exact hv (hm hn)
    have hc : (insert v M)ᶜ.ncard + 1 = Mᶜ.ncard := by
      rw [show (insert v M)ᶜ = Mᶜ \ {v} by ext; simp [and_comm],
        Set.ncard_sdiff_singleton_add_one (show v ∈ Mᶜ from hv)]
    obtain ⟨n, t, ht, hn, hf⟩ := shortRun hw (insert v M) (hm.trans (Set.subset_insert _ _))
      (some v)
    obtain ⟨t₁, h₁, e₁⟩ := prepend (i := i) (a := .store) (s := (some v, M))
      ⟨v, rfl, rfl⟩ ht
    obtain ⟨t₂, h₂, e₂⟩ := prepend (i := i) (a := .op v) (s := (some w, M))
      ⟨w, rfl, hwv, fun u hu _ => hd u hu, rfl⟩ h₁
    obtain ⟨t₃, h₃, e₃⟩ := prepend (i := i) (a := .load w) (s := (r, M))
      ⟨hd w hwv, rfl⟩ h₂
    exact ⟨_, _, h₃, by omega, by rw [e₃, e₂, e₁]; exact hf⟩
  · exact ⟨0, fun _ => (r, M), ⟨rfl, by simp⟩, Nat.zero_le _, fun v => by
      by_contra hn; exact h ⟨v, hn⟩⟩
termination_by Mᶜ.ncard
decreasing_by exact Nat.lt_of_succ_le hc.le

private theorem small {i : Instance} (hw : WellFormed i)
    (hf : CodeGenerationOnAOneRegisterMachineFeasible i) :
    ∃ n t, run i (initial i) n t ∧ n ≤ i.2.2 ∧ n ≤ 3 * i.2.1.length ∧
      ∀ v, (∀ w, ¬ (Graph i).Adj w v) → v ∈ (t n).2 := by
  by_cases hk : i.2.2 ≤ 3 * i.2.1.length
  · obtain ⟨p, hp, s, hs, ht, hr⟩ := hf
    let t (j : ℕ) := if hj : j ≤ p.length then s ⟨j, Nat.lt_succ_of_le hj⟩ else initial i
    refine ⟨_, t, ⟨by simpa [t, initial] using hs, ?_⟩, hp, hp.trans hk, ?_⟩
    · intro j hj
      refine ⟨p[j], ?_⟩
      simpa [t, hj.le, hj] using ht ⟨j, hj⟩
    · simpa [t, Fin.last] using hr
  · obtain ⟨n, t, ht, hn, hf'⟩ := shortRun hw (initial i).2 (Set.Subset.rfl) none
    have hsub : (initial i).2ᶜ.ncard ≤ (i.2.1.map Prod.fst).toFinset.card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn Fin.val ?_ Fin.val_injective.injOn
      intro v hv
      change ¬ ∀ w, ¬ (Graph i).Adj v w at hv
      push Not at hv
      obtain ⟨w, hwv⟩ := hv
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v.val, w.val), hwv, rfl⟩)
    have hle := hsub.trans (List.toFinset_card_le _)
    rw [List.length_map] at hle
    exact ⟨n, t, ht, by omega, by omega, fun v _ => hf' v⟩

/-! ### The certificate check -/

-- The small auxiliary table lets the frame loops range over all positions of both lists.
-- A unary copy witnesses each predecessor link; the list entries themselves are irrelevant.
private def indices (d : Table) := d.map Prod.fst

private def clocks (d : Table) (E p : Rows) : Prop :=
  (∃ b ∈ d, E.length = b.1) ∧ (∃ b ∈ d, p.length = b.1) ∧
    ∀ b ∈ d, 0 < b.1 → ∃ a ∈ d, a.2.length = a.1 ∧ (0 :: a.2).length = b.1

private theorem covers {d : Table} {E p : Rows} (h : clocks d E p) {j : ℕ}
    (hj : j ≤ E.length ∨ j ≤ p.length) : j ∈ indices d := by
  obtain ⟨b, hb, hle⟩ : ∃ b ∈ d, j ≤ b.1 := by
    rcases hj with hj | hj
    · obtain ⟨b, hb, he⟩ := h.1
      exact ⟨b, hb, he ▸ hj⟩
    · obtain ⟨b, hb, he⟩ := h.2.1
      exact ⟨b, hb, he ▸ hj⟩
  suffices ∀ n, j ≤ n → n ∈ indices d → j ∈ indices d from
    this b.1 hle (List.mem_map.mpr ⟨b, hb, rfl⟩)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact id
  | succ n _ ih =>
    intro hn
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hn
    obtain ⟨a, ha, hx, hy⟩ := h.2.2 b hb (by omega)
    rw [List.length_cons] at hy
    exact ih (List.mem_map.mpr ⟨a, ha, by omega⟩)

private def row (p : Rows) (j : ℕ) := p.getD j (0, 0)
private def prev (p : Rows) (j : ℕ) := (row ((0, 0) :: p) j).2

private def known (E : Rows) (d : Table) (p : Rows) (j v : ℕ) : Prop :=
  leaf E v ∨ ∃ k ∈ indices d, k < j ∧ row p k = (1, v)

private def ok (i : Instance) (d : Table) (p : Rows) (j : ℕ) : Prop :=
  let r := row p j
  let u := prev p j
  r.2 < i.1 ∧ ((r.1 = 0 ∧ known i.2.1 d p j r.2) ∨
    (0 < j ∧ ((r.1 = 1 ∧ u = r.2) ∨ (r.1 = 2 ∧
      (∃ a ∈ i.2.1, a = (r.2, u)) ∧
      ∀ a ∈ i.2.1, a.1 = r.2 → a.2 = u ∨ known i.2.1 d p j a.2))))

private def distinct (E : Rows) (d : Table) : Prop :=
  ∀ j ∈ indices d, j < E.length → ∀ k ∈ indices d, k < E.length → row E j = row E k → j = k

private theorem distinct_iff {d : Table} {E p : Rows} (h : clocks d E p) :
    distinct E d ↔ E.Nodup := by
  constructor
  · intro hd
    apply List.nodup_iff_injective_getElem.mpr
    intro a b he
    apply Fin.ext
    apply hd a (covers h (.inl a.isLt.le)) a.isLt b (covers h (.inl b.isLt.le)) b.isLt
    rwa [row, row, List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt]
  · intro hn j _ hj k _ hk
    rw [row, row, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
    exact hn.getElem_inj_iff.mp

private def check (i : Instance) (c : Cert) : Prop :=
  let E := i.2.1
  let d := c.1
  let p := c.2
  clocks d E p ∧ distinct E d ∧ bounded i ∧ degree E ∧ 0 < i.2.2 ∧ ¬ i.2.2 < p.length ∧
    (∀ j ∈ indices d, j < p.length → ok i d p j) ∧
    (∀ e ∈ E, ∃ r ∈ p, r.2 = e.1) ∧
    (∀ e ∈ E, root E e.1 → ∃ r ∈ p, r = (1, e.1))

private theorem mem_row {p : Rows} {r : ℕ × ℕ} :
    r ∈ p ↔ ∃ j < p.length, row p j = r := by
  simp only [List.mem_iff_getElem, row, List.getD_eq_getElem?_getD]
  apply exists_congr
  intro j
  by_cases hj : j < p.length <;> simp [hj]

private theorem prev_succ (p : Rows) (j : ℕ) : prev p (j + 1) = (row p j).2 := by
  simp [prev, row, List.getD_eq_getElem?_getD]

private theorem known_succ {d : Table} {E p : Rows} {j v : ℕ} (hj : j ∈ indices d) :
    known E d p (j + 1) v ↔ known E d p j v ∨ row p j = (1, v) := by
  unfold known
  constructor
  · rintro (h | ⟨k, hk, hlt, he⟩)
    · exact .inl (.inl h)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | rfl
      · exact .inl (.inr ⟨_, hk, h, he⟩)
      · exact .inr he
  · rintro ((h | ⟨k, hk, hlt, he⟩) | he)
    · exact .inl h
    · exact .inr ⟨_, hk, by omega, he⟩
    · exact .inr ⟨_, hj, by omega, he⟩

-- If a nonleaf occurs for the first time, its operands must already be available.
private def seen (E p : Rows) (j v : ℕ) : Prop :=
  leaf E v ∨ ∃ k < j, (row p k).2 = v

private theorem known_seen {E p : Rows} {d : Table} {j v : ℕ} :
    known E d p j v → seen E p j v := by
  rintro (h | ⟨k, _, hk, he⟩)
  · exact .inl h
  · exact .inr ⟨k, hk, by rw [he]⟩

private theorem dependencies {i : Instance} {p : Rows} {d : Table}
    (ho : ∀ j < p.length, ok i d p j) {n : ℕ} (hn : n ≤ p.length)
    {v : Fin i.1} (hv : seen i.2.1 p n v) (w : Fin i.1) (he : (Graph i).Adj v w) :
    ∃ j < n, seen i.2.1 p j w := by
  have findRow : ∃ j, j < n ∧ (row p j).2 = v :=
    hv.resolve_left fun h => h (v, w) he rfl
  classical
  let j := Nat.find findRow
  obtain ⟨hj, heq⟩ := Nat.find_spec findRow
  have earlier (u : ℕ) (hp : 0 < j) (hu : prev p j = u) : seen i.2.1 p j u := by
    refine .inr ⟨j - 1, by omega, ?_⟩
    rwa [← prev_succ, Nat.sub_add_cancel hp]
  have first : ¬ seen i.2.1 p j v := by
    rintro (h | ⟨k, hk, hkv⟩)
    · exact h (v, w) he rfl
    · exact Nat.find_min findRow hk ⟨hk.trans hj, hkv⟩
  refine ⟨j, hj, ?_⟩
  have hrow := (ho j (hj.trans_le hn)).2
  change (row p j).2 = v at heq
  rw [heq] at hrow
  rcases hrow with ⟨_, h⟩ | ⟨hp, ⟨_, hu⟩ | ⟨_, _, hall⟩⟩
  · exact (first (known_seen h)).elim
  · exact (first (earlier _ hp hu)).elim
  · rcases hall (v, w) he rfl with hu | h
    · exact earlier _ hp hu.symm
    · exact known_seen h

private theorem acyclic {i : Instance} {p : Rows} {d : Table}
    (ho : ∀ j < p.length, ok i d p j) (hs : ∀ e ∈ i.2.1, ∃ r ∈ p, r.2 = e.1) :
    ∀ v, ¬ Relation.TransGen (Graph i).Adj v v := by
  have aux (n : ℕ) (hn : n ≤ p.length) (v : Fin i.1) (hv : seen i.2.1 p n v) :
      Acc (Function.swap (Graph i).Adj) v := by
    induction n using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      constructor
      intro w he
      obtain ⟨j, hj, h⟩ := dependencies ho hn hv w he
      exact ih j hj (hj.le.trans hn) w h
  have wf : WellFounded (Function.swap (Graph i).Adj) := by
    constructor
    intro v
    apply aux p.length le_rfl
    apply or_iff_not_imp_left.mpr
    unfold leaf
    push Not
    rintro ⟨e, he, hv, _⟩
    obtain ⟨r, hr, her⟩ := hs e he
    obtain ⟨j, hj, rfl⟩ := mem_row.mp hr
    exact ⟨j, hj, her.trans hv⟩
  exact fun v h => wf.transGen.irrefl.irrefl v (Relation.transGen_swap.mpr h)

private theorem coverage {i : Instance} {p : Rows} {d : Table} (hw : WellFormed i)
    (ho : ∀ j < p.length, ok i d p j)
    (hr : ∀ v : Fin i.1, (∀ w, ¬ (Graph i).Adj w v) → known i.2.1 d p p.length v) :
    ∀ e ∈ i.2.1, ∃ r ∈ p, r.2 = e.1 := by
  have : Std.Irrefl (Relation.TransGen (Graph i).Adj) := ⟨hw.2.2.1⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen (Graph i).Adj)
  have hall (v : Fin i.1) : seen i.2.1 p p.length v := by
    induction v using wf.induction with
    | h v ih =>
      by_cases h : ∀ w, ¬ (Graph i).Adj w v
      · exact known_seen (hr v h)
      push Not at h
      obtain ⟨w, he⟩ := h
      obtain ⟨j, hj, hl | ⟨k, hk, hkv⟩⟩ := dependencies ho le_rfl (ih w (.single he)) v he
      · exact .inl hl
      · exact .inr ⟨k, hk.trans hj, hkv⟩
  intro e he
  obtain hl | ⟨k, hk, hkv⟩ := hall ⟨e.1, (hw.2.1 _ he).1⟩
  · exact (hl e he rfl).elim
  · exact ⟨_, mem_row.mpr ⟨k, hk, rfl⟩, hkv⟩

/-! ### Relating the rows to machine states -/

private def represents (i : Instance) (d : Table) (p : Rows) (j : ℕ)
    (s : MachineState i.1) : Prop :=
  (∀ u : ℕ, (∃ v : Fin i.1, s.1 = some v ∧ v.val = u) ↔ 0 < j ∧ prev p j = u) ∧
  ∀ v : Fin i.1, v ∈ s.2 ↔ known i.2.1 d p j v

private theorem start {i : Instance} (hb : bounded i) (d : Table) (p : Rows) :
    represents i d p 0 (initial i) := by
  simp [represents, initial, known, leaf_iff hb]

private theorem advance {i : Instance} {d : Table} {p : Rows} {j : ℕ} {s : MachineState i.1}
    (hj : j ∈ indices d) (hs : represents i d p j s) (v : Fin i.1) (hv : (row p j).2 = v)
    (M : Set (Fin i.1)) (hm : ∀ w : Fin i.1, w ∈ M ↔ w ∈ s.2 ∨ row p j = (1, w.val)) :
    represents i d p (j + 1) (some v, M) := by
  constructor
  · simp [prev_succ, hv]
  · intro w
    rw [known_succ hj, ← hs.2]
    exact hm w

private theorem execute {i : Instance} {d : Table} {p : Rows} {j : ℕ} {s : MachineState i.1}
    (hj : j ∈ indices d) (hs : represents i d p j s) (ho : ok i d p j) :
    ∃ a t, Step i s a t ∧ represents i d p (j + 1) t := by
  obtain ⟨r, M⟩ := s
  let v : Fin i.1 := ⟨(row p j).2, ho.1⟩
  have same (hn : (row p j).1 ≠ 1) : represents i d p (j + 1) (some v, M) := by
    apply advance hj hs v rfl
    intro w
    exact or_iff_left (fun he => hn (congrArg Prod.fst he)) |>.symm
  rcases ho.2 with ⟨ha, hm⟩ | ⟨hp, h⟩
  · exact ⟨.load v, _, ⟨(hs.2 v).mpr hm, rfl⟩, same (by omega)⟩
  obtain ⟨u, hu, he⟩ := (hs.1 _).mpr ⟨hp, rfl⟩
  rcases h with ⟨ha, h⟩ | ⟨ha, ⟨e, he', rfl⟩, hall⟩
  · have huv : u = v := Fin.ext (he.trans h)
    subst u
    refine ⟨.store, _, ⟨v, hu, rfl⟩, advance hj hs v rfl (insert v M) ?_⟩
    intro w
    have hrow : row p j = (1, v.val) := Prod.ext ha rfl
    simp [hrow, Fin.val_inj, or_comm, eq_comm]
  · refine ⟨.op v, _, ⟨u, hu, ?_, ?_, rfl⟩, same (by omega)⟩
    · change (v.val, u.val) ∈ i.2.1
      rwa [he]
    · intro w hw hne
      rcases hall (v, w) hw rfl with h | h
      · exact (hne (Fin.ext (h.trans he.symm))).elim
      · exact (hs.2 w).mpr h

private def tag {n : ℕ} : Instruction n → ℕ
  | .load _ => 0
  | .store => 1
  | .op _ => 2

private theorem output {i : Instance} {s t : MachineState i.1} {a : Instruction i.1}
    (h : Step i s a t) : ∃ v, t.1 = some v := by
  obtain ⟨r, M⟩ := s
  cases a with
  | load v => exact ⟨v, by rw [h.2]⟩
  | store => obtain ⟨u, _, rfl⟩ := h; exact ⟨u, rfl⟩
  | op v => obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨v, rfl⟩

private theorem recordStep {i : Instance} {d : Table} {p : Rows} {j : ℕ}
    {s t : MachineState i.1} {a : Instruction i.1} {v : Fin i.1}
    (hb : bounded i) (hj : j ∈ indices d) (hs : represents i d p j s) (h : Step i s a t)
    (hv : t.1 = some v) (hr : row p j = (tag a, v.val)) :
    ok i d p j ∧ represents i d p (j + 1) t := by
  obtain ⟨r, M⟩ := s
  have same (hn : tag a ≠ 1) : represents i d p (j + 1) (some v, M) := by
    apply advance hj hs v (by rw [hr])
    simp [hr, hn]
  unfold ok
  rw [hr]
  cases a with
  | load u =>
    obtain ⟨hm, rfl⟩ := h
    cases Option.some.inj hv
    exact ⟨⟨v.isLt, .inl ⟨rfl, (hs.2 _).mp hm⟩⟩, same (by simp [tag])⟩
  | store =>
    obtain ⟨u, hu, rfl⟩ := h
    cases Option.some.inj hv
    obtain ⟨hp, he⟩ := (hs.1 _).mp ⟨v, hu, rfl⟩
    refine ⟨⟨v.isLt, .inr ⟨hp, .inl ⟨rfl, he⟩⟩⟩, advance hj hs v (by rw [hr]) (insert v M) ?_⟩
    simp [hr, tag, Fin.val_inj, or_comm, eq_comm]
  | op w =>
    obtain ⟨u, hu, he, hall, rfl⟩ := h
    cases Option.some.inj hv
    obtain ⟨hp, heq⟩ := (hs.1 _).mp ⟨u, hu, rfl⟩
    refine ⟨⟨v.isLt, .inr ⟨hp, .inr ⟨rfl, ⟨_, he, Prod.ext rfl heq.symm⟩, ?_⟩⟩⟩,
      same (by simp [tag])⟩
    rintro ⟨x, y⟩ hxy hx
    change x = v.val at hx
    subst x
    let z : Fin i.1 := ⟨y, (hb _ hxy).2⟩
    by_cases hz : z = u
    · exact .inl ((congrArg Fin.val hz).trans heq.symm)
    · exact .inr ((hs.2 z).mp (hall z hxy hz))

private theorem sound {i : Instance} {c : Cert} (h : check i c) :
    WellFormed i ∧ CodeGenerationOnAOneRegisterMachineFeasible i := by
  obtain ⟨d, p⟩ := c
  obtain ⟨hc, hd, hb, hg, hk, hn, hall, hs, hr⟩ := h
  have ho (j : ℕ) (hj : j < p.length) := hall j (covers hc (.inr hj.le)) hj
  refine ⟨⟨(distinct_iff hc).mp hd, hb, acyclic ho hs, (degree_iff hb).mp hg, hk⟩, ?_⟩
  have build (n : ℕ) (hn : n ≤ p.length) :
      ∃ t, run i (initial i) n t ∧ represents i d p n (t n) := by
    induction n with
    | zero => exact ⟨fun _ => initial i, ⟨rfl, by simp⟩, start hb d p⟩
    | succ n ih =>
      obtain ⟨t, ht, ht'⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨a, s, ha, hs'⟩ := execute (covers hc (.inr (Nat.le_of_succ_le hn))) ht' (ho n hn)
      let u := Function.update t (n + 1) s
      have eq (j : ℕ) (hj : j ≤ n) : u j = t j := Function.update_of_ne (by omega) _ _
      have last : u (n + 1) = s := Function.update_self ..
      refine ⟨u, ⟨(eq 0 (Nat.zero_le _)).trans ht.1, ?_⟩, last.symm ▸ hs'⟩
      intro j hj
      rw [eq j (by omega)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · rw [eq _ hlt]; exact ht.2 j hlt
      · rw [last]; exact ⟨a, ha⟩
  obtain ⟨t, ht, ht'⟩ := build p.length le_rfl
  choose ins hi using fun j : Fin p.length => ht.2 j j.isLt
  refine ⟨List.ofFn ins, by rw [List.length_ofFn]; exact le_of_not_gt hn,
    fun j => t j.val, ht.1, ?_, ?_⟩
  · intro j
    change Step i (t j.val) (List.ofFn ins)[j.val] (t (j.val + 1))
    rw [List.getElem_ofFn]
    exact hi ⟨j.val, by simpa using j.isLt⟩
  · intro v hv
    change v ∈ (t (List.ofFn ins).length).2
    rw [List.length_ofFn, ht'.2]
    apply or_iff_not_imp_left.mpr
    unfold leaf
    push Not
    rintro ⟨e, he, heq, _⟩
    obtain ⟨r, hmem, hval⟩ := hr e he (heq.symm ▸ (root_iff hb v).mpr hv)
    obtain ⟨j, hj, hrow⟩ := mem_row.mp hmem
    exact ⟨j, covers hc (.inr hj.le), hj, by rw [hrow, hval, heq]⟩

private def table (m : ℕ) : Table :=
  (List.range (m + 1)).map fun j => (j, List.replicate j 0)

private theorem table_ok (E p : Rows) : clocks (table (E.length + p.length)) E p := by
  simp only [clocks, table, List.mem_map, List.mem_range]
  refine ⟨⟨_, ⟨E.length, by omega, rfl⟩, rfl⟩, ⟨_, ⟨p.length, by omega, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩ hp
  change 0 < j at hp
  exact ⟨_, ⟨j - 1, by omega, rfl⟩, List.length_replicate, by simp; omega⟩

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : CodeGenerationOnAOneRegisterMachineFeasible i) :
    ∃ p : Rows, check i (table (i.2.1.length + p.length), p) ∧ p.length ≤ 3 * i.2.1.length ∧
      ∀ r ∈ p, r.1 ≤ 2 ∧ r.2 < i.1 := by
  obtain ⟨n, t, ht, hk, hn, hr⟩ := small hw hf
  choose a ha using fun j : Fin n => ht.2 j j.isLt
  choose v hv using fun j : Fin n => output (ha j)
  let p : Rows := List.ofFn fun j : Fin n => (tag (a j), (v j).val)
  have hlen : p.length = n := List.length_ofFn
  let d := table (i.2.1.length + p.length)
  have hc : clocks d i.2.1 p := table_ok _ _
  have step (j : ℕ) (hj : j < n) (h : represents i d p j (t j)) :
      ok i d p j ∧ represents i d p (j + 1) (t (j + 1)) := by
    apply recordStep hw.2.1 (covers hc (.inr (by omega))) h (ha ⟨j, hj⟩) (hv ⟨j, hj⟩)
    rw [row, List.getD_eq_getElem _ _ (by omega : j < p.length)]
    exact List.getElem_ofFn _
  have rep (j : ℕ) (hj : j ≤ n) : represents i d p j (t j) := by
    induction j with
    | zero => rw [ht.1]; exact start hw.2.1 d p
    | succ j ih => exact (step j hj (ih (by omega))).2
  have ho (j : ℕ) (hj : j < p.length) := (step j (by omega) (rep j (by omega))).1
  have roots (u : Fin i.1) (hu : ∀ w, ¬ (Graph i).Adj w u) : known i.2.1 d p p.length u := by
    rw [hlen]
    exact ((rep n le_rfl).2 u).mp (hr u hu)
  refine ⟨p, ⟨hc, (distinct_iff hc).mpr hw.1, hw.2.1, (degree_iff hw.2.1).mpr hw.2.2.2.1,
    hw.2.2.2.2, not_lt.mpr (hlen.le.trans hk), fun j _ => ho j, coverage hw ho roots, ?_⟩,
    hlen.le.trans hn, ?_⟩
  · intro e he hu
    let u : Fin i.1 := ⟨e.1, (hw.2.1 e he).1⟩
    rcases roots u ((root_iff hw.2.1 u).mp hu) with hl | ⟨k, _, hk, heq⟩
    · exact (hl e he rfl).elim
    · exact ⟨_, mem_row.mpr ⟨k, hk, rfl⟩, heq⟩
  · intro r hr'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr'
    exact ⟨show tag (a j) ≤ 2 by cases a j <;> simp [tag], (v j).isLt⟩

/-! ### Compiling tests on decoded data to frame loops

A field may return any representation of its value. A test need only agree on decodable
inputs: the final verifier checks the two decoders separately. Extending the context with a
list element corresponds to prefixing the old context as a frame.
-/

private abbrev Bits := List Bool

private def Field {X A : Type} [BitstringEncoding X] [BitstringEncoding A] (f : X → A) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → bitDecode (g s) = some (f x)

private def Test {X : Type} [BitstringEncoding X] (P : X → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → (g s = true ↔ P x)

section

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

private theorem rawId : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem Field.self (X : Type) [BitstringEncoding X] : Field (fun x : X => x) :=
  ⟨id, rawId, fun _ _ h => h⟩

private theorem Field.const (a : A) : Field (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Field.fst {f : X → A × B} (hf : Field f) : Field fun x => (f x).1 := by
  obtain ⟨_, h, he⟩ := hf
  exact ⟨_, h.comp polyFirstFrame, fun s x hx => (decode_pair_fields (he s x hx)).1⟩

private theorem Field.snd {f : X → A × B} (hf : Field f) : Field fun x => (f x).2 := by
  obtain ⟨_, h, he⟩ := hf
  exact ⟨_, h.comp polyAfterFrame, fun s x hx => (decode_pair_fields (he s x hx)).2⟩

private theorem Field.up {f : X → A} (hf : Field f) (B : Type) [BitstringEncoding B] :
    Field fun x : X × B => f x.1 := by
  obtain ⟨_, h, he⟩ := hf
  exact ⟨_, polyFirstFrame.comp h, fun _ _ hx => he _ _ (decode_pair_fields hx).1⟩

private theorem Field.cons {f : X → List A} (hf : Field f) (a : A) :
    Field fun x => a :: f x := by
  obtain ⟨_, h, he⟩ := hf
  refine ⟨_, polyPack (polyConst (bitEncode a)) h, fun s x hx => ?_⟩
  rw [decode_list_delimit, bitDecode_bitEncode, he s x hx]
  rfl

private theorem Field.lookup {f : X → Rows} {j : X → ℕ} (hf : Field f) (hj : Field j) :
    Field fun x => row (f x) (j x) := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨k, hk, hke⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hg) (polyFrameAt hk hg)
    (polyConst (bitEncode ((0, 0) : ℕ × ℕ))), fun s x hx => ?_⟩
  have h := he s x hx
  have h' : decodeNat (k s) = j x := Option.some.inj (hke s x hx)
  simp only [frameLt_decode h, h', decide_eq_true_eq]
  by_cases hl : j x < (f x).length
  · rw [ite_eq_left hl, row, List.getD_eq_getElem _ _ hl]
    have hm := frameAt_decode h (j := k s) (by omega)
    simpa [h'] using hm
  · simp [hl, row, List.getD_eq_getElem?_getD]

private theorem Field.lt {f g : X → ℕ} (hf : Field f) (hg : Field g) :
    Test fun x => f x < g x := by
  obtain ⟨_, h, he⟩ := hf
  obtain ⟨_, k, ke⟩ := hg
  refine ⟨_, polyNatLt h k, fun s x hx => ?_⟩
  rw [Option.some.inj (he s x hx), Option.some.inj (ke s x hx), decide_eq_true_eq]

private theorem Field.eq {f g : X → ℕ} (hf : Field f) (hg : Field g) :
    Test fun x => f x = g x := by
  obtain ⟨_, h, he⟩ := hf
  obtain ⟨_, k, ke⟩ := hg
  refine ⟨_, polyNatEq h k, fun s x hx => ?_⟩
  rw [Option.some.inj (he s x hx), Option.some.inj (ke s x hx), decide_eq_true_eq]

private theorem Field.shorter {f : X → ℕ} {g : X → List A} (hf : Field f) (hg : Field g) :
    Test fun x => f x < (g x).length := by
  obtain ⟨_, h, he⟩ := hf
  obtain ⟨_, k, ke⟩ := hg
  refine ⟨_, polyFrameLt h k, fun s x hx => ?_⟩
  rw [frameLt_decode (ke s x hx), Option.some.inj (he s x hx), decide_eq_true_eq]

private theorem Field.count {g : X → List A} {f : X → ℕ} (hg : Field g) (hf : Field f) :
    Test fun x => (g x).length = f x := by
  obtain ⟨_, h, he⟩ := hf
  obtain ⟨_, k, ke⟩ := hg
  refine ⟨_, polyFrameCountEq h k, fun s x hx => ?_⟩
  rw [frameCountEq_decode (ke s x hx), Option.some.inj (he s x hx), decide_eq_true_eq]

variable {P Q : X → Prop}

private theorem Test.and (h : Test P) (k : Test Q) : Test fun x => P x ∧ Q x := by
  obtain ⟨_, h, he⟩ := h
  obtain ⟨_, k, ke⟩ := k
  refine ⟨_, combine Bool.and h k, fun s x hx => ?_⟩
  rw [Bool.and_eq_true, he s x hx, ke s x hx]

private theorem Test.or (h : Test P) (k : Test Q) : Test fun x => P x ∨ Q x := by
  obtain ⟨_, h, he⟩ := h
  obtain ⟨_, k, ke⟩ := k
  refine ⟨_, combine Bool.or h k, fun s x hx => ?_⟩
  rw [Bool.or_eq_true, he s x hx, ke s x hx]

private theorem Test.neg (h : Test P) : Test fun x => ¬ P x := by
  obtain ⟨_, h, he⟩ := h
  refine ⟨_, polyNotB h, fun s x hx => ?_⟩
  simp [← he s x hx]

private theorem Test.imp (h : Test P) (k : Test Q) : Test fun x => P x → Q x := by
  simpa only [or_iff_not_imp_left, not_not] using h.neg.or k

private theorem Field.pairEq {f g : X → ℕ × ℕ} (hf : Field f) (hg : Field g) :
    Test fun x => f x = g x := by
  simpa only [Prod.ext_iff] using (hf.fst.eq hg.fst).and (hf.snd.eq hg.snd)

private theorem Field.matches {f : X → ℕ × ℕ} {u v : X → ℕ}
    (hf : Field f) (hu : Field u) (hv : Field v) : Test fun x => f x = (u x, v x) := by
  simpa only [Prod.ext_iff] using (hf.fst.eq hu).and (hf.snd.eq hv)

private theorem decodeBoth {s t : Bits} {x : X} {a : A} (hx : bitDecode s = some x)
    (ha : bitDecode t = some a) : bitDecode (delimit s ++ t) = some (x, a) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, q) => match bitDecode p, bitDecode q with
      | some y, some z => some (y, z)
      | _, _ => none) = some (x, a)
  rw [undelimit_delimit]
  simp [hx, ha]

private theorem Field.all {f : X → List A} {R : X × A → Prop} (hf : Field f) (h : Test R) :
    Test fun x => ∀ a ∈ f x, R (x, a) := by
  classical
  obtain ⟨g, hg, ge⟩ := hf
  obtain ⟨b, hb, be⟩ := h
  let pred (s t : Bits) := b (delimit s ++ t)
  have hp : IsPolyTime fun s => pred (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hb
  refine ⟨_, polyAllF (P := pred) hp rawId hg, fun s x hx => ?_⟩
  have step (t : Bits) (a : A) (ha : bitDecode t = some a) :
      pred s t = decide (R (x, a)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact be _ _ (decodeBoth hx ha)
  rw [id_eq, allF_decode (ge s x hx) (Q := fun a => decide (R (x, a))) step]
  simp

private theorem Field.any {f : X → List A} {R : X × A → Prop} (hf : Field f) (h : Test R) :
    Test fun x => ∃ a ∈ f x, R (x, a) := by
  simpa only [not_forall, not_not, exists_prop] using (hf.all h.neg).neg

end

/-! ### The tests used by the machine verifier -/

private abbrev Pair := ℕ × ℕ
private abbrev Clock := ℕ × List ℕ

section

variable {X : Type} [BitstringEncoding X] {E p : X → Rows} {d : X → Table} {j v : X → ℕ}

private theorem testClocks (hd : Field d) (hE : Field E) (hp : Field p) :
    Test fun x => clocks (d x) (E x) (p x) := by
  have b := (Field.self (X × Clock)).snd
  have a := (Field.self ((X × Clock) × Clock)).snd
  have link := (hd.up Clock).any ((a.snd.count a.fst).and
    ((a.snd.cons 0).count (b.fst.up Clock)))
  have h := (hd.any ((hE.up Clock).count b.fst)).and
    ((hd.any ((hp.up Clock).count b.fst)).and (hd.all (((Field.const 0).lt b.fst).imp link)))
  exact h

private theorem testDistinct (hE : Field E) (hd : Field d) :
    Test fun x => distinct (E x) (d x) := by
  have a := (Field.self (X × Clock)).snd.fst
  have b := (Field.self ((X × Clock) × Clock)).snd.fst
  have rows := hE.up Clock
  have both := rows.up Clock
  have inner := (hd.up Clock).all ((b.shorter both).imp
    (((both.lookup (a.up Clock)).pairEq (both.lookup b)).imp ((a.up Clock).eq b)))
  have h := hd.all ((a.shorter rows).imp inner)
  simpa [distinct, indices] using h

private theorem testDegree (hE : Field E) : Test fun x => degree (E x) := by
  have a := ((Field.self (X × Pair)).snd.up Pair).up Pair
  have b := (Field.self ((X × Pair) × Pair)).snd.up Pair
  have c := (Field.self (((X × Pair) × Pair) × Pair)).snd
  have same := (a.fst.eq b.fst).imp ((a.fst.eq c.fst).imp
    ((a.snd.eq b.snd).or ((a.snd.eq c.snd).or (b.snd.eq c.snd))))
  have h := hE.all ((hE.up Pair).all (((hE.up Pair).up Pair).all same))
  exact h

private theorem testKnown (hE : Field E) (hd : Field d) (hp : Field p) (hj : Field j)
    (hv : Field v) : Test fun x => known (E x) (d x) (p x) (j x) (v x) := by
  have a := (Field.self (X × Pair)).snd
  have k := (Field.self (X × Clock)).snd.fst
  have hl := hE.all (a.fst.eq (hv.up Pair)).neg
  have hs := hd.any ((k.lt (hj.up Clock)).and
    (((hp.up Clock).lookup k).matches (Field.const 1) (hv.up Clock)))
  simpa [known, indices, leaf] using hl.or hs

private theorem testOk {i : X → Instance} (hi : Field i) (hd : Field d) (hp : Field p)
    (hj : Field j) : Test fun x => ok (i x) (d x) (p x) (j x) := by
  have hE := hi.snd.fst
  have r := hp.lookup hj
  have u := ((hp.cons (0, 0)).lookup hj).snd
  have a := (Field.self (X × Pair)).snd
  have load := (r.fst.eq (Field.const 0)).and (testKnown hE hd hp hj r.snd)
  have store := (r.fst.eq (Field.const 1)).and (u.eq r.snd)
  have edge := hE.any (a.matches (r.snd.up Pair) (u.up Pair))
  have other := hE.all ((a.fst.eq (r.snd.up Pair)).imp ((a.snd.eq (u.up Pair)).or
    (testKnown (hE.up Pair) (hd.up Pair) (hp.up Pair) (hj.up Pair) a.snd)))
  have op := (r.fst.eq (Field.const 2)).and (edge.and other)
  have h := (r.snd.lt hi.fst).and (load.or (((Field.const 0).lt hj).and (store.or op)))
  exact h

private theorem testFinal (hE : Field E) (hp : Field p) : Test fun x =>
    (∀ e ∈ E x, ∃ r ∈ p x, r.2 = e.1) ∧
    (∀ e ∈ E x, root (E x) e.1 → ∃ r ∈ p x, r = (1, e.1)) := by
  have a := (Field.self (X × Pair)).snd.fst.up Pair
  have b := (Field.self ((X × Pair) × Pair)).snd
  have seenAll := hE.all ((hp.up Pair).any (b.snd.eq a))
  have isRoot := (hE.up Pair).all (b.snd.eq a).neg
  have stored := (hp.up Pair).any (b.matches (Field.const 1) a)
  have h := seenAll.and (hE.all (isRoot.imp stored))
  exact h

end

private theorem testCheck : Test fun x : Instance × Cert => check x.1 x.2 := by
  have i := (Field.self (Instance × Cert)).fst
  have d := (Field.self (Instance × Cert)).snd.fst
  have p := (Field.self (Instance × Cert)).snd.snd
  have e := i.snd.fst
  have k := i.snd.snd
  have a := (Field.self ((Instance × Cert) × Pair)).snd
  have j := (Field.self ((Instance × Cert) × Clock)).snd.fst
  have bounds := e.all ((a.fst.lt (i.fst.up Pair)).and (a.snd.lt (i.fst.up Pair)))
  have steps := d.all ((j.shorter (p.up Clock)).imp
    (testOk (i.up Clock) (d.up Clock) (p.up Clock) j))
  have h := (testClocks d e p).and ((testDistinct e d).and (bounds.and ((testDegree e).and
    (((Field.const 0).lt k).and ((k.shorter p).neg.and (steps.and (testFinal e p)))))))
  simpa [check, bounded, indices] using h

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨g, hg, ge⟩ := testCheck
  let V (q : Bits × Bits) := (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && g (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have hn := polyDecodable_nat
    have hr := polyDecodable_list (polyDecodable_prod hn hn)
    have hi : PolyDecodable Instance := polyDecodable_prod hn (polyDecodable_prod hr hn)
    have hc : PolyDecodable Cert := polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hn (polyDecodable_list hn))) hr
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hg)
    apply polyFromRaw h
    rintro ⟨x, w⟩
    have eq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [eq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, V]
  · intro x w
    cases hx : bitDecode (α := Instance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c =>
        simp [V, hx, hw, ge _ _ (decodeBoth hx hw)]

/-! ### Encoding length and membership -/

private theorem listBound {A : Type} [BitstringEncoding A] (l : List A) (m b : ℕ)
    (hl : l.length ≤ m) (hb : ∀ a ∈ l, (bitEncode a).length ≤ b) :
    (bitEncode l).length ≤ m * (2 * b + 1) := by
  apply le_trans _ (Nat.mul_le_mul_right (2 * b + 1) hl)
  clear hl
  induction l with
  | nil => simp [show bitEncode ([] : List A) = [] from rfl]
  | cons a l ih =>
    specialize ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul l.length 1]
    have := hb a List.mem_cons_self
    omega

private theorem tableBound {m n : ℕ} (hm : m ≤ 4 * n) :
    (bitEncode (table m)).length ≤ (4 * n + 1) * (2 * (12 * n + 1) + 1) := by
  apply listBound
  · simpa [table] using hm
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have hj' := List.mem_range.mp hj
  have hs : j.size ≤ j := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have hz := list_nat_encode_length_le (List.replicate j 0) 0 (by simp)
  change (delimit (bitEncode j) ++ bitEncode (List.replicate j 0)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  simp only [List.length_replicate] at hz
  omega

private theorem certBound {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {p : Rows} (hp : p.length ≤ 3 * i.2.1.length) (hr : ∀ r ∈ p, r.1 ≤ 2 ∧ r.2 < i.1) :
    (bitEncode (table (i.2.1.length + p.length), p)).length ≤ 256 * (x.length + 1) ^ 2 := by
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length := by
    obtain ⟨a, b, hab, ha, _⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    have e : decodeNat a = i.1 := Option.some.inj ha
    rw [← e, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hab, List.length_append,
      length_delimit]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le a
    omega
  have hb := tableBound (m := i.2.1.length + p.length) (n := x.length) (by omega)
  have hrows := listBound p (3 * x.length) (x.length + 5) (by omega) (by
    intro r h
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have ht : r.1.size ≤ 2 := (Nat.size_le_size (hr r h).1).trans (by decide)
    have hv := Nat.size_le_size (hr r h).2.le
    omega)
  change (delimit (bitEncode (table (i.2.1.length + p.length))) ++ bitEncode p).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **CODE GENERATION ON A ONE-REGISTER MACHINE belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem codeGenerationOnAOneRegisterMachine_mem_NP :
    codeGenerationOnAOneRegisterMachineDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hv⟩ := verifier
  refine ⟨Polynomial.C 256 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [codeGenerationOnAOneRegisterMachineDec, hx, hv]
  | some i =>
    simp only [codeGenerationOnAOneRegisterMachineDec, hx, decide_eq_true_eq, hv]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨p, h, hp, hr⟩ := complete hw hf
      refine ⟨bitEncode (table (i.2.1.length + p.length), p), ?_, i, _, rfl,
        bitDecode_bitEncode _, h⟩
      simpa using certBound hx hp hr
    · rintro ⟨_, _, i', c, hx', _, hc⟩
      cases Option.some.inj hx'
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine
