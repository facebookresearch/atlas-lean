/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachineDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Nodup
import Mathlib.Order.WellFounded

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

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open DecodedInputTests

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

/-! ### The tests used by the machine verifier -/

private abbrev Pair := ℕ × ℕ
private abbrev Clock := ℕ × List ℕ

section

variable {X : Type} [BitstringEncoding X] {E p : X → Rows} {d : X → Table} {j v : X → ℕ}

private theorem readCons {A : Type} [BitstringEncoding A] {f : X → List A} (a : A) (hf : Reads f) :
    Reads fun x => a :: f x := by
  obtain ⟨_, h, he⟩ := hf
  obtain ⟨_, k, ke⟩ := Reads.const (α := X) a
  refine ⟨_, polyPack k h, fun hx => ?_⟩
  simp [decode_list_delimit, ke hx, he hx]

private theorem testPairEq {f g : X → Pair} (hf : Reads f) (hg : Reads g) :
    Checks fun x => f x = g x := by
  simpa only [Prod.ext_iff] using (Checks.eq hf.fst hg.fst).and (Checks.eq hf.snd hg.snd)

private theorem testClocks (hd : Reads d) (hE : Reads E) (hp : Reads p) :
    Checks fun x => clocks (d x) (E x) (p x) := by
  apply Checks.and (Checks.any hd (Checks.lengthEq hE.lift Reads.self.snd.fst))
  apply Checks.and (Checks.any hd (Checks.lengthEq hp.lift Reads.self.snd.fst))
  apply Checks.all hd
  apply Checks.imp (Checks.lt (Reads.const 0) Reads.self.snd.fst)
  apply Checks.any hd.lift
  exact (Checks.lengthEq Reads.self.snd.snd Reads.self.snd.fst).and
    (Checks.lengthEq (readCons 0 Reads.self.snd.snd) Reads.self.fst.snd.fst)

private theorem testDistinct (hE : Reads E) (hd : Reads d) :
    Checks fun x => distinct (E x) (d x) := by
  simp only [distinct, indices, List.forall_mem_map]
  have a := (Reads.self (α := X × Clock)).snd.fst
  have b := (Reads.self (α := (X × Clock) × Clock)).snd.fst
  apply Checks.all hd
  apply Checks.imp (Decoded.Reads.ltLen a hE.lift)
  apply Checks.all hd.lift
  apply Checks.imp (Decoded.Reads.ltLen b hE.lift.lift)
  exact (testPairEq (Decoded.Reads.getD hE.lift.lift a.lift (0, 0))
    (Decoded.Reads.getD hE.lift.lift b (0, 0))).imp (Checks.eq a.lift b)

private theorem testDegree (hE : Reads E) : Checks fun x => degree (E x) := by
  apply Checks.all hE
  apply Checks.all hE.lift
  apply Checks.all hE.lift.lift
  have ctx := Reads.self (α := ((X × Pair) × Pair) × Pair)
  have a := ctx.fst.fst.snd
  have b := ctx.fst.snd
  have c := ctx.snd
  apply Checks.imp (Checks.eq a.fst b.fst)
  apply Checks.imp (Checks.eq a.fst c.fst)
  exact (Checks.eq a.snd b.snd).or ((Checks.eq a.snd c.snd).or (Checks.eq b.snd c.snd))

private theorem testKnown (hE : Reads E) (hd : Reads d) (hp : Reads p) (hj : Reads j)
    (hv : Reads v) : Checks fun x => known (E x) (d x) (p x) (j x) (v x) := by
  apply Checks.or
  · apply Checks.all hE
    exact (Checks.eq Reads.self.snd.fst hv.lift).not
  · have hs : Checks fun x => ∃ k ∈ d x, k.1 < j x ∧ row (p x) k.1 = (1, v x) := by
      apply Checks.any hd
      apply Checks.and (Checks.lt Reads.self.snd.fst hj.lift)
      exact testPairEq (Decoded.Reads.getD hp.lift Reads.self.snd.fst (0, 0))
        ((Reads.const 1).pair hv.lift)
    simpa [indices] using hs

private theorem testOk {i : X → Instance} (hi : Reads i) (hd : Reads d) (hp : Reads p)
    (hj : Reads j) : Checks fun x => ok (i x) (d x) (p x) (j x) := by
  have hE := hi.snd.fst
  have r : Reads fun x => row (p x) (j x) := Decoded.Reads.getD hp hj (0, 0)
  have u : Reads fun x => prev (p x) (j x) :=
    Reads.snd (Decoded.Reads.getD (readCons (0, 0) hp) hj (0, 0))
  apply Checks.and (Checks.lt r.snd hi.fst)
  apply Checks.or ((Checks.eq r.fst (Reads.const 0)).and (testKnown hE hd hp hj r.snd))
  apply Checks.and (Checks.lt (Reads.const 0) hj)
  apply Checks.or ((Checks.eq r.fst (Reads.const 1)).and (Checks.eq u r.snd))
  apply Checks.and (Checks.eq r.fst (Reads.const 2))
  apply Checks.and (Checks.any hE (testPairEq Reads.self.snd (r.snd.lift.pair u.lift)))
  apply Checks.all hE
  apply Checks.imp (Checks.eq Reads.self.snd.fst r.snd.lift)
  exact (Checks.eq Reads.self.snd.snd u.lift).or
    (testKnown hE.lift hd.lift hp.lift hj.lift Reads.self.snd.snd)

private theorem testFinal (hE : Reads E) (hp : Reads p) : Checks fun x =>
    (∀ e ∈ E x, ∃ r ∈ p x, r.2 = e.1) ∧
    (∀ e ∈ E x, root (E x) e.1 → ∃ r ∈ p x, r = (1, e.1)) := by
  apply Checks.and
  · apply Checks.all hE
    apply Checks.any hp.lift
    exact Checks.eq Reads.self.snd.snd Reads.self.fst.snd.fst
  · apply Checks.all hE
    apply Checks.imp
    · apply Checks.all hE.lift
      exact (Checks.eq Reads.self.snd.snd Reads.self.fst.snd.fst).not
    · apply Checks.any hp.lift
      exact testPairEq Reads.self.snd ((Reads.const 1).pair Reads.self.fst.snd.fst)

end

private theorem testCheck : Checks fun x : Instance × Cert => check x.1 x.2 := by
  have x := Reads.self (α := Instance × Cert)
  have i := x.fst
  have d := x.snd.fst
  have p := x.snd.snd
  have e := i.snd.fst
  have k := i.snd.snd
  simp only [check, bounded, indices, List.forall_mem_map]
  apply Checks.and (testClocks d e p)
  apply Checks.and (testDistinct e d)
  apply Checks.and
  · apply Checks.all e
    exact (Checks.lt Reads.self.snd.fst i.fst.lift).and (Checks.lt Reads.self.snd.snd i.fst.lift)
  apply Checks.and (testDegree e)
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and
  · simpa only [not_lt] using Checks.lengthLe p k
  refine Checks.and ?_ (testFinal e p)
  apply Checks.all d
  apply Checks.imp (Decoded.Reads.ltLen Reads.self.snd.fst p.lift)
  exact testOk i.lift d.lift p.lift Reads.self.snd.fst

/-! ### Encoding length and membership -/

private theorem tableBound {m n : ℕ} (hm : m ≤ 4 * n) :
    (bitEncode (table m)).length ≤ (4 * n + 1) * (2 * (12 * n + 1) + 1) := by
  refine (length_bitEncode_list_le (m := 12 * n + 1) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [table] using hm))
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have hj' := List.mem_range.mp hj
  have hs := size_le_self j
  have hz := list_nat_encode_length_le (List.replicate j 0) 0 (by simp)
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  simp only [List.length_replicate] at hz
  omega

private theorem certBound {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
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
  have hrows : (bitEncode p).length ≤ 3 * x.length * (2 * (x.length + 5) + 1) := by
    refine (length_bitEncode_list_le (m := x.length + 5) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro r h
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have ht : r.1.size ≤ 2 := (Nat.size_le_size (hr r h).1).trans (by decide)
    have hv := Nat.size_le_size (hr r h).2.le
    omega
  rw [length_bitEncode_prod]
  nlinarith

/-- **CODE GENERATION ON A ONE-REGISTER MACHINE belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem codeGenerationOnAOneRegisterMachine_mem_NP :
    codeGenerationOnAOneRegisterMachineDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hr := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable Instance := polyDecodable_prod hn (polyDecodable_prod hr hn)
  have hc : PolyDecodable Cert := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_list hn))) hr
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ CodeGenerationOnAOneRegisterMachineFeasible i)
    hi hc (Polynomial.C 256 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    testCheck (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [codeGenerationOnAOneRegisterMachineDec, hx]
  · obtain ⟨p, h, hp, hr⟩ := complete hg.1 hg.2
    exact ⟨_, h, by simpa using certBound hx hp hr⟩

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine
