/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachineDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Nodup
import Mathlib.Order.WellFounded

/-!
# Code generation on a one-register machine belongs to NP

Start with an empty register and exactly the leaves in memory. For a well-formed, feasible
instance, use a feasible program if the budget is at most three times the arc count. Otherwise,
compute the nonleaves in dependency order, using at most three instructions per nonleaf:
load an operand, compute the vertex and store it.

Each trace row records an instruction tag and the resulting register value. Before a step,
memory consists of the leaves and the vertices stored in earlier rows. If every row passes its
instruction check and every arc source appears as a register value, the graph is acyclic. On a
well-formed instance, a trace passing these row checks that leaves all roots in memory visits
every arc source.

For a well-formed, feasible instance with canonical encoding length `n`, the trace constructed
by `complete` passes the check and uses at most `3 * n * (2 * (n + 5) + 1)` bits when encoded.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private abbrev Instance := CodeGenerationOnAOneRegisterMachineInstance
private abbrev Rows := List (ℕ × ℕ)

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

private def row (p : Rows) (j : ℕ) := p.getD j (0, 0)
private def prev (p : Rows) (j : ℕ) := (row ((0, 0) :: p) j).2

private def known (E p : Rows) (j v : ℕ) : Prop :=
  leaf E v ∨ (1, v) ∈ p.take j

private def ok (i : Instance) (p : Rows) (j : ℕ) : Prop :=
  let r := row p j
  let u := prev p j
  r.2 < i.1 ∧ ((r.1 = 0 ∧ known i.2.1 p j r.2) ∨
    (0 < j ∧ ((r.1 = 1 ∧ u = r.2) ∨ (r.1 = 2 ∧ (r.2, u) ∈ i.2.1 ∧
      ∀ a ∈ i.2.1, a.1 = r.2 → a.2 = u ∨ known i.2.1 p j a.2))))

private def check (i : Instance) (p : Rows) : Prop :=
  let E := i.2.1
  E.Nodup ∧ bounded i ∧ degree E ∧ 0 < i.2.2 ∧ ¬ i.2.2 < p.length ∧
    (∀ j ∈ List.range p.length, ok i p j) ∧
    (∀ e ∈ E, ∃ r ∈ p, r.2 = e.1) ∧
    (∀ e ∈ E, root E e.1 → (1, e.1) ∈ p)

private theorem prev_succ (p : Rows) (j : ℕ) : prev p (j + 1) = (row p j).2 := by
  simp [prev, row, List.getD_eq_getElem?_getD]

private theorem known_succ {E p : Rows} {j v : ℕ} (hj : j < p.length) :
    known E p (j + 1) v ↔ known E p j v ∨ row p j = (1, v) := by
  rw [known, known, List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton,
    row, List.getD_eq_getElem _ _ hj, or_assoc, eq_comm]

-- If a nonleaf occurs for the first time, its operands must already be available.
private def seen (E p : Rows) (j v : ℕ) : Prop :=
  leaf E v ∨ ∃ k < j, (row p k).2 = v

private theorem known_seen {E p : Rows} {j v : ℕ} :
    known E p j v → seen E p j v := by
  rintro (h | h)
  · exact .inl h
  obtain ⟨k, hk, he⟩ := List.mem_take_iff_getElem.mp h
  refine .inr ⟨k, (lt_min_iff.mp hk).1, ?_⟩
  rw [row, List.getD_eq_getElem _ _ (lt_min_iff.mp hk).2, he]

private theorem dependencies {i : Instance} {p : Rows}
    (ho : ∀ j < p.length, ok i p j) {n : ℕ} (hn : n ≤ p.length)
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

private theorem acyclic {i : Instance} {p : Rows}
    (ho : ∀ j < p.length, ok i p j) (hs : ∀ e ∈ i.2.1, ∃ r ∈ p, r.2 = e.1) :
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
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨j, hj, by rw [row, List.getD_eq_getElem _ _ hj, her, hv]⟩
  exact fun v h => wf.transGen.irrefl.irrefl v (Relation.transGen_swap.mpr h)

private theorem coverage {i : Instance} {p : Rows} (hw : WellFormed i)
    (ho : ∀ j < p.length, ok i p j)
    (hr : ∀ v : Fin i.1, (∀ w, ¬ (Graph i).Adj w v) → known i.2.1 p p.length v) :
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
  · rw [row, List.getD_eq_getElem _ _ hk] at hkv
    exact ⟨_, List.getElem_mem hk, hkv⟩

/-! ### Relating the rows to machine states -/

private def represents (i : Instance) (p : Rows) (j : ℕ)
    (s : MachineState i.1) : Prop :=
  (∀ u : ℕ, (∃ v : Fin i.1, s.1 = some v ∧ v.val = u) ↔ 0 < j ∧ prev p j = u) ∧
  ∀ v : Fin i.1, v ∈ s.2 ↔ known i.2.1 p j v

private theorem start {i : Instance} (hb : bounded i) (p : Rows) :
    represents i p 0 (initial i) := by
  simp [represents, initial, known, leaf_iff hb]

private theorem advance {i : Instance} {p : Rows} {j : ℕ} {s : MachineState i.1}
    (hj : j < p.length) (hs : represents i p j s) (v : Fin i.1) (hv : (row p j).2 = v)
    (M : Set (Fin i.1)) (hm : ∀ w : Fin i.1, w ∈ M ↔ w ∈ s.2 ∨ row p j = (1, w.val)) :
    represents i p (j + 1) (some v, M) := by
  constructor
  · simp [prev_succ, hv]
  · intro w
    rw [known_succ hj, ← hs.2]
    exact hm w

private theorem execute {i : Instance} {p : Rows} {j : ℕ} {s : MachineState i.1}
    (hj : j < p.length) (hs : represents i p j s) (ho : ok i p j) :
    ∃ a t, Step i s a t ∧ represents i p (j + 1) t := by
  obtain ⟨r, M⟩ := s
  let v : Fin i.1 := ⟨(row p j).2, ho.1⟩
  have same (hn : (row p j).1 ≠ 1) : represents i p (j + 1) (some v, M) := by
    apply advance hj hs v rfl
    intro w
    exact or_iff_left (fun he => hn (congrArg Prod.fst he)) |>.symm
  rcases ho.2 with ⟨ha, hm⟩ | ⟨hp, h⟩
  · exact ⟨.load v, _, ⟨(hs.2 v).mpr hm, rfl⟩, same (by omega)⟩
  obtain ⟨u, hu, he⟩ := (hs.1 _).mpr ⟨hp, rfl⟩
  rcases h with ⟨ha, h⟩ | ⟨ha, he', hall⟩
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

private theorem recordStep {i : Instance} {p : Rows} {j : ℕ}
    {s t : MachineState i.1} {a : Instruction i.1} {v : Fin i.1}
    (hb : bounded i) (hj : j < p.length) (hs : represents i p j s) (h : Step i s a t)
    (hv : t.1 = some v) (hr : row p j = (tag a, v.val)) :
    ok i p j ∧ represents i p (j + 1) t := by
  obtain ⟨r, M⟩ := s
  have same (hn : tag a ≠ 1) : represents i p (j + 1) (some v, M) := by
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
    refine ⟨⟨v.isLt, .inr ⟨hp, .inr ⟨rfl, by rwa [heq], ?_⟩⟩⟩,
      same (by simp [tag])⟩
    rintro ⟨x, y⟩ hxy hx
    change x = v.val at hx
    subst x
    let z : Fin i.1 := ⟨y, (hb _ hxy).2⟩
    by_cases hz : z = u
    · exact .inl ((congrArg Fin.val hz).trans heq.symm)
    · exact .inr ((hs.2 z).mp (hall z hxy hz))

private theorem sound {i : Instance} {p : Rows} (h : check i p) :
    WellFormed i ∧ CodeGenerationOnAOneRegisterMachineFeasible i := by
  obtain ⟨hd, hb, hg, hk, hn, hall, hs, hr⟩ := h
  have ho (j : ℕ) (hj : j < p.length) := hall j (List.mem_range.mpr hj)
  refine ⟨⟨hd, hb, acyclic ho hs, (degree_iff hb).mp hg, hk⟩, ?_⟩
  have build (n : ℕ) (hn : n ≤ p.length) :
      ∃ t, run i (initial i) n t ∧ represents i p n (t n) := by
    induction n with
    | zero => exact ⟨fun _ => initial i, ⟨rfl, by simp⟩, start hb p⟩
    | succ n ih =>
      obtain ⟨t, ht, ht'⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨a, s, ha, hs'⟩ := execute hn ht' (ho n hn)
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
    rw [List.take_length]
    exact heq ▸ hr e he (heq.symm ▸ (root_iff hb v).mpr hv)

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : CodeGenerationOnAOneRegisterMachineFeasible i) :
    ∃ p : Rows, check i p ∧ p.length ≤ 3 * i.2.1.length ∧
      ∀ r ∈ p, r.1 ≤ 2 ∧ r.2 < i.1 := by
  obtain ⟨n, t, ht, hk, hn, hr⟩ := small hw hf
  choose a ha using fun j : Fin n => ht.2 j j.isLt
  choose v hv using fun j : Fin n => output (ha j)
  let p : Rows := List.ofFn fun j : Fin n => (tag (a j), (v j).val)
  have hlen : p.length = n := List.length_ofFn
  have step (j : ℕ) (hj : j < n) (h : represents i p j (t j)) :
      ok i p j ∧ represents i p (j + 1) (t (j + 1)) := by
    apply recordStep hw.2.1 (by omega) h (ha ⟨j, hj⟩) (hv ⟨j, hj⟩)
    rw [row, List.getD_eq_getElem _ _ (by omega : j < p.length)]
    exact List.getElem_ofFn _
  have rep (j : ℕ) (hj : j ≤ n) : represents i p j (t j) := by
    induction j with
    | zero => rw [ht.1]; exact start hw.2.1 p
    | succ j ih => exact (step j hj (ih (by omega))).2
  have ho (j : ℕ) (hj : j < p.length) := (step j (by omega) (rep j (by omega))).1
  have roots (u : Fin i.1) (hu : ∀ w, ¬ (Graph i).Adj w u) : known i.2.1 p p.length u := by
    rw [hlen]
    exact ((rep n le_rfl).2 u).mp (hr u hu)
  refine ⟨p, ⟨hw.1, hw.2.1, (degree_iff hw.2.1).mpr hw.2.2.2.1,
    hw.2.2.2.2, not_lt.mpr (hlen.le.trans hk), fun j hj => ho j (List.mem_range.mp hj),
    coverage hw ho roots, ?_⟩, hlen.le.trans hn, ?_⟩
  · intro e he hu
    let u : Fin i.1 := ⟨e.1, (hw.2.1 e he).1⟩
    have h := (roots u ((root_iff hw.2.1 u).mp hu)).resolve_left fun hl => hl e he rfl
    rwa [List.take_length] at h
  · intro r hr'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr'
    exact ⟨show tag (a j) ≤ 2 by cases a j <;> simp [tag], (v j).isLt⟩

/-! ### Polynomial-time verification and membership -/

open Classical in
private theorem polyCheck : PolyRaw (fun z : Instance × Rows => decide (check z.1 z.2)) := by
  simp only [check, bounded, degree, ok, known, prev, row, ← List.dedup_eq_self]
  simp only [↓List.decide_forall_mem, ↓List.decide_exists_mem, ↓Bool.decide_and, ↓Bool.decide_or,
    ↓decide_not, ↓imp_iff_not_or]
  simp only [leaf, root, List.decide_forall_mem, imp_false, decide_not]
  fun_prop

private theorem certBound {i : Instance} {p : Rows} (hp : p.length ≤ 3 * i.2.1.length)
    (hr : ∀ r ∈ p, r.1 ≤ 2 ∧ r.2 < i.1) :
    (bitEncode p).length ≤ 3 * (bitEncode i).length * (2 * ((bitEncode i).length + 5) + 1) := by
  have hi := length_bitEncode_prod i
  rw [length_bitEncode_prod i.2, BinaryNatEncoding.length_bitEncode] at hi
  have he := PolyRaw.length_le_encode_list i.2.1
  refine (length_bitEncode_list_le (m := (bitEncode i).length + 5) ?_).trans
    (Nat.mul_le_mul_right _ (by omega))
  intro r h
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have ht : r.1.size ≤ 2 := (Nat.size_le_size (hr r h).1).trans (by decide)
  have hv := Nat.size_le_size (hr r h).2.le
  omega

/-- **CODE GENERATION ON A ONE-REGISTER MACHINE belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem codeGenerationOnAOneRegisterMachine_mem_NP :
    codeGenerationOnAOneRegisterMachineDec ∈ Cslib.Complexity.NP := by
  classical
  have cr := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dr := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have ci : PolyCanonical Instance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod cr polyCanonical_nat)
  have di : PolyDecodable Instance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod dr polyDecodable_nat)
  refine mem_NP_of_polyRaw ci di cr dr
    (P := fun i => WellFormed i ∧ CodeGenerationOnAOneRegisterMachineFeasible i)
    (fun x => ?_) polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (3 * Polynomial.X * (2 * (Polynomial.X + 5) + 1)) (fun i hg => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [codeGenerationOnAOneRegisterMachineDec, hx]
  · obtain ⟨p, h, hp, hr⟩ := complete hg.1 hg.2
    exact ⟨p, decide_eq_true h, by simpa using certBound hp hr⟩

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine
