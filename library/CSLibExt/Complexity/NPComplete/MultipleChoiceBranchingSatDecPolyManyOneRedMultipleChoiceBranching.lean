/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Nodup
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MULTIPLE CHOICE BRANCHING

* `satDec_polyManyOneRed_multipleChoiceBranching`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching

section Helpers

open BitstringEncoding ComplexityTheory
open Cslib.Complexity
open Cslib.Complexity.Karp

private abbrev Edge := ℕ × ℕ
private abbrev Arc := ℕ × ℕ × ℕ × ℕ

private def arcOf (e : Edge) : Arc := (e.1, e.2, 1, e.1)

private def eligible (s t n : ℕ) (e : Edge) : Prop :=
  e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ e.1 ≠ t ∧ e.2 ≠ s

-- Add a fresh source with one arc to the old source. All arcs have unit weight.
private def instanceOf (s n : ℕ) (es : List Edge) : MultipleChoiceBranchingInstance :=
  (n + 1, ((n, s) :: es).map arcOf, n)

private theorem instanceOf_wellFormed {s t n : ℕ} {es : List Edge}
    (hs : s < n) (hd : es.Nodup) (he : ∀ e ∈ es, eligible s t n e) :
    WellFormed (instanceOf s n es) := by
  have hroot : (n, s) ∉ es := fun h => (Nat.lt_irrefl n) (he _ h).1
  refine ⟨?_, ?_, by change 0 < n; omega⟩
  · simpa [instanceOf, arcOf, List.map_map, Function.comp_def, Prod.eta] using
      List.nodup_cons.mpr ⟨hroot, hd⟩
  · simp only [instanceOf, List.mem_map, List.mem_cons, forall_exists_index, and_imp]
    intro a e hm ha
    subst a
    rcases hm with rfl | hm
    · exact ⟨Nat.lt_succ_self _, Nat.lt_succ_of_lt hs, Nat.ne_of_gt hs, Nat.zero_lt_one⟩
    · obtain ⟨hu, hv, huv, _, _⟩ := he _ hm
      exact ⟨Nat.lt_succ_of_lt hu, Nat.lt_succ_of_lt hv, huv, Nat.zero_lt_one⟩

-- The adjacent pairs in a path, in the order in which the path traverses them.
private def pathEdges : List ℕ → List Edge
  | u :: v :: rest => (u, v) :: pathEdges (v :: rest)
  | _ => []

private theorem pathEdges_heads (p : List ℕ) : (pathEdges p).map Prod.snd = p.tail := by
  induction p using pathEdges.induct with
  | case1 u v rest ih =>
    simp only [pathEdges, List.map_cons, List.tail_cons] at ih ⊢
    rw [ih]
  | case2 p h => cases p with
    | nil => rfl
    | cons a p => cases p with
      | nil => rfl
      | cons b p => exact (h a b p rfl).elim

private theorem pathEdges_tails (p : List ℕ) : (pathEdges p).map Prod.fst = p.dropLast := by
  induction p using pathEdges.induct with
  | case1 u v rest ih =>
    simp [pathEdges, List.dropLast_cons_cons, ih]
  | case2 p h => cases p with
    | nil => rfl
    | cons a p => cases p with
      | nil => rfl
      | cons b p => exact (h a b p rfl).elim

private theorem pathEdges_rel {r : ℕ → ℕ → Prop} {p : List ℕ} (hp : p.IsChain r) :
    ∀ e ∈ pathEdges p, r e.1 e.2 := by
  induction p using pathEdges.induct with
  | case1 u v rest ih =>
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hp.rel
    · exact ih hp.of_cons e hm
  | case2 p h =>
    cases p with
    | nil => simp [pathEdges]
    | cons a p =>
      cases p with
      | nil => simp [pathEdges]
      | cons b p => exact (h a b p rfl).elim

private theorem pathEdges_rank {p : List ℕ} (hp : p.Nodup) {e : Edge}
    (he : e ∈ pathEdges p) : p.idxOf e.1 < p.idxOf e.2 := by
  induction p using pathEdges.induct with
  | case1 u v rest ih =>
    have hn := List.nodup_cons.mp hp
    rcases List.mem_cons.mp he with rfl | he
    · have huv : u ≠ v := fun h => hn.1 (h ▸ List.mem_cons_self)
      simp [huv]
    · have hu : e.1 ∈ v :: rest := by
        have hm := List.mem_map_of_mem (f := Prod.fst) he
        rw [pathEdges_tails] at hm
        exact (List.dropLast_sublist _).subset hm
      have hv : e.2 ∈ v :: rest := by
        have hm := List.mem_map_of_mem (f := Prod.snd) he
        rw [pathEdges_heads] at hm
        exact List.mem_cons_of_mem _ hm
      have h₁ : e.1 ≠ u := fun h => hn.1 (h ▸ hu)
      have h₂ : e.2 ≠ u := fun h => hn.1 (h ▸ hv)
      simpa [List.idxOf_cons, Ne.symm h₁, Ne.symm h₂] using
        Nat.succ_lt_succ (ih hn.2 he)
  | case2 p h =>
    cases p with
    | nil => simp [pathEdges] at he
    | cons a p =>
      cases p with
      | nil => simp [pathEdges] at he
      | cons b p => exact (h a b p rfl).elim

private theorem sum_unit {α : Type} (l : List α) : (l.map (fun _ => (1 : ℕ))).sum = l.length := by
  simp

private theorem pathEdges_feasible {s n : ℕ} {es : List Edge} {p : List ℕ}
    (hp : p.Nodup) (hl : p.length = n + 1)
    (he : pathEdges p ⊆ (n, s) :: es) :
    MultipleChoiceBranchingFeasible (instanceOf s n es) := by
  classical
  let selected := ((n, s) :: es).filter (· ∈ pathEdges p)
  have hm (e : Edge) : e ∈ selected ↔ e ∈ pathEdges p := by
    simpa [selected] using (and_iff_right_of_imp (fun h => he h) :
      (e ∈ (n, s) :: es ∧ e ∈ pathEdges p) ↔ e ∈ pathEdges p)
  have hheads : ((pathEdges p).map Prod.snd).Nodup :=
    pathEdges_heads p ▸ hp.sublist (List.tail_sublist p)
  have htails : ((pathEdges p).map Prod.fst).Nodup :=
    pathEdges_tails p ▸ hp.sublist (List.dropLast_sublist p)
  have hnd := List.Nodup.of_map Prod.snd hheads
  have hlen : (pathEdges p).length = n := by
    have h := congrArg List.length (pathEdges_heads p)
    simp only [List.length_map, List.length_tail, hl] at h
    omega
  refine ⟨selected.map arcOf, List.filter_sublist.map _, ?_, ?_, ?_, ?_⟩
  · have h := hnd.length_le_of_subset
      (fun e h => (hm e).2 h)
    change n ≤ ((selected.map arcOf).map (fun a => a.2.2.1)).sum
    rw [List.map_map]
    change n ≤ (selected.map (fun _ => (1 : ℕ))).sum
    rw [sum_unit]
    omega
  · simp only [List.mem_map, forall_exists_index, and_imp]
    rintro a e he rfl b f hf rfl hab
    congr 1
    exact (List.nodup_map_iff_inj_on hnd).mp hheads e ((hm _).1 he) f ((hm _).1 hf) hab
  · intro v hv
    have hstep {x y : ℕ}
        (h : ∃ a ∈ selected.map arcOf, a.1 = x ∧ a.2.1 = y) :
        p.idxOf x < p.idxOf y := by
      obtain ⟨_, hm', rfl, rfl⟩ := h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm'
      exact pathEdges_rank hp ((hm _).1 he)
    have hlt {x y : ℕ}
        (h : Relation.TransGen (fun x y => ∃ a ∈ selected.map arcOf, a.1 = x ∧ a.2.1 = y) x y) :
        p.idxOf x < p.idxOf y := by
      induction h with
      | single h => exact hstep h
      | tail _ h ih => exact ih.trans (hstep h)
    exact (Nat.lt_irrefl _) (hlt hv)
  · simp only [List.mem_map, forall_exists_index, and_imp]
    rintro a e he rfl b f hf rfl hab
    congr 1
    exact (List.nodup_map_iff_inj_on hnd).mp htails e ((hm _).1 he) f ((hm _).1 hf) hab

private theorem forward {s t n : ℕ} {es clean : List Edge} {p : List ℕ}
    (hc : ∀ e, e ∈ clean ↔ e ∈ es ∧ eligible s t n e)
    (hp : IsHamPath n es s t p) : MultipleChoiceBranchingFeasible (instanceOf s n clean) := by
  obtain ⟨hd, hl, hb, hh, ht, hp⟩ := hp
  have hn : n ∉ p := fun h => (Nat.lt_irrefl n) (hb _ h)
  have hstart : p = s :: p.tail := by cases p <;> simp_all
  have hnoHead : s ∉ p.tail := by
    nth_rw 1 [hstart] at hd
    exact (List.nodup_cons.mp hd).1
  have hnoTail : t ∉ p.dropLast := by
    obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp ht
    rw [List.dropLast_append_cons]
    change t ∉ l ++ []
    rw [List.append_nil]
    intro h
    exact (List.pairwise_append.mp hd).2.2 t h t (by simp) rfl
  apply pathEdges_feasible (p := n :: p)
    (List.nodup_cons.mpr ⟨hn, hd⟩) (by simp [hl])
  intro e he
  nth_rw 1 [hstart] at he
  rcases List.mem_cons.mp he with rfl | he
  · exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    apply (hc e).2
    have hr := pathEdges_rel hp e (hstart.symm ▸ he)
    have hmem : e ∈ pathEdges p := hstart.symm ▸ he
    have hm₁ := List.mem_map_of_mem (f := Prod.fst) hmem
    have hm₂ := List.mem_map_of_mem (f := Prod.snd) hmem
    rw [pathEdges_tails] at hm₁
    rw [pathEdges_heads] at hm₂
    exact ⟨hr.1, hr.2.1, hr.2.2, fun h => (pathEdges_rank hd hmem).ne (congrArg p.idxOf h),
      fun h => hnoTail (h ▸ hm₁), fun h => hnoHead (h ▸ hm₂)⟩

private def along (es : List Edge) (u v : ℕ) : Prop := (u, v) ∈ es

private theorem complete_vertices {l : List ℕ} {n : ℕ}
    (hd : l.Nodup) (hb : ∀ x ∈ l, x < n) (hl : n ≤ l.length) :
    ∀ x < n, x ∈ l := by
  have hsub : l.toFinset ⊆ Finset.range n := by
    simpa [Finset.subset_iff] using hb
  have hcard : (Finset.range n).card ≤ l.toFinset.card := by
    simpa [List.toFinset_card_of_nodup hd] using hl
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  intro x hx
  apply List.mem_toFinset.mp
  rw [he]
  exact Finset.mem_range.mpr hx

private theorem reach_of_predecessors {r : ℕ → ℕ → Prop} {root n : ℕ}
    (hb : ∀ {u v}, r u v → u < n ∧ v < n)
    (hc : ∀ v, ¬ Relation.TransGen r v v)
    (hp : ∀ v < n, v ≠ root → ∃ u, r u v) (v : ℕ) (hv : v < n) :
    Relation.ReflTransGen r root v := by
  let rFin (u v : Fin n) := r u.val v.val
  let rTrans := Relation.TransGen rFin
  let : IsTrans (Fin n) rTrans := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  let : Std.Irrefl rTrans :=
    ⟨fun u h => hc u.val (Relation.TransGen.lift Fin.val (fun _ _ h => h) u u h)⟩
  have wf : WellFounded rTrans := Finite.wellFounded_of_trans_of_irrefl _
  suffices h : ∀ u : Fin n, Relation.ReflTransGen r root u.val from h ⟨v, hv⟩
  intro u
  induction u using wf.induction with
  | h u ih =>
    by_cases he : u.val = root
    · rw [he]
    · obtain ⟨a, ha⟩ := hp u.val u.isLt he
      exact (ih ⟨a, (hb ha).1⟩ (Relation.TransGen.single ha)).tail ha

private theorem list_of_reach {r : ℕ → ℕ → Prop} {u v : ℕ}
    (h : Relation.ReflTransGen r u v) :
    ∃ l, (u :: l).IsChain r ∧ (u :: l).getLast? = some v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, rfl⟩
  | head hab _ ih =>
    obtain ⟨l, hc, hl⟩ := ih
    exact ⟨_ :: l, List.isChain_cons_cons.mpr ⟨hab, hc⟩, by simpa using hl⟩

private theorem mem_terminal_chain {r : ℕ → ℕ → Prop}
    (hout : ∀ {a b c}, r a b → r a c → b = c)
    {t : ℕ} (ht : ∀ b, ¬ r t b) {a v : ℕ} {l : List ℕ}
    (hl : (a :: l).IsChain r) (he : (a :: l).getLast? = some t)
    (h : Relation.ReflTransGen r a v) : v ∈ a :: l := by
  induction l generalizing a with
  | nil =>
    have e : a = t := by simpa using he
    rcases h.cases_head with rfl | ⟨b, hab, _⟩
    · simp
    · exact (ht b (e ▸ hab)).elim
  | cons b l ih =>
    rcases h.cases_head with rfl | ⟨c, hac, hcv⟩
    · simp
    · have e := hout hac hl.rel
      exact List.mem_cons_of_mem _ (ih hl.of_cons (by simpa using he) (e ▸ hcv))

private theorem terminal_chain_nodup {r : ℕ → ℕ → Prop}
    (hacyc : ∀ v, ¬ Relation.TransGen r v v) {l : List ℕ} (hl : l.IsChain r) :
    l.Nodup := by
  let : IsTrans ℕ (Relation.TransGen r) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have hchain : l.IsChain (Relation.TransGen r) := hl.imp (fun {_ _} h => .single h)
  apply hchain.pairwise.imp
  intro a b h he
  subst b
  exact hacyc a h

-- At the weight threshold, every old vertex has a predecessor. Acyclicity forces
-- all vertices to be reachable from the fresh source, and the classes force a single path.
private theorem backward {s t n : ℕ} {es clean : List Edge}
    (ht : t < n) (hnodup : clean.Nodup)
    (hc : ∀ e, e ∈ clean ↔ e ∈ es ∧ eligible s t n e)
    (hf : MultipleChoiceBranchingFeasible (instanceOf s n clean)) (hs : s < n) :
    ∃ p, IsHamPath n es s t p := by
  obtain ⟨arcs, ha, hw, hhead, hacyc, htail⟩ := hf
  have hroot : (n, s) ∉ clean := fun h => (Nat.lt_irrefl _) ((hc _).mp h).2.1
  obtain ⟨edges, hedges, rfl⟩ := List.sublist_map_iff.mp ha
  have hm {e : Edge} (h : e ∈ edges) : e = (n, s) ∨ e ∈ clean :=
    List.mem_cons.mp (hedges.subset h)
  have hb {u v : ℕ} (h : along edges u v) : u < n + 1 ∧ v < n := by
    rcases hm h with h | h
    · cases h
      exact ⟨by omega, hs⟩
    · have he := ((hc _).mp h).2
      exact ⟨by have := he.1; omega, he.2.1⟩
  have hn := List.nodup_cons.mpr ⟨hroot, hnodup⟩ |>.sublist hedges
  have hh : (edges.map Prod.snd).Nodup := by
    apply (List.nodup_map_iff_inj_on hn).mpr
    intro e he f hf hef
    exact congrArg (fun a : Arc => (a.1, a.2.1))
      (hhead _ (List.mem_map_of_mem (f := arcOf) he) _ (List.mem_map_of_mem (f := arcOf) hf) hef)
  have hl : n ≤ edges.length := by
    change n ≤ ((edges.map arcOf).map (fun a => a.2.2.1)).sum at hw
    rw [List.map_map] at hw
    change n ≤ (edges.map (fun _ => (1 : ℕ))).sum at hw
    rwa [sum_unit] at hw
  have hin : ∀ v < n, ∃ u, along edges u v := by
    intro v hv
    have hm' := complete_vertices hh (fun x hx => by
      obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp hx
      exact (hb he).2) (by simpa using hl) v hv
    obtain ⟨⟨u, w⟩, he, rfl⟩ := List.mem_map.mp hm'
    exact ⟨u, he⟩
  have hr {u v : ℕ} (h : along edges u v) :
      ∃ a ∈ edges.map arcOf, a.1 = u ∧ a.2.1 = v :=
    ⟨arcOf (u, v), List.mem_map_of_mem (f := arcOf) h, rfl, rfl⟩
  have hac (v : ℕ) : ¬ Relation.TransGen (along edges) v v :=
    fun h => hacyc v (Relation.TransGen.mono (fun _ _ h => hr h) v v h)
  have hreach (v : ℕ) (hv : v < n + 1) : Relation.ReflTransGen (along edges) n v :=
    reach_of_predecessors (fun h => ⟨(hb h).1, by have := (hb h).2; omega⟩)
      hac (fun v h₁ h₂ => hin v (by omega)) v hv
  obtain ⟨p, hp, hlast⟩ := list_of_reach (hreach t (by omega))
  have hd := terminal_chain_nodup hac hp
  have hexit (b : ℕ) : ¬ along edges t b := by
    intro h
    rcases hm h with h | h
    · have := congrArg Prod.fst h
      simp at this
      omega
    · exact ((hc _).mp h).2.2.2.2.1 rfl
  have hout {u v w : ℕ} (hv : along edges u v) (hw : along edges u w) : v = w :=
    congrArg (fun a : Arc => a.2.1)
      (htail _ (List.mem_map_of_mem (f := arcOf) hv) _ (List.mem_map_of_mem (f := arcOf) hw) rfl)
  have hcontains (v : ℕ) (hv : v < n) : v ∈ p := by
    simpa [show v ≠ n by omega] using
      mem_terminal_chain (r := along edges) hout hexit hp hlast (hreach v (by omega))
  have hbound (v : ℕ) (hv : v ∈ p) : v < n := by
    have hmem : v ∈ (pathEdges (n :: p)).map Prod.snd := by
      rw [pathEdges_heads]
      exact hv
    obtain ⟨⟨u, v'⟩, he, rfl⟩ := List.mem_map.mp hmem
    exact (hb (pathEdges_rel hp _ he)).2
  have hd' := (List.nodup_cons.mp hd).2
  have hlen : p.length = n := by
    have h₁ := hd'.length_le_of_subset (l₂ := List.range n)
      (fun v hv => List.mem_range.mpr (hbound v hv))
    have h₂ := (List.nodup_range (n := n)).length_le_of_subset
      (l₂ := p) (fun v hv => hcontains v (List.mem_range.mp hv))
    simpa using le_antisymm h₁ h₂
  cases p with
  | nil => simp at hlen; omega
  | cons a p =>
    have hstart : a = s := by
      rcases hm hp.rel with h | h
      · exact congrArg Prod.snd h
      · exact False.elim ((Nat.lt_irrefl _) ((hc _).mp h).2.1)
    refine ⟨a :: p, hd', hlen, hbound, by simpa using hstart, by simpa using hlast, ?_⟩
    have lift {q : List ℕ} (h : q.IsChain (along edges)) (hq : ∀ u ∈ q, u < n) :
        q.IsChain (Path.arc n es) := by
      induction q with
      | nil => simp
      | cons u q ih =>
        cases q with
        | nil => simp
        | cons v q =>
          apply List.isChain_cons_cons.mpr
          refine ⟨?_, ih h.of_cons (fun x hx => hq x (List.mem_cons_of_mem _ hx))⟩
          rcases hm h.rel with he | he
          · have hu := hq u List.mem_cons_self
            have h' : u = n := congrArg Prod.fst he
            omega
          · have he' := (hc _).mp he
            exact ⟨he'.1, he'.2.1, he'.2.2.1⟩
    exact lift hp.of_cons hbound

open Computability Function
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime _⟩

private theorem polyBinaryLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  let c := UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨v, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨v, U, by simpa [c, S, UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

-- Reserve enough room in each unary field to pay for its copies in the output.
private def padded (n : ℕ) : Bits := delimit (delimit (delimit (List.replicate n true)))

private def expand : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then List.replicate 16 true else delimit (padded 0)))
    (fun _ => []) ()

private theorem polyExpand : IsPolyTime expand := polyScan _ _ _

private theorem expand_unary (n : ℕ) (r : Bits) :
    expand (List.replicate n true ++ false :: r) = delimit (padded n) ++ expand r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    change List.replicate 16 true ++ expand (List.replicate n true ++ false :: r) = _
    rw [ih, ← List.append_assoc]
    simp [padded, List.replicate_succ, delimit]

@[local simp] private theorem firstFrame_single (p : Bits) : firstFrame (delimit p) = p := by
  simpa only [List.append_nil] using firstFrame_delimit p []

@[local simp] private theorem afterFrame_single (p : Bits) : afterFrame (delimit p) = [] := by
  simpa only [List.append_nil] using afterFrame_delimit p []

private def unaryPayload (x : Bits) : Bits := firstFrame (firstFrame (firstFrame x))

private theorem polyUnaryPayload : IsPolyTime unaryPayload :=
  (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame

private theorem unaryPayload_padded (n : ℕ) : unaryPayload (padded n) = List.replicate n true := by
  simp [unaryPayload, padded]

private theorem unaryPayload_length (x : Bits) : 8 * (unaryPayload x).length ≤ x.length := by
  have h₁ := length_frames x
  have h₂ := length_frames (firstFrame x)
  have h₃ := length_frames (firstFrame (firstFrame x))
  unfold unaryPayload
  omega

private def binary (x : Bits) : Bits := encodeNat (unaryPayload x).length

private theorem polyBinary : IsPolyTime binary := polyUnaryPayload.comp polyBinaryLength

private theorem binary_padded (n : ℕ) : binary (padded n) = encodeNat n := by
  simp [binary, unaryPayload_padded]

private theorem binary_length (x : Bits) : 8 * (binary x).length ≤ x.length := by
  have h := unaryPayload_length x
  have h' : (unaryPayload x).length.size ≤ (unaryPayload x).length :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  simpa [binary, BinaryNatEncoding.length_encodeNat] using
    (show 8 * (unaryPayload x).length.size ≤ x.length by omega)

private def nextFrame (x : Bits) : Bits := firstFrame (afterFrame x)

private theorem polyNextFrame : IsPolyTime nextFrame := polyAfterFrame.comp polyFirstFrame

private def skipTwo (x : Bits) : Bits := afterFrame (afterFrame x)

private theorem polySkipTwo : IsPolyTime skipTwo := polyAfterFrame.comp polyAfterFrame

private def arcPayload (u v : Bits) : Bits :=
  delimit u ++ delimit v ++ delimit (encodeNat 1) ++ u

private theorem polyArcPayload {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => arcPayload (u x) (v x)) := by
  simpa only [arcPayload, comp_apply] using polyAppend
    (polyAppend (polyAppend (hu.comp polyDelimit) (hv.comp polyDelimit))
      (polyConst (delimit (encodeNat 1)))) hu

private theorem arcPayload_encode (e : Edge) :
    arcPayload (encodeNat e.1) (encodeNat e.2) = bitEncode (arcOf e) := by
  change _ = delimit (bitEncode e.1) ++
    (delimit (bitEncode e.2) ++ (delimit (bitEncode (1 : ℕ)) ++ bitEncode e.1))
  simp only [arcPayload, List.append_assoc, BinaryNatEncoding.bitEncode_nat]

private theorem encode_arcs_cons (e : Edge) (es : List Edge) :
    bitEncode ((e :: es).map arcOf) =
      delimit (arcPayload (encodeNat e.1) (encodeNat e.2)) ++ bitEncode (es.map arcOf) := by
  rw [arcPayload_encode]
  rfl

private def sameEdge (x y : Bits) : Bool :=
  decide (decodeNat (firstFrame x) = decodeNat (firstFrame y)) &&
    decide (decodeNat (nextFrame x) = decodeNat (nextFrame y))

private theorem polySameEdge : IsPolyTime (fun x => sameEdge (firstFrame x) (afterFrame x)) :=
  (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)).combine
    Bool.and (polyNatEq (polyFirstFrame.comp polyNextFrame) (polyAfterFrame.comp polyNextFrame))

private theorem sameEdge_encode (e f : Edge) :
    sameEdge (arcPayload (encodeNat e.1) (encodeNat e.2))
      (arcPayload (encodeNat f.1) (encodeNat f.2)) = decide (e = f) := by
  obtain ⟨u, v⟩ := e
  obtain ⟨w, z⟩ := f
  simp [sameEdge, nextFrame, arcPayload, List.append_assoc, decode_encodeNat, Prod.mk.injEq]

private theorem seen_encode (e : Edge) (es : List Edge) :
    anyF sameEdge (arcPayload (encodeNat e.1) (encodeNat e.2)) (bitEncode (es.map arcOf)) =
      decide (e ∈ es) := by
  change anyF _ _ (((es.map arcOf).map bitEncode).map delimit).flatten = _
  rw [anyF, undelimitBlocks_flatten_delimit]
  change ((es.map arcOf).map bitEncode).any _ = _
  induction es with
  | nil => rfl
  | cons f es ih =>
    simp only [List.map_cons, List.any_cons, ← arcPayload_encode f, sameEdge_encode,
      List.mem_cons, Bool.decide_or, ih]

private def goodEdge (c u v : Bits) : Bool :=
  let n := firstFrame (skipTwo c)
  decide (decodeNat u < decodeNat n) && decide (decodeNat v < decodeNat n) &&
    !decide (decodeNat u = decodeNat v) && !decide (decodeNat u = decodeNat (nextFrame c)) &&
    !decide (decodeNat v = decodeNat (firstFrame c))

private theorem polyGoodEdge {c u v : Bits → Bits}
    (hc : IsPolyTime c) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => goodEdge (c x) (u x) (v x)) := by
  have hn := (hc.comp polySkipTwo).comp polyFirstFrame
  exact ((((polyNatLt hu hn).combine Bool.and (polyNatLt hv hn)).combine Bool.and
    (polyNotB (polyNatEq hu hv))).combine Bool.and
    (polyNotB (polyNatEq hu (hc.comp polyNextFrame)))).combine Bool.and
    (polyNotB (polyNatEq hv (hc.comp polyFirstFrame)))

private def context (s t n : ℕ) : Bits :=
  delimit (encodeNat s) ++ delimit (encodeNat t) ++ delimit (encodeNat n) ++ encodeNat (n + 1)

private theorem goodEdge_encode (s t n : ℕ) (e : Edge) :
    goodEdge (context s t n) (encodeNat e.1) (encodeNat e.2) =
      decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ e.1 ≠ t ∧ e.2 ≠ s) := by
  apply Bool.eq_iff_iff.mpr
  simp [goodEdge, context, nextFrame, skipTwo, List.append_assoc, decode_encodeNat, and_assoc]

-- The two leading frames hold the fixed context and the arc list built so far.
-- The suffix holds the unary edge fields that still need to be processed.
private def workState (c acc rest : Bits) : Bits := delimit c ++ delimit acc ++ rest

private theorem polyWorkState {c acc rest : Bits → Bits}
    (hc : IsPolyTime c) (ha : IsPolyTime acc) (hr : IsPolyTime rest) :
    IsPolyTime (fun x => workState (c x) (acc x) (rest x)) :=
  polyAppend (polyAppend (hc.comp polyDelimit) (ha.comp polyDelimit)) hr

private def step (x : Bits) : Bits :=
  let c := firstFrame x
  let acc := nextFrame x
  let rest := skipTwo x
  let u := binary (firstFrame rest)
  let v := binary (nextFrame rest)
  let a := arcPayload u v
  if rest.isEmpty then x
  else workState c
    (if goodEdge c u v && !anyF sameEdge a acc then delimit a ++ acc else acc) (skipTwo rest)

private theorem polyStep : IsPolyTime step := by
  have hu := (polySkipTwo.comp polyFirstFrame).comp polyBinary
  have hv := (polySkipTwo.comp polyNextFrame).comp polyBinary
  have ha := polyArcPayload hu hv
  have hg := polyGoodEdge polyFirstFrame hu hv
  exact polyIte (polySkipTwo.comp polyIsEmpty) polyId
    (polyWorkState polyFirstFrame
      (polyIte (hg.combine Bool.and (polyNotB (polyAnyF polySameEdge ha polyNextFrame)))
        (polyAppend (ha.comp polyDelimit) polyNextFrame) polyNextFrame)
      (polySkipTwo.comp polySkipTwo))

private theorem step_length (x : Bits) : (step x).length ≤ x.length + 24 := by
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := length_frames (skipTwo x)
  have h₄ := length_frames (afterFrame (skipTwo x))
  have h₅ := binary_length (firstFrame (skipTwo x))
  have h₆ := binary_length (nextFrame (skipTwo x))
  have h₇ : (encodeNat 1).length = 1 := rfl
  unfold step
  dsimp only
  split
  · omega
  · split <;> simp only [workState, arcPayload, List.length_append, length_delimit, h₇]
    all_goals simp only [nextFrame, skipTwo] at *
    all_goals omega

private def init (x : Bits) : Bits :=
  let s := binary (firstFrame x)
  let t := binary (nextFrame x)
  let n := firstFrame (skipTwo x)
  let extra := encodeNat (true :: unaryPayload n).length
  workState (delimit s ++ delimit t ++ delimit (binary n) ++ extra) []
    (afterFrame (skipTwo x))

private theorem polyInit : IsPolyTime init := by
  have hn := polySkipTwo.comp polyFirstFrame
  have hx := ((hn.comp polyUnaryPayload).comp (polyAppend (polyConst [true]) polyId)).comp
    polyBinaryLength
  exact polyWorkState
    (polyAppend (polyAppend (polyAppend
      ((polyFirstFrame.comp polyBinary).comp polyDelimit)
      ((polyNextFrame.comp polyBinary).comp polyDelimit))
      ((hn.comp polyBinary).comp polyDelimit)) hx)
    (polyConst []) (polySkipTwo.comp polyAfterFrame)

private def finish (x : Bits) : Bits :=
  let c := firstFrame x
  let n := firstFrame (skipTwo c)
  let total := afterFrame (skipTwo c)
  delimit total ++ delimit (delimit (arcPayload n (firstFrame c)) ++ nextFrame x) ++ n

private theorem polyFinish : IsPolyTime finish := by
  have h := polyFirstFrame.comp polySkipTwo
  have hn := h.comp polyFirstFrame
  exact polyAppend (polyAppend ((h.comp polyAfterFrame).comp polyDelimit)
    ((polyAppend ((polyArcPayload hn (polyFirstFrame.comp polyFirstFrame)).comp polyDelimit)
      polyNextFrame).comp polyDelimit)) hn

private def edgeLoop (x : Bits) : Bits := step^[(bitEncode x).length + 1] x

private def transform : Bits → Bits := (finish ∘ edgeLoop) ∘ (init ∘ expand)

private theorem polyEdgeLoop : IsPolyTime edgeLoop := by
  apply IsPolyTime.iterate (β := Bits) (f := step) polyStep 72
  intro x
  simp only [length_bitEncode_bits]
  have := step_length x
  omega

private theorem polyTransform : IsPolyTime transform :=
  IsPolyTime.comp (f := init ∘ expand) (g := finish ∘ edgeLoop)
    (polyExpand.comp polyInit) (polyEdgeLoop.comp polyFinish)

private def framedEdges : List Edge → Bits
  | [] => []
  | (u, v) :: es => delimit (padded u) ++ delimit (padded v) ++ framedEdges es

private theorem expand_edges (es : List Edge) :
    expand (edgeBits es) = framedEdges es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [HamVerify.edgeBits_cons, expand_unary, expand_unary, ih]
    simp [framedEdges, List.append_assoc]

private theorem init_encode (s t n : ℕ) (es : List Edge) :
    init (expand (Path.encodeP s t n es)) = workState (context s t n) [] (framedEdges es) := by
  change init (expand (List.replicate s true ++ false :: (List.replicate t true ++
    false :: (List.replicate n true ++ false :: edgeBits es)))) = _
  rw [expand_unary, expand_unary, expand_unary, expand_edges]
  simp [init, nextFrame, skipTwo, binary_padded, context, List.append_assoc, unaryPayload_padded]

private noncomputable def insertEdge (s t n : ℕ) (acc : List Edge) (e : Edge) : List Edge :=
  open Classical in
  if eligible s t n e ∧ e ∉ acc then e :: acc else acc

private theorem step_cons (s t n : ℕ) (e : Edge) (es acc : List Edge) :
    step (workState (context s t n) (bitEncode (acc.map arcOf)) (framedEdges (e :: es))) =
      workState (context s t n)
        (bitEncode ((insertEdge s t n acc e).map arcOf)) (framedEdges es) := by
  classical
  obtain ⟨u, v⟩ := e
  have hempty : (delimit (padded u) ++ (delimit (padded v) ++ framedEdges es)).isEmpty = false := by
    cases padded u <;> rfl
  have hkeep :
      (goodEdge (context s t n) (encodeNat u) (encodeNat v) &&
        !anyF sameEdge (arcPayload (encodeNat u) (encodeNat v)) (bitEncode (acc.map arcOf))) =
          decide (eligible s t n (u, v) ∧ (u, v) ∉ acc) := by
    have hg := goodEdge_encode s t n (u, v)
    have hs := seen_encode (u, v) acc
    change goodEdge (context s t n) (encodeNat u) (encodeNat v) = _ at hg
    change anyF sameEdge (arcPayload (encodeNat u) (encodeNat v)) _ = _ at hs
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hg, hs]
    simp [eligible]
  simp only [step, nextFrame, skipTwo, workState, List.append_assoc, firstFrame_delimit,
    afterFrame_delimit, framedEdges, hempty, Bool.false_eq_true, ↓reduceIte, binary_padded,
    hkeep, decide_eq_true_eq]
  by_cases h : eligible s t n (u, v) ∧ (u, v) ∉ acc
  · rw [ite_eq_left h, insertEdge, ite_eq_left h, encode_arcs_cons]
  · rw [ite_eq_right h, insertEdge, ite_eq_right h]

private theorem step_iterate (s t n k : ℕ) (es acc : List Edge) (hk : es.length ≤ k) :
    step^[k] (workState (context s t n) (bitEncode (acc.map arcOf)) (framedEdges es)) =
      workState (context s t n) (bitEncode ((es.foldl (insertEdge s t n) acc).map arcOf)) [] := by
  induction es generalizing k acc with
  | nil =>
    have h : step (workState (context s t n) (bitEncode (acc.map arcOf)) []) =
        workState (context s t n) (bitEncode (acc.map arcOf)) [] := by
      simp [step, workState, skipTwo]
    exact Function.iterate_fixed h k
  | cons e es ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, step_cons, List.foldl_cons]
      exact ih k _ (by simp at hk; omega)

private theorem framedEdges_length (es : List Edge) : es.length ≤ (framedEdges es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [framedEdges, List.length_cons, List.length_append, length_delimit]
    omega

private theorem finish_encode (s t n : ℕ) (acc : List Edge) :
    finish (workState (context s t n) (bitEncode (acc.map arcOf)) []) =
      bitEncode (instanceOf s n acc) := by
  simp only [finish, nextFrame, skipTwo, workState, context, List.append_assoc, firstFrame_delimit,
    afterFrame_delimit, List.append_nil, firstFrame_single]
  change _ = delimit (encodeNat (n + 1)) ++
    (delimit (bitEncode (((n, s) :: acc).map arcOf)) ++ encodeNat n)
  rw [encode_arcs_cons]

private theorem transform_encode (s t n : ℕ) (es : List Edge) :
    transform (Path.encodeP s t n es) =
      bitEncode (instanceOf s n (es.foldl (insertEdge s t n) [])) := by
  let initial := workState (context s t n) [] (framedEdges es)
  have hk : es.length ≤ (bitEncode initial).length + 1 := by
    have h := framedEdges_length es
    simp only [initial, length_bitEncode_bits, workState, List.length_append]
    omega
  have he := step_iterate s t n ((bitEncode initial).length + 1) es [] hk
  change step^[(bitEncode initial).length + 1] initial = _ at he
  simp only [transform, comp_apply, init_encode, edgeLoop]
  change finish (step^[(bitEncode initial).length + 1] initial) = _
  rw [he, finish_encode]

private theorem fold_edges (s t n : ℕ) (es acc : List Edge) (hd : acc.Nodup) :
    (es.foldl (insertEdge s t n) acc).Nodup ∧
      ∀ e, e ∈ es.foldl (insertEdge s t n) acc ↔ e ∈ acc ∨ (e ∈ es ∧ eligible s t n e) := by
  classical
  induction es generalizing acc with
  | nil => simp [hd]
  | cons f es ih =>
    by_cases h : eligible s t n f ∧ f ∉ acc
    · rw [List.foldl_cons, insertEdge, ite_eq_left h]
      obtain ⟨hd', hm⟩ := ih (f :: acc) (List.nodup_cons.mpr ⟨h.2, hd⟩)
      refine ⟨hd', fun e => ?_⟩
      rw [hm]
      simp only [List.mem_cons]
      aesop
    · rw [List.foldl_cons, insertEdge, ite_eq_right h]
      obtain ⟨hd', hm⟩ := ih acc hd
      refine ⟨hd', fun e => ?_⟩
      rw [hm]
      simp only [List.mem_cons]
      aesop

private theorem transform_correct {s t n : ℕ} (hs : s < n) (ht : t < n) (es : List Edge) :
    hamPathDec (Path.encodeP s t n es) =
      multipleChoiceBranchingDec (transform (Path.encodeP s t n es)) := by
  classical
  obtain ⟨hd, he⟩ := fold_edges s t n es [] List.nodup_nil
  simp only [List.not_mem_nil, false_or] at he
  have hw := instanceOf_wellFormed hs hd (fun e h => ((he e).mp h).2)
  rw [Bool.eq_iff_iff, hamPathDec_encodeP, transform_encode]
  simp only [multipleChoiceBranchingDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  exact ⟨fun ⟨_, hp⟩ => forward he hp, fun hf => backward ht hd he hf hs⟩

private theorem transform_reduceHam (x : Bits) :
    hamPathDec (reduceHam x) = multipleChoiceBranchingDec (transform (reduceHam x)) := by
  unfold reduceHam
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact transform_correct (by decide) (by decide) []
  | some φ =>
    unfold toHam
    exact transform_correct (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)))
      (Nat.lt_succ_self _) (hamEdges φ)

private theorem reduction : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec multipleChoiceBranchingDec := by
  have h : IsPolyTime (transform ∘ reduceHam) :=
    isPolyTime_reduceHam.comp polyTransform
  exact ⟨transform ∘ reduceHam, h,
    fun x => (satDec_eq_hamPathDec_reduceHam x).trans (transform_reduceHam x)⟩

end Helpers

/-- **SAT reduces to MULTIPLE CHOICE BRANCHING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND11]. -/
public theorem satDec_polyManyOneRed_multipleChoiceBranching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipleChoiceBranchingDec
    := reduction

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching
