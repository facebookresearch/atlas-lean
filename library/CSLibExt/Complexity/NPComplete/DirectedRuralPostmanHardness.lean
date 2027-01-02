/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedRuralPostmanDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal.Paths
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.Perm.Subperm

/-!
# SAT reduces to Directed Rural Postman

The polynomial-time many-one reduction preserves the decision on every bit string.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedRuralPostman

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev Edge := ℕ × ℕ
private abbrev Arc := ℕ × ℕ × ℕ

private def required (u : ℕ) : Arc := (2 * u, 2 * u + 1, 1)
private def transition (e : Edge) : Arc := (2 * e.1 + 1, 2 * e.2, 0)
private def endpoints (a : Arc) : Edge := (a.1, a.2.1)
private def closeEdges (s t n : ℕ) (es : List Edge) : List Edge := (n, s) :: (t, n) :: es
private def requiredArcs (n : ℕ) : List Arc := (List.range (n + 1)).map required

private def instanceOf (s t n : ℕ) (es : List Edge) : DirectedRuralPostmanInstance :=
  (2 * (n + 1), requiredArcs n ++ (closeEdges s t n es).map transition,
    (requiredArcs n).map endpoints, n + 1)

private theorem required_inj : Function.Injective required := by
  intro u v h
  have := congrArg Prod.fst h
  simp only [required] at this
  omega

private theorem required_ne_transition (u : ℕ) (e : Edge) : required u ≠ transition e := by
  intro h
  have := congrArg (fun a : Arc => a.2.2) h
  simp [required, transition] at this

private theorem closeEdges_nodup {s t n : ℕ} {es : List Edge} (ht : t < n) (hd : es.Nodup)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : (closeEdges s t n es).Nodup := by
  simp only [closeEdges, List.nodup_cons, List.mem_cons, not_or, hd, and_true]
  refine ⟨⟨?_, fun h => Nat.lt_irrefl _ (he _ h).1⟩, fun h => Nat.lt_irrefl _ (he _ h).2⟩
  intro h
  exact ht.ne (Prod.mk.inj h).1.symm

private theorem instance_wf {s t n : ℕ} {es : List Edge} (hs : s < n) (ht : t < n)
    (hd : es.Nodup) (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (instanceOf s t n es) := by
  have hr : Function.Injective (endpoints ∘ required) := by
    intro u v h
    have := congrArg Prod.fst h
    simp only [Function.comp_apply, endpoints, required] at this
    omega
  have hc : Function.Injective (endpoints ∘ transition) := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    have h' := Prod.mk.inj h
    change 2 * u + 1 = 2 * u' + 1 ∧ 2 * v = 2 * v' at h'
    exact Prod.ext (by omega) (by omega)
  have hb : ∀ e ∈ closeEdges s t n es, e.1 < n + 1 ∧ e.2 < n + 1 := by
    intro e h
    simp only [closeEdges, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · obtain ⟨_, _⟩ := he e h
      omega
  refine ⟨by simp [instanceOf], ?_, ?_, ?_, by simp [instanceOf]⟩
  · intro a ha
    simp only [instanceOf, List.mem_append, requiredArcs, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨u, hu, rfl⟩ | ⟨e, hu, rfl⟩
    · simp only [instanceOf, required]; omega
    · obtain ⟨_, _⟩ := hb _ hu
      simp only [instanceOf, transition]; omega
  · change ((requiredArcs n ++ (closeEdges s t n es).map transition).map endpoints).Nodup
    rw [List.map_append, requiredArcs, List.map_map, List.map_map, List.nodup_append]
    refine ⟨List.nodup_range.map hr, (closeEdges_nodup ht hd he).map hc, ?_⟩
    intro a ha b hb hab
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
    have := congrArg Prod.fst hab
    simp only [Function.comp_apply, endpoints, required, transition] at this
    omega
  · intro e he
    exact List.mem_map.mpr (by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact ⟨a, List.mem_append_left _ ha, rfl⟩)

private def follows : ℕ → List Arc → ℕ → Prop
  | start, [], stop => start = stop
  | start, a :: w, stop => start = a.1 ∧ follows a.2.1 w stop

private theorem follows_append (x y : ℕ) (a b : List Arc) :
    follows x (a ++ b) y ↔ ∃ z, follows x a z ∧ follows z b y := by
  induction a generalizing x with
  | nil => simp [follows]
  | cons a as ih => simp only [List.cons_append, follows, ih, ← exists_and_left, and_assoc]

private theorem follows_iff (x y : ℕ) (w : List Arc) (hw : w ≠ []) : follows x w y ↔
    w.IsChain (fun a b => a.2.1 = b.1) ∧ w.head?.map Prod.fst = some x ∧
    w.getLast?.map (fun a => a.2.1) = some y := by
  induction w generalizing x with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => simp [follows, eq_comm, and_comm]
    | cons b bs =>
      change (x = a.1 ∧ follows a.2.1 (b :: bs) y) ↔ _
      rw [ih _ (List.cons_ne_nil _ _)]
      simp only [List.isChain_cons_cons, List.head?_cons, Option.map_some,
        Option.some.injEq, List.getLast?_cons_cons]
      constructor
      · rintro ⟨h, hc, hab, hy⟩; exact ⟨⟨hab.symm, hc⟩, h.symm, hy⟩
      · rintro ⟨⟨hab, hc⟩, h, hy⟩; exact ⟨h.symm, hc, hab.symm, hy⟩

private theorem follows_closed (w : List Arc) : (∃ x, follows x w x) ↔
    w.IsChain (fun a b => a.2.1 = b.1) ∧
      w.getLast?.map (fun a => a.2.1) = w.head?.map Prod.fst := by
  cases w with
  | nil => simp [follows]
  | cons a as =>
    simp only [follows_iff _ _ _ (List.cons_ne_nil _ _), List.head?_cons, Option.map_some,
      Option.some.injEq]
    constructor
    · rintro ⟨x, h, rfl, hx⟩; exact ⟨h, hx⟩
    · rintro ⟨h, hx⟩; exact ⟨a.1, h, rfl, hx⟩

private theorem feasible_iff (i : DirectedRuralPostmanInstance) :
    DirectedRuralPostmanFeasible i ↔ ∃ w : List Arc, (∀ a ∈ w, a ∈ i.2.1) ∧
      (∃ x, follows x w x) ∧ (∀ e ∈ i.2.2.1, ∃ a ∈ w, endpoints a = e) ∧
      (w.map fun a => a.2.2).sum ≤ i.2.2.2 := by
  constructor
  · rintro ⟨w, hi, hc, hl, hr, hb⟩
    refine ⟨w.map (arc i), ?_, ?_, ?_, by simpa [List.map_map]⟩
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      rw [arc, List.getD_eq_getElem _ _ (hi j hj)]
      exact List.getElem_mem _
    · rw [follows_closed, List.isChain_map, List.getLast?_map, List.head?_map]
      exact ⟨hc, by simpa [Option.map_map, Function.comp_def] using hl⟩
    · intro e he
      obtain ⟨j, hj, h⟩ := hr e he
      exact ⟨arc i j, List.mem_map.mpr ⟨j, hj, rfl⟩, h⟩
  · rintro ⟨w, hm, hc, hr, hb⟩
    let idx := fun a => i.2.1.idxOf a
    have hi : ∀ a ∈ w, idx a < i.2.1.length := fun a ha => List.idxOf_lt_length_iff.mpr (hm a ha)
    have hidx : (w.map idx).map (arc i) = w := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id w]
      apply List.map_congr_left
      intro a ha
      simp only [Function.comp_apply, id_eq, arc]
      rw [List.getD_eq_getElem _ _ (hi a ha)]
      exact List.getElem_idxOf (hi a ha)
    rw [follows_closed, ← hidx, List.isChain_map, List.getLast?_map, List.head?_map] at hc
    refine ⟨w.map idx, ?_, hc.1, by simpa [Option.map_map, Function.comp_def] using hc.2, ?_, ?_⟩
    · intro j hj
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
      exact hi a ha
    · intro e he
      obtain ⟨a, ha, h⟩ := hr e he
      rw [← hidx, List.mem_map] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      exact ⟨j, hj, h⟩
    · rw [← hidx, List.map_map] at hb
      exact hb

private def expand (stop : ℕ) : List ℕ → List Arc
  | [] => []
  | u :: us => required u :: transition (u, us.headD stop) :: expand stop us

private theorem chain_append_stop_cons (R : ℕ → ℕ → Prop) (u n : ℕ) (p : List ℕ) :
    ((u :: p) ++ [n]).IsChain R ↔ R u (p.headD n) ∧ (p ++ [n]).IsChain R := by
  simp [List.isChain_cons]

private theorem follows_expand (p : List ℕ) (n : ℕ) :
    follows (2 * p.headD n) (expand n p) (2 * n) := by
  induction p with
  | nil => rfl
  | cons u p ih => simpa [expand, required, transition, follows] using ih

private theorem expand_mem {s t n : ℕ} {es : List Edge} (p : List ℕ)
    (hp : ∀ u ∈ p, u < n + 1) (hc : (p ++ [n]).IsChain (fun u v => (u, v) ∈ closeEdges s t n es)) :
    ∀ a ∈ expand n p, a ∈ (instanceOf s t n es).2.1 := by
  induction p with
  | nil => simp [expand]
  | cons u p ih =>
    rw [chain_append_stop_cons] at hc
    intro a ha
    simp only [expand, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_range.mpr (hp u (by simp)), rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hc.1, rfl⟩)
    · exact ih (fun v hv => hp v (List.mem_cons_of_mem _ hv)) hc.2 a ha

private theorem expand_cost (p : List ℕ) (n : ℕ) :
    ((expand n p).map fun a => a.2.2).sum = p.length := by
  induction p with
  | nil => rfl
  | cons u p ih => simp [expand, required, transition, ih, Nat.add_comm]

private theorem mem_expand_required (p : List ℕ) (n u : ℕ) :
    required u ∈ expand n p ↔ u ∈ p := by
  induction p with
  | nil => simp [expand]
  | cons v p ih => simp [expand, required_inj.eq_iff, required_ne_transition, ih]

private theorem arc_kind {s t n : ℕ} {es : List Edge} {a : Arc}
    (ha : a ∈ (instanceOf s t n es).2.1) :
    (∃ u < n + 1, a = required u) ∨ ∃ e ∈ closeEdges s t n es, a = transition e := by
  simpa only [instanceOf, requiredArcs, List.mem_append, List.mem_map, List.mem_range, eq_comm]
    using ha

private theorem read_expand {s t n : ℕ} {es : List Edge} :
    ∀ (w : List Arc) (u : ℕ), follows (2 * u) w (2 * n) →
      (∀ a ∈ w, a ∈ (instanceOf s t n es).2.1) →
      ∃ p : List ℕ, expand n p = w ∧ p.headD n = u ∧
        (p ++ [n]).IsChain (fun v v' => (v, v') ∈ closeEdges s t n es)
  | [], u, hw, _ => by
    have heq : 2 * u = 2 * n := hw
    exact ⟨[], rfl, show n = u by omega, by simp⟩
  | a :: w, u, hw, hm => by
    obtain ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩ := arc_kind (hm a (by simp))
    · change 2 * u = 2 * v ∧ follows (2 * v + 1) w (2 * n) at hw
      have huv : u = v := by omega
      subst v
      cases w with
      | nil => simp only [follows] at hw; omega
      | cons b bs =>
        obtain ⟨v, _, rfl⟩ | ⟨⟨v, z⟩, hz, rfl⟩ := arc_kind (hm b (by simp))
        · have hbad : 2 * u + 1 = 2 * v := hw.2.1
          omega
        · have heq : 2 * u + 1 = 2 * v + 1 := hw.2.1
          have huv : u = v := by omega
          subst v
          have hw' : follows (2 * z) bs (2 * n) := hw.2.2
          obtain ⟨p, he, hh, hc⟩ := read_expand bs z hw' (fun a ha => hm a (by simp [ha]))
          refine ⟨u :: p, ?_, rfl, (chain_append_stop_cons _ _ _ _).mpr ⟨?_, hc⟩⟩
          · rw [expand, hh, he]
          · rwa [hh]
    · change 2 * u = 2 * e.1 + 1 ∧ _ at hw
      omega

private theorem forward {s t n : ℕ} {es : List Edge} {p : List ℕ}
    (hp : IsHamPath n es s t p) : DirectedRuralPostmanFeasible (instanceOf s t n es) := by
  obtain ⟨hd, hlen, hbound, hh, ht, hc⟩ := hp
  have he : (p ++ [n]).IsChain (fun u v => (u, v) ∈ closeEdges s t n es) := by
    rw [List.isChain_append]
    exact ⟨hc.imp fun u v h => by simp [closeEdges, Path.arc] at h ⊢; tauto, by simp,
      by simp [ht, closeEdges]⟩
  have hhead : p.headD n = s := by
    cases p with
    | nil => simp at hh
    | cons u us => simpa using hh
  have hpcover : ∀ u < n, u ∈ p := by
    have hsub : p ⊆ List.range n := fun u hu => List.mem_range.mpr (hbound u hu)
    obtain ⟨l, hp, hl⟩ := List.subperm_iff.mp (hd.subperm hsub)
    have heq : p = l := hl.eq_of_length (by simpa [hlen] using hp.length_eq.symm)
    intro u hu
    exact heq ▸ (hp.mem_iff.mpr (List.mem_range.mpr hu))
  rw [feasible_iff]
  refine ⟨required n :: transition (n, s) :: expand n p, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨n, by simp, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(n, s), by simp [closeEdges], rfl⟩)
    · exact expand_mem p (fun u hu => Nat.lt_succ_of_lt (hbound u hu)) he a ha
  · refine ⟨2 * n, ?_⟩
    rw [← hhead]
    simpa [follows, required, transition] using follows_expand p n
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    refine ⟨required u, ?_, rfl⟩
    rw [List.mem_range] at hu
    by_cases h : u = n
    · simp [h]
    · simp [mem_expand_required, hpcover u (by omega)]
  · simp [required, transition, expand_cost, hlen, instanceOf, Nat.add_comm]

private theorem backward {s t n : ℕ} {es : List Edge} (hs : s < n) (ht : t < n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h : DirectedRuralPostmanFeasible (instanceOf s t n es)) :
  ∃ p : List ℕ, IsHamPath n es s t p := by
  obtain ⟨w, hm, ⟨x, hx⟩, hr, hb⟩ := (feasible_iff _).mp h
  have hreq (u : ℕ) (hu : u < n + 1) : required u ∈ w := by
    obtain ⟨a, ha, hp⟩ := hr (endpoints (required u))
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩, rfl⟩)
    have hp' := congrArg Prod.fst hp
    obtain ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩ := arc_kind (hm a ha)
    · simp only [endpoints, required] at hp'
      rwa [show u = v by omega]
    · simp only [endpoints, required, transition] at hp'
      omega
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (hreq n (by omega))
  obtain ⟨y, hl, hright⟩ := (follows_append _ _ _ _).mp hx
  obtain ⟨rfl, hr'⟩ := hright
  have hrot : follows (2 * n + 1) (r ++ l) (2 * n) :=
    (follows_append _ _ _ _).mpr ⟨x, hr', hl⟩
  have hmem : ∀ a ∈ r ++ l, a ∈ (instanceOf s t n es).2.1 := by
    intro a ha
    apply hm a
    simp only [List.mem_append, List.mem_cons] at ha ⊢
    tauto
  cases hrotList : r ++ l with
  | nil => simp [hrotList, follows] at hrot
  | cons a w =>
    have ha := hmem a (by simp [hrotList])
    rw [hrotList] at hrot hmem
    obtain ⟨v, _, rfl⟩ | ⟨⟨v, z⟩, hz, rfl⟩ := arc_kind ha
    · change 2 * n + 1 = 2 * v ∧ _ at hrot
      omega
    · change 2 * n + 1 = 2 * v + 1 ∧ follows (2 * z) w (2 * n) at hrot
      have hv : v = n := by omega
      subst v
      have hz' : z = s := by
        simp only [closeEdges, List.mem_cons, Prod.mk.injEq, true_and] at hz
        rcases hz with hz | ⟨hnt, _⟩ | hz
        · exact hz
        · omega
        · have := (he _ hz).1; omega
      subst z
      obtain ⟨p, hpw, hhead, hchain⟩ := read_expand w s hrot.2 (fun a hm => hmem a (by simp [hm]))
      have hplen : p.length ≤ n := by
        have hc : ((r ++ l).map fun a => a.2.2).sum = p.length := by
          rw [hrotList, ← hpw]
          simp [transition, expand_cost]
        simp only [List.map_append, List.sum_append] at hc
        simp only [instanceOf, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          required] at hb
        omega
      have hcover : List.range n ⊆ p := by
        intro u hu
        rw [← mem_expand_required p n, hpw]
        have hu' := List.mem_range.mp hu
        have h := hreq u (by omega)
        have hh : required u ∈ r ++ l := by
          simp only [List.mem_append, List.mem_cons] at h ⊢
          rcases h with h | h | h
          · exact Or.inr h
          · exact (hu'.ne (required_inj h)).elim
          · exact Or.inl h
        simpa [hrotList, required_ne_transition] using hh
      obtain ⟨q, hperm, hsub⟩ := List.subperm_iff.mp (List.nodup_range.subperm hcover)
      have hq : List.range n = q := hsub.eq_of_length (by
        have hp := hperm.length_eq
        have hle := hsub.length_le
        simp only [List.length_range] at hle ⊢
        omega)
      have hp : (List.range n).Perm p := hq ▸ hperm
      have hpb : ∀ u ∈ p, u < n := fun u hu => List.mem_range.mp (hp.mem_iff.mpr hu)
      have hne : p ≠ [] := by
        intro hh
        have hlen := hp.length_eq
        simp [hh] at hlen
        omega
      rw [List.isChain_append] at hchain
      have hlast : p.getLast? = some t := by
        have hget := List.getLast?_eq_some_getLast hne
        have ht' := hchain.2.2 (p.getLast hne) (by simp [hget]) n (by simp)
        have hb' := hpb _ (List.getLast_mem hne)
        simp only [closeEdges, List.mem_cons, Prod.mk.injEq, and_true] at ht'
        rcases ht' with ⟨hh, _⟩ | hh | hh
        · omega
        · exact hget.trans (congrArg some hh)
        · have := (he _ hh).2; omega
      refine ⟨p, hp.nodup_iff.mp List.nodup_range, by simpa using hp.length_eq.symm,
        hpb, ?_, hlast, ?_⟩
      · cases p <;> simp_all [List.headD]
      · apply hchain.1.imp_of_mem_imp
        intro u v hu hv hc
        have hbu := hpb u hu
        have hbv := hpb v hv
        simp only [closeEdges, List.mem_cons, Prod.mk.injEq] at hc
        refine ⟨?_, hbu, hbv⟩
        rcases hc with ⟨h, _⟩ | ⟨_, h⟩ | h
        · omega
        · omega
        · exact h

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Bits := List Bool
private abbrev UnaryPath := Bits × Bits × Bits × List (Bits × Bits)
private def unary (n : ℕ) : Bits := List.replicate n true
private def quoteBits (w : Bits) : Bits := w.flatMap fun b => [true, b]
private def unitBits : Bits := bitEncode ([true] : Bits)

-- The three header fields and the second endpoint of each edge need one level of framing.
-- The first endpoint of an edge sits in both the product frame and the enclosing list frame.
private def readStep (q : Fin 5) (b : Bool) : Fin 5 × Bits :=
  if b then (q, if q = 3 then quoteBits (quoteBits unitBits) else quoteBits unitBits)
  else match q with
    | 0 => (1, [false])
    | 1 => (2, [false])
    | 2 => (3, [false])
    | 3 => (4, [true, false])
    | 4 => (3, [false])

private def readPath (q : Fin 5) : Bits → Bits := scan readStep (fun _ => []) q

private theorem quote_delimit_append (a b : Bits) :
    delimit (a ++ b) = quoteBits a ++ delimit b := FrameMap.delimit_append a b

private theorem encode_unary_succ (n : ℕ) :
    bitEncode (unary (n + 1)) = unitBits ++ bitEncode (unary n) := rfl

private theorem read_one (q : Fin 5) (hq : q ≠ 3) (n : ℕ) (r : Bits) :
    readPath q (unary n ++ false :: r) = delimit (bitEncode (unary n)) ++
      readPath (readStep q false).1 r := by
  induction n with
  | zero => fin_cases q <;> first | rfl | exact (hq rfl).elim
  | succ n ih =>
    change (readStep q true).2 ++ readPath (readStep q true).1 (unary n ++ false :: r) = _
    rw [show readStep q true = (q, quoteBits unitBits) by simp [readStep, hq], ih,
      encode_unary_succ, quote_delimit_append, List.append_assoc]

private theorem read_edge (u v : ℕ) (r : Bits) :
    readPath 3 (unary u ++ false :: (unary v ++ false :: r)) =
      delimit (bitEncode (unary u, unary v)) ++ readPath 3 r := by
  induction u with
  | zero =>
    change true :: false :: readPath 4 (unary v ++ false :: r) = _
    rw [read_one 4 (by decide)]
    rfl
  | succ u ih =>
    change quoteBits (quoteBits unitBits) ++
      readPath 3 (unary u ++ false :: (unary v ++ false :: r)) = _
    rw [ih]
    simp only [PolyRaw.encode_pair, encode_unary_succ, quote_delimit_append, List.append_assoc]

private theorem read_edges (es : List Edge) :
    readPath 3 (edgeBits es) = bitEncode (es.map fun e => (unary e.1, unary e.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    change readPath 3 ((unary u ++ false :: (unary v ++ [false])) ++ edgeBits es) = _
    rw [List.append_assoc, List.cons_append, List.append_assoc, List.singleton_append,
      read_edge, ih]
    rfl

private theorem read_path (s t n : ℕ) (es : List Edge) :
    readPath 0 (Path.encodeP s t n es) =
      bitEncode (unary s, unary t, unary n, es.map fun e => (unary e.1, unary e.2)) := by
  rw [Path.encodeP, encodeE_eq]
  change readPath 0
    (unary s ++ false :: (unary t ++ false :: (unary n ++ false :: edgeBits es))) = _
  rw [read_one 0 (by decide), show (readStep 0 false).1 = 1 by rfl,
    read_one 1 (by decide), show (readStep 1 false).1 = 2 by rfl,
    read_one 2 (by decide), show (readStep 2 false).1 = 3 by rfl, read_edges]
  rfl

private def transform (x : UnaryPath) : DirectedRuralPostmanInstance :=
  instanceOf x.1.length x.2.1.length x.2.2.1.length
    (x.2.2.2.map fun e => (e.1.length, e.2.length))

private theorem poly_transform : PolyRaw transform := by
  open PolyRaw in
  have hdouble : PolyRaw (fun a : ℕ => 2 * a) :=
    (PolyRaw.comp (pair PolyRaw.id PolyRaw.id) BinaryNatArith.natAdd_raw).congr
      (fun a => (two_mul a).symm)
  have haddone : PolyRaw (fun a : ℕ => 2 * a + 1) := PolyRaw.comp hdouble succ
  have hreq : PolyRaw required := pair hdouble (pair haddone (const 1))
  have hleft : PolyRaw (fun e : Edge => 2 * e.1 + 1) :=
    PolyRaw.comp (f := fun e : Edge => e.1) (g := fun a : ℕ => 2 * a + 1) fst haddone
  have hright : PolyRaw (fun e : Edge => 2 * e.2) := PolyRaw.comp snd hdouble
  have htrans : PolyRaw transition := pair hleft (pair hright (const 0))
  have hep : PolyRaw endpoints := pair fst (PolyRaw.comp snd fst)
  have hlen : PolyRaw (List.length : Bits → ℕ) := length
  have hs : PolyRaw (fun x : UnaryPath => x.1.length) := PolyRaw.comp fst hlen
  have htail : PolyRaw (fun x : UnaryPath => x.2.2) := PolyRaw.comp snd snd
  have htField : PolyRaw (fun x : UnaryPath => x.2.1) := PolyRaw.comp snd fst
  have hnField : PolyRaw (fun x : UnaryPath => x.2.2.1) := PolyRaw.comp htail fst
  have ht := PolyRaw.comp htField hlen
  have hn := PolyRaw.comp hnField hlen
  have hb := PolyRaw.comp hn succ
  have hpairLen : PolyRaw (fun e : Bits × Bits => (e.1.length, e.2.length)) :=
    pair (PolyRaw.comp fst hlen) (PolyRaw.comp snd hlen)
  have hlist := listMap (f := fun (_ : UnaryPath) (e : Bits × Bits) => (e.1.length, e.2.length))
    (PolyRaw.comp htail snd) (PolyRaw.comp snd hpairLen)
  have hclose : PolyRaw (fun x : UnaryPath =>
      closeEdges x.1.length x.2.1.length x.2.2.1.length
        (x.2.2.2.map fun e => (e.1.length, e.2.length))) :=
    cons (pair hn hs) (cons (pair ht hn) hlist)
  have hrange := PolyRaw.range hb (Polynomial.X + 1) (fun x => by
    have h := length_le_encode_list x.2.2.1
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      PolyRaw.encode_prod, List.length_append, length_delimit]
    omega)
  have hreqs := listMap (f := fun (_ : UnaryPath) u => required u) hrange
    (PolyRaw.comp snd hreq)
  have htransitions := listMap (f := fun (_ : UnaryPath) e => transition e) hclose
    (PolyRaw.comp snd htrans)
  have hrequired := listMap (f := fun (_ : UnaryPath) a => endpoints a) hreqs
    (PolyRaw.comp snd hep)
  exact pair (PolyRaw.comp hb hdouble) (pair (append hreqs htransitions) (pair hrequired hb))

/-- **SAT reduces to DIRECTED RURAL POSTMAN.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND27]; Lenstra and Rinnooy Kan
(1976). -/
public theorem satDec_polyManyOneRed_directedRuralPostman :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedRuralPostmanDec := by
  obtain ⟨G, hG, hGe⟩ := poly_transform
  have hp : IsPolyTime (readPath 0) := polyScan _ _ _
  refine ⟨fun x => G (readPath 0 (reduceHam x)), (isPolyTime_reduceHam.comp hp).comp hG, ?_⟩
  intro x
  change Cslib.CookLevin.satDec x = directedRuralPostmanDec (G (readPath 0 (reduceHam x)))
  obtain ⟨s, t, n, es, hx, hs, ht, hd, he⟩ := HamiltonianPathUndirected.Internal.ham_range x
  rw [satDec_eq_hamPathDec_reduceHam, hx, read_path, hGe, Bool.eq_iff_iff, hamPathDec_encodeP]
  have htrans : transform (unary s, unary t, unary n, es.map fun e => (unary e.1, unary e.2)) =
      instanceOf s t n es := by
    simp [transform, unary, List.map_map, Function.comp_def]
  rw [htrans, directedRuralPostmanDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, instance_wf hs ht hd he, true_and]
  exact ⟨fun ⟨p, hp⟩ => forward hp, backward hs ht he⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedRuralPostman
