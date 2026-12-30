/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitDefs
import Mathlib.Combinatorics.SimpleGraph.Metric
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# HAMILTONIAN CIRCUIT on chordal bipartite graphs belongs to NP

The certificate gives a cyclic vertex order, a two-coloring, and cuts excluding induced cycles
of length at least six. Each cut separates the endpoints of an induced four-vertex path after
deleting vertices that could give chords or a shorter cycle.

M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996),
291-298.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open SimpleGraph

private theorem cycle_adj_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rcases lt_trichotomy u.val v.val with h | h | h
  · rw [cycleGraph_adj', Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    omega
  · have he : u = v := Fin.ext h
    subst v
    exact ⟨fun h => (h.ne rfl).elim, fun h => (by omega : False).elim⟩
  · rw [cycleGraph_adj', Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    omega

private def Prefix {V : Type*} (A : V → V → Prop) (a b c d : V) : Prop :=
  A a b ∧ A b c ∧ A c d ∧ ¬ A a c ∧ ¬ A b d ∧ ¬ A a d ∧ a ≠ d

private def Allowed {V : Type*} (A : V → V → Prop) (a b c d v : V) : Prop :=
  v = a ∨ v = d ∨
    (v ≠ b ∧ v ≠ c ∧ ¬ A b v ∧ ¬ A c v ∧ ¬ (A a v ∧ A d v))

private def Cut {V : Type*} (A : V → V → Prop) (a b c d : V) (S : Set V) : Prop :=
  d ∈ S ∧ a ∉ S ∧
    ∀ u v, Allowed A a b c d u → Allowed A a b c d v → A u v → u ∈ S → v ∈ S

private def closingGraph {V : Type*} (G : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj u v := Allowed G.Adj a b c d u ∧ Allowed G.Adj a b c d v ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

private theorem shortest_adj_iff {V : Type*} {G : SimpleGraph V} {a d : V}
    (p : G.Walk a d) (hp : p.length = G.dist a d)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  wlog hij : i ≤ j generalizing i j
  · rw [G.adj_comm, this hj hi (by omega : j ≤ i), or_comm]
  constructor
  · intro h
    have he : i ≠ j := fun he => h.ne (congrArg p.getVert he)
    let q := (p.take i).append ((p.drop j).cons h)
    have hq : q.length = i + 1 + (p.length - j) := by
      simp [q, Walk.take_length, Walk.drop_length, min_eq_left hi]
      omega
    have hm := dist_le q
    rw [← hp, hq] at hm
    omega
  · rintro (rfl | h)
    · exact p.adj_getVert_succ (by omega)
    · omega

private theorem longCycle_of_closingPath {V : Type*} (G : SimpleGraph V) {a b c d : V}
    (hp : Prefix G.Adj a b c d) (hr : (closingGraph G a b c d).Reachable a d) :
    ∃ k, 6 ≤ k ∧ (cycleGraph k).IsIndContained G := by
  classical
  let H := closingGraph G a b c d
  obtain ⟨p, hpath, hshort⟩ := hr.exists_path_of_dist
  let m := p.length
  have hne : a ≠ d := hp.2.2.2.2.2.2
  have hpos : 0 < m :=
    Nat.pos_of_ne_zero fun hm => hne (hr.dist_eq_zero_iff.mp (hshort.symm.trans hm))
  have ha : p.getVert 0 = a := Walk.getVert_zero _
  have hd : p.getVert m = d := Walk.getVert_length _
  have hm : 3 ≤ m := by
    have h1 := p.adj_getVert_succ (i := 0) hpos
    rw [ha] at h1
    by_cases h : m = 1
    · have he : p.getVert 1 = d := by simpa only [h] using hd
      rw [he] at h1
      exact (hp.2.2.2.2.2.1 h1.2.2).elim
    by_contra! h'
    have he : m = 2 := by omega
    have h2 := p.adj_getVert_succ (i := 1) (by omega)
    have he' : p.getVert (1 + 1) = d := by simpa only [he] using hd
    rw [he'] at h2
    rcases h1.2.1 with h | h | h
    · rw [h] at h1
      exact (h1.2.2.ne rfl).elim
    · rw [h] at h2
      exact (h2.2.2.ne rfl).elim
    · exact (h.2.2.2.2 ⟨h1.2.2, h2.2.2.symm⟩).elim
  have inside {i : ℕ} (hi : 0 < i) (hj : i < m) :
      p.getVert i ≠ b ∧ p.getVert i ≠ c ∧ ¬ G.Adj b (p.getVert i) ∧
        ¬ G.Adj c (p.getVert i) := by
    rcases (p.adj_getVert_succ hj).1 with h | h | h
    · have := hpath.getVert_injOn (by omega : i ≤ p.length) (by omega : 0 ≤ p.length)
        (h.trans ha.symm)
      omega
    · have := hpath.getVert_injOn (by omega : i ≤ p.length) (le_refl p.length)
        (h.trans hd.symm)
      omega
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have allow (i : ℕ) (hi : i ≤ m) : Allowed G.Adj a b c d (p.getVert i) := by
    rcases eq_or_lt_of_le hi with rfl | h
    · exact Or.inr (Or.inl hd)
    · exact (p.adj_getVert_succ h).1
  have pathAdj (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
      G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
    have h : G.Adj (p.getVert i) (p.getVert j) ↔ H.Adj (p.getVert i) (p.getVert j) :=
      ⟨fun h => ⟨allow i hi, allow j hj, h⟩, fun h => h.2.2⟩
    exact h.trans (shortest_adj_iff p hshort hi hj)
  let f (i : Fin (m + 3)) : V :=
    if i.val ≤ m then p.getVert i.val else if i.val = m + 1 then c else b
  have outside (i : Fin (m + 3)) (hi : m < i.val) :
      i.val = m + 1 ∨ i.val = m + 2 := by omega
  have hbc : b ≠ c := hp.2.1.ne
  have hab : a ≠ b := hp.1.ne
  have hcd : c ≠ d := hp.2.2.1.ne
  have hac : a ≠ c := fun h => hp.2.2.2.2.2.1 (h.symm ▸ hp.2.2.1)
  have hbd : b ≠ d := fun h => hp.2.2.2.2.2.1 (h ▸ hp.1)
  have disjoint (i : ℕ) (hi : i ≤ m) : p.getVert i ≠ b ∧ p.getVert i ≠ c := by
    by_cases h0 : i = 0
    · simpa [h0, ha] using And.intro hab hac
    by_cases hlast : i = m
    · simpa [hlast, hd] using And.intro hbd.symm hcd.symm
    exact ⟨(inside (by omega) (by omega)).1, (inside (by omega) (by omega)).2.1⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    by_cases hi : i.val ≤ m <;> by_cases hj : j.val ≤ m
    · exact hpath.getVert_injOn hi hj (by simpa [f, hi, hj] using h)
    · rcases outside j (by omega) with he | he
      · exact ((disjoint i.val hi).2 (by simpa [f, hi, hj, he] using h)).elim
      · exact ((disjoint i.val hi).1 (by simpa [f, hi, hj, he] using h)).elim
    · rcases outside i (by omega) with he | he
      · exact ((disjoint j.val hj).2 (by simpa [f, hi, hj, he] using h.symm)).elim
      · exact ((disjoint j.val hj).1 (by simpa [f, hi, hj, he] using h.symm)).elim
    · rcases outside i (by omega) with hei | hei <;>
        rcases outside j (by omega) with hej | hej
      · omega
      · exact (hbc.symm (by simpa [f, hi, hj, hei, hej] using h)).elim
      · exact (hbc (by simpa [f, hi, hj, hei, hej] using h)).elim
      · omega
  refine ⟨m + 3, by omega, ⟨⟨⟨f, hinj⟩, ?_⟩⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (cycleGraph (m + 3)).Adj i j
  rw [cycle_adj_iff (by omega)]
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [G.adj_comm, this (by omega : j.val ≤ i.val)]
    tauto
  by_cases hj : j.val ≤ m
  · have hi : i.val ≤ m := hij.trans hj
    simp only [f, hi, hj, ite_true, pathAdj _ _ hi hj]
    omega
  by_cases hi : i.val ≤ m
  · have hc : G.Adj (p.getVert i.val) c ↔ i.val = m := by
      by_cases h0 : i.val = 0
      · simp [h0, ha, hp.2.2.2.1, show 0 ≠ m by omega]
      by_cases hlast : i.val = m
      · simp [hlast, hd, hp.2.2.1.symm]
      have h := (inside (i := i.val) (by omega) (by omega)).2.2.2
      simpa [hlast, G.adj_comm] using h
    have hb : G.Adj (p.getVert i.val) b ↔ i.val = 0 := by
      by_cases h0 : i.val = 0
      · simp [h0, ha, hp.1]
      by_cases hlast : i.val = m
      · simp [hlast, hd, G.adj_comm, hp.2.2.2.2.1, show m ≠ 0 by omega]
      have h := (inside (i := i.val) (by omega) (by omega)).2.2.1
      simpa [h0, G.adj_comm] using h
    have hfi : f i = p.getVert i.val := ite_eq_left hi
    rcases outside j (by omega) with he | he
    · have hfj : f j = c := by
        unfold f
        rw [ite_eq_right hj, ite_eq_left he]
      rw [hfi, hfj, hc]
      omega
    · have hn : j.val ≠ m + 1 := by omega
      have hfj : f j = b := by
        unfold f
        rw [ite_eq_right hj, ite_eq_right hn]
      rw [hfi, hfj, hb]
      omega
  rcases outside i (by omega) with hei | hei <;> rcases outside j (by omega) with hej | hej
  · simp [f, hei, hej]
  · simp [f, hei, hej, hp.2.1.symm]
  · omega
  · simp [f, hei, hej]

private theorem cuts_iff {V : Type*} (G : SimpleGraph V) :
    (∀ a b c d, Prefix G.Adj a b c d → ∃ S, Cut G.Adj a b c d S) ↔
      ∀ k, 6 ≤ k → ¬ (cycleGraph k).IsIndContained G := by
  constructor
  · intro hc k hk ⟨f⟩
    let v (i : ℕ) (hi : i < k) : V := f ⟨i, hi⟩
    have hv (i j : ℕ) (hi : i < k) (hj : j < k) :
        G.Adj (v i hi) (v j hj) ↔
          i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k) :=
      f.map_adj_iff.trans (cycle_adj_iff (by omega) _ _)
    have hvne (i j : ℕ) (hi : i < k) (hj : j < k) (h : i ≠ j) :
        v i hi ≠ v j hj := fun he => h (congrArg Fin.val (f.injective he))
    have hp : Prefix G.Adj (v 0 (by omega)) (v 1 (by omega)) (v 2 (by omega))
        (v 3 (by omega)) := by
      unfold Prefix
      simp only [hv]
      exact ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial, by omega, by omega, by omega,
        hvne _ _ _ _ (by omega)⟩
    obtain ⟨S, hd, ha, hs⟩ := hc _ _ _ _ hp
    have hallow (i : ℕ) (hi : i < k) (h : 3 ≤ i) :
        Allowed G.Adj (v 0 (by omega)) (v 1 (by omega)) (v 2 (by omega))
          (v 3 (by omega)) (v i hi) := by
      rcases eq_or_lt_of_le h with rfl | h
      · exact Or.inr (Or.inl rfl)
      right
      right
      simp only [hv]
      exact ⟨hvne _ _ _ _ (by omega), hvne _ _ _ _ (by omega), by omega, by omega, by omega⟩
    have hmem (t : ℕ) (ht : t + 3 < k) : v (t + 3) ht ∈ S := by
      induction t with
      | zero => exact hd
      | succ t ih =>
        apply hs _ _ (hallow (t + 3) (by omega) (by omega))
          (hallow _ ht (by omega)) ((hv _ _ _ _).mpr (by omega))
        exact ih (by omega)
    apply ha
    apply hs _ _ (hallow (k - 4 + 3) (by omega) (by omega)) (Or.inl rfl)
      ((hv _ _ _ _).mpr (by omega))
    exact hmem (k - 4) (by omega)
  · intro hc a b c d hp
    let H := closingGraph G a b c d
    have hr : ¬ H.Reachable a d := fun h => by
      obtain ⟨k, hk, hf⟩ := longCycle_of_closingPath G hp h
      exact hc k hk hf
    exact ⟨{v | H.Reachable d v}, Reachable.refl _, fun h => hr h.symm,
      fun _ _ hu hv huv h => h.trans (Adj.reachable (G := H) ⟨hu, hv, huv⟩)⟩

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameCount
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

/-- A bitstring computation bundled with its polynomial-time witness. -/
private structure Program (α : Type) [BitstringEncoding α] where
  run : Bits → α
  poly : IsPolyTime run

private abbrev Word := Program Bits
private abbrev Check := Program Bool

private def input : Word := ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩⟩
private def constant (w : Bits) : Word := ⟨fun _ => w, polyConst w⟩
private def first (p : Word) : Word := ⟨fun s => firstFrame (p.run s), p.poly.comp polyFirstFrame⟩
private def rest (p : Word) : Word := ⟨fun s => afterFrame (p.run s), p.poly.comp polyAfterFrame⟩
private def pack (p q : Word) : Word := ⟨fun s => delimit (p.run s) ++ q.run s,
  polyPack p.poly q.poly⟩
private def test (op : Bool → Bool → Bool) (p q : Check) : Check :=
  ⟨fun s => op (p.run s) (q.run s), combine op p.poly q.poly⟩
private def neg (p : Check) : Check := ⟨fun s => !p.run s, polyNotB p.poly⟩
private def equal (p q : Word) : Check :=
  ⟨fun s => decide (decodeNat (p.run s) = decodeNat (q.run s)), polyNatEq p.poly q.poly⟩
private def less (p q : Word) : Check :=
  ⟨fun s => decide (decodeNat (p.run s) < decodeNat (q.run s)), polyNatLt p.poly q.poly⟩

local infixr:35 " ⋏ " => test Bool.and
local infixr:30 " ⋎ " => test Bool.or

private def every (ctx xs : Word) (body : Check) : Check :=
  ⟨fun s => allF (fun c x => body.run (delimit x ++ c)) (ctx.run s) (xs.run s),
    polyAllF ((polyPack polyAfterFrame polyFirstFrame).comp body.poly) ctx.poly xs.poly⟩

private def someFrame (ctx xs : Word) (body : Check) : Check :=
  ⟨fun s => anyF (fun c x => body.run (delimit x ++ c)) (ctx.run s) (xs.run s),
    polyAnyF ((polyPack polyAfterFrame polyFirstFrame).comp body.poly) ctx.poly xs.poly⟩

private theorem every_spec {α : Type} [BitstringEncoding α] {ctx xs : Word}
    {body : Check} {s : Bits} {vs : List α} {P : α → Prop}
    (hxs : bitDecode (xs.run s) = some vs)
    (hbody : ∀ w v, bitDecode w = some v →
      (body.run (delimit w ++ ctx.run s) = true ↔ P v)) :
    (every ctx xs body).run s = true ↔ ∀ v ∈ vs, P v := by
  classical
  change allF (fun c w => body.run (delimit w ++ c)) (ctx.run s) (xs.run s) = true ↔ _
  rw [allF_decode (Q := fun v => decide (P v)) hxs]
  · simp
  · intro w v hw
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hbody w v hw

private theorem someFrame_spec {α : Type} [BitstringEncoding α] {ctx xs : Word}
    {body : Check} {s : Bits} {vs : List α} {P : α → Prop}
    (hxs : bitDecode (xs.run s) = some vs)
    (hbody : ∀ w v, bitDecode w = some v →
      (body.run (delimit w ++ ctx.run s) = true ↔ P v)) :
    (someFrame ctx xs body).run s = true ↔ ∃ v ∈ vs, P v := by
  classical
  change anyF (fun c w => body.run (delimit w ++ c)) (ctx.run s) (xs.run s) = true ↔ _
  rw [anyF_decode (Q := fun v => decide (P v)) hxs]
  · simp
  · intro w v hw
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hbody w v hw

private def adjacent (es u v : Word) : Check :=
  let a := first (first input)
  let b := rest (first input)
  let x := first (rest input)
  let y := rest (rest input)
  neg (equal u v) ⋏ someFrame (pack u v) es
    ((equal a x ⋏ equal b y) ⋎ (equal a y ⋏ equal b x))

private def Edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)

private theorem adjacent_spec {es u v : Word} {s : Bits} {E : List (ℕ × ℕ)}
    (he : bitDecode (es.run s) = some E) :
    (adjacent es u v).run s = true ↔ Edge E (decodeNat (u.run s)) (decodeNat (v.run s)) := by
  unfold adjacent Edge
  simp only [test, neg, equal, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine and_congr_right fun _ => ?_
  rw [someFrame_spec he (P := fun e => e = (decodeNat (u.run s), decodeNat (v.run s)) ∨
      e = (decodeNat (v.run s), decodeNat (u.run s)))]
  · constructor
    · rintro ⟨e, he, rfl | rfl⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (he | he)
      · exact ⟨_, he, Or.inl rfl⟩
      · exact ⟨_, he, Or.inr rfl⟩
  · intro w e hw
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hw
    change some (decodeNat (firstFrame w)) = some e.1 at h₁
    change some (decodeNat (afterFrame w)) = some e.2 at h₂
    simp [first, rest, input, pack, Option.some.inj h₁, Option.some.inj h₂, Prod.ext_iff]

private theorem edge_fin {i : HamiltonianCycleUndirectedInstance} (u v : Fin i.1) :
    Edge i.2 u.val v.val ↔ (Graph i).Adj u v := by
  simp [Edge, Graph, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]

private def member (x xs : Word) : Check :=
  someFrame x xs (equal (first input) (rest input))

private theorem member_spec {x xs : Word} {s : Bits} {vs : List ℕ}
    (hxs : bitDecode (xs.run s) = some vs) :
    (member x xs).run s = true ↔ decodeNat (x.run s) ∈ vs := by
  unfold member
  rw [someFrame_spec hxs (P := fun v => v = decodeNat (x.run s))]
  · simp
  · intro w v hw
    change some (decodeNat w) = some v at hw
    simp [equal, first, rest, input, Option.some.inj hw]

private def prefixCheck (es a b c d : Word) : Check :=
  adjacent es a b ⋏ adjacent es b c ⋏ adjacent es c d ⋏
    neg (adjacent es a c) ⋏ neg (adjacent es b d) ⋏ neg (adjacent es a d) ⋏ neg (equal a d)

private def allowedCheck (es a b c d v : Word) : Check :=
  equal v a ⋎ equal v d ⋎
    (neg (equal v b) ⋏ neg (equal v c) ⋏ neg (adjacent es b v) ⋏
      neg (adjacent es c v) ⋏ neg (adjacent es a v ⋏ adjacent es d v))

private theorem prefix_spec {es a b c d : Word} {s : Bits} {E : List (ℕ × ℕ)}
    (he : bitDecode (es.run s) = some E) :
    (prefixCheck es a b c d).run s = true ↔
      Prefix (Edge E) (decodeNat (a.run s)) (decodeNat (b.run s))
        (decodeNat (c.run s)) (decodeNat (d.run s)) := by
  simp [prefixCheck, Prefix, test, neg, equal, Bool.eq_false_iff, adjacent_spec he]

private theorem allowed_spec {es a b c d v : Word} {s : Bits} {E : List (ℕ × ℕ)}
    (he : bitDecode (es.run s) = some E) :
    (allowedCheck es a b c d v).run s = true ↔
      Allowed (Edge E) (decodeNat (a.run s)) (decodeNat (b.run s)) (decodeNat (c.run s))
        (decodeNat (d.run s)) (decodeNat (v.run s)) := by
  simp [allowedCheck, Allowed, test, neg, equal, Bool.eq_false_iff, adjacent_spec he]
  tauto

private def skip : ℕ → Word → Word
  | 0, w => w
  | n + 1, w => rest (skip n w)

private def cutCheck (es vertices a b c d S : Word) : Check :=
  let ctx := pack es (pack vertices (pack a (pack b (pack c (pack d S)))))
  let tail₁ := rest input
  let tail₂ := rest tail₁
  let E := first tail₂
  let A := first (rest (rest tail₂))
  let B := first (rest (rest (rest tail₂)))
  let C := first (rest (rest (rest (rest tail₂))))
  let D := first (rest (rest (rest (rest (rest tail₂)))))
  let T := rest (rest (rest (rest (rest (rest tail₂)))))
  let u := first tail₁
  let v := first input
  member d S ⋏ neg (member a S) ⋏
    every ctx vertices (every input (first (rest (rest input)))
      (neg (allowedCheck E A B C D u ⋏ allowedCheck E A B C D v ⋏ adjacent E u v ⋏
        member u T) ⋎ member v T))

private theorem cut_spec {es vertices a b c d S : Word} {s : Bits}
    {E : List (ℕ × ℕ)} {W T : List ℕ}
    (he : bitDecode (es.run s) = some E) (hw : bitDecode (vertices.run s) = some W)
    (ht : bitDecode (S.run s) = some T) :
    (cutCheck es vertices a b c d S).run s = true ↔
      let A := decodeNat (a.run s)
      let B := decodeNat (b.run s)
      let C := decodeNat (c.run s)
      let D := decodeNat (d.run s)
      D ∈ T ∧ A ∉ T ∧ ∀ u ∈ W, ∀ v ∈ W,
        Allowed (Edge E) A B C D u → Allowed (Edge E) A B C D v →
        Edge E u v → u ∈ T → v ∈ T := by
  unfold cutCheck
  simp only [test, neg, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    member_spec ht]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  apply every_spec hw
  intro ub u hu
  change some (decodeNat ub) = some u at hu
  apply every_spec (by simpa [input, first, rest, pack] using hw)
  intro vb v hv
  change some (decodeNat vb) = some v at hv
  let z := delimit vb ++ (delimit ub ++
    (pack es (pack vertices (pack a (pack b (pack c (pack d S)))))).run s)
  have he' : bitDecode ((first (skip 2 input)).run z) = some E := by
    simpa [z, skip, first, rest, input, pack] using he
  have ht' : bitDecode ((skip 8 input).run z) = some T := by
    simpa [z, skip, first, rest, input, pack] using ht
  change (neg (allowedCheck (first (skip 2 input)) (first (skip 4 input))
      (first (skip 5 input)) (first (skip 6 input)) (first (skip 7 input)) (first (rest input)) ⋏
      allowedCheck (first (skip 2 input)) (first (skip 4 input))
        (first (skip 5 input)) (first (skip 6 input)) (first (skip 7 input)) (first input) ⋏
      adjacent (first (skip 2 input)) (first (rest input)) (first input) ⋏
      member (first (rest input)) (skip 8 input)) ⋎ member (first input) (skip 8 input)).run z =
    true ↔ _
  simp only [test, neg, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, allowed_spec he', adjacent_spec he', member_spec ht']
  simp only [z, skip, first, rest, input, pack, id_eq, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj hu, Option.some.inj hv]
  tauto

private def coverBody : Check :=
  let a := first (skip 3 input)
  let b := first (skip 2 input)
  let c := first (rest input)
  let d := first input
  let E := first (skip 4 input)
  let rows := skip 6 input
  neg (prefixCheck E a b c d) ⋎ someFrame input rows
    (cutCheck (first (skip 5 input)) (first (skip 6 input)) (first (skip 4 input))
      (first (skip 3 input)) (first (skip 2 input)) (first (rest input)) (first input))

private def coverCheck (es vertices rows : Word) : Check :=
  every (pack es (pack vertices rows)) vertices
    (every input (first (skip 2 input))
      (every input (first (skip 3 input))
        (every input (first (skip 4 input)) coverBody)))

private theorem cover_spec {es vertices rows : Word} {s : Bits} {E : List (ℕ × ℕ)}
    {W : List ℕ} {R : List (List ℕ)}
    (he : bitDecode (es.run s) = some E) (hw : bitDecode (vertices.run s) = some W)
    (hr : bitDecode (rows.run s) = some R) :
    (coverCheck es vertices rows).run s = true ↔
      ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, Prefix (Edge E) a b c d →
        ∃ T ∈ R, d ∈ T ∧ a ∉ T ∧ ∀ u ∈ W, ∀ v ∈ W,
          Allowed (Edge E) a b c d u → Allowed (Edge E) a b c d v →
          Edge E u v → u ∈ T → v ∈ T := by
  unfold coverCheck
  apply every_spec hw
  intro ab a ha
  apply every_spec (by simpa [skip, first, rest, input, pack, List.append_assoc] using hw)
  intro bb b hb
  apply every_spec (by simpa [skip, first, rest, input, pack, List.append_assoc] using hw)
  intro cb c hc
  apply every_spec (by simpa [skip, first, rest, input, pack, List.append_assoc] using hw)
  intro db d hd
  change some (decodeNat ab) = some a at ha
  change some (decodeNat bb) = some b at hb
  change some (decodeNat cb) = some c at hc
  change some (decodeNat db) = some d at hd
  simp only [input, id_eq] at *
  let z := delimit db ++ (delimit cb ++ (delimit bb ++ (delimit ab ++
    (pack es (pack vertices rows)).run s)))
  change coverBody.run z = true ↔ _
  have he' : bitDecode ((first (skip 4 input)).run z) = some E := by
    simpa [z, skip, first, rest, input, pack] using he
  have hr' : bitDecode ((skip 6 input).run z) = some R := by
    simpa [z, skip, first, rest, input, pack] using hr
  have hPrefix :
      (prefixCheck (first (skip 4 input)) (first (skip 3 input)) (first (skip 2 input))
        (first (rest input)) (first input)).run z = true ↔ Prefix (Edge E) a b c d := by
    rw [prefix_spec he']
    simp only [z, skip, first, rest, input, pack, id_eq, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj ha, Option.some.inj hb, Option.some.inj hc, Option.some.inj hd]
  unfold coverBody
  simp only [test, neg, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  have hh : (someFrame input (skip 6 input)
      (cutCheck (first (skip 5 input)) (first (skip 6 input)) (first (skip 4 input))
        (first (skip 3 input)) (first (skip 2 input)) (first (rest input))
        (first input))).run z = true ↔
      ∃ T ∈ R, d ∈ T ∧ a ∉ T ∧ ∀ u ∈ W, ∀ v ∈ W,
        Allowed (Edge E) a b c d u → Allowed (Edge E) a b c d v →
        Edge E u v → u ∈ T → v ∈ T := by
    apply someFrame_spec hr'
    intro tb T ht
    rw [cut_spec (by simpa [z, skip, first, rest, input, pack, List.append_assoc] using he)
      (by simpa [z, skip, first, rest, input, pack, List.append_assoc] using hw)
      (by simpa [first, input] using ht)]
    simp [z, skip, first, rest, input, pack, Option.some.inj ha,
      Option.some.inj hb, Option.some.inj hc, Option.some.inj hd]
  rw [hh]
  simp only [ne_eq, hPrefix]
  tauto

private def endsWell : Bits → Bits :=
  scan (fun (_ : Bool) b => (b, [])) (fun b => [b]) true

private theorem endsWell_eq (p : Bits) (b : Bool) :
    scan (fun (_ : Bool) c => (c, [])) (fun c => [c]) b p = [p.getLast?.getD b] := by
  induction p generalizing b with
  | nil => rfl
  | cons v p ih =>
    simp only [scan, List.nil_append, ih]
    cases p <;> rfl

private def canonical (p : Word) : Check :=
  ⟨fun s => (endsWell (p.run s)).headD false, p.poly.comp (polyHead (polyScan _ _ _))⟩

private theorem canonical_spec (p : Word) (s : Bits) :
    (canonical p).run s = true ↔ encodeNat (decodeNat (p.run s)) = p.run s := by
  rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  change (endsWell (p.run s)).headD false = true ↔ _
  rw [endsWell, endsWell_eq]
  cases h : (p.run s).getLast? with
  | none => simp [Cslib.Complexity.FramedCNF.normalizeNat, h]
  | some b =>
    cases b <;> simp [Cslib.Complexity.FramedCNF.normalizeNat, h]

private def vertexCheck (n w : Word) : Check :=
  ⟨fun s => frameCountEq (n.run s) (w.run s), polyFrameCountEq n.poly w.poly⟩ ⋏
  ⟨fun s => countCheck false (w.run s) [false, false],
    (polyPair w.poly (polyConst [false, false])).comp (isPolyTime_countCheck false)⟩ ⋏
  every n w (canonical (first input) ⋏ less (first input) (rest input))

private theorem vertex_spec {n w : Word} {s : Bits} {W : List ℕ}
    (hw : bitDecode (w.run s) = some W) :
    (vertexCheck n w).run s = true ↔
      w.run s = bitEncode W ∧ W.Nodup ∧ W.length = decodeNat (n.run s) ∧
        ∀ v ∈ W, v < decodeNat (n.run s) := by
  classical
  obtain ⟨bs, hbs⟩ : ∃ bs, undelimitBlocks (w.run s) = some bs := by
    rw [decode_list_nat] at hw
    cases hb : undelimitBlocks (w.run s) with
    | none => simp [hb] at hw
    | some bs => exact ⟨bs, rfl⟩
  have hc : allF (fun c x =>
      (canonical (first input) ⋏ less (first input) (rest input)).run (delimit x ++ c))
        (n.run s) (w.run s) = true ↔
      ∀ p ∈ bs, encodeNat (decodeNat p) = p ∧ decodeNat p < decodeNat (n.run s) := by
    simp [allF, hbs, test, canonical_spec, less, first, rest, input]
  have hmap : bs.map decodeNat = W := by
    simpa [decode_list_nat, hbs] using hw
  have he : bitEncode W = ((bs.map fun b => encodeNat (decodeNat b)).map delimit).flatten := by
    rw [← hmap, encode_decoded_nat_blocks]
    simp only [List.map_map, Function.comp_def,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have hcanonical : (∀ p ∈ bs, encodeNat (decodeNat p) = p) ↔ w.run s = bitEncode W := by
    constructor
    · intro h
      have hsame : bs.map (fun p => encodeNat (decodeNat p)) = bs.map id :=
        List.map_congr_left h
      rw [List.map_id] at hsame
      rw [blocks_decode_sound hbs, he, hsame]
    · intro h
      have h' : bs = bs.map (fun p => encodeNat (decodeNat p)) := by
        have he' := congrArg undelimitBlocks (h.trans he)
        simpa only [hbs, undelimitBlocks_flatten_delimit, Option.some.injEq] using he'
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hh := congrArg (fun xs : List Bits => xs[i]?) h'
      have hi' : i < (bs.map fun p => encodeNat (decodeNat p)).length := by simpa using hi
      simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        List.getElem_map, Option.some.injEq] using hh.symm
  have hnd : ∀ (h : ∀ p ∈ bs, encodeNat (decodeNat p) = p), bs.Nodup ↔ W.Nodup := by
    intro h
    rw [← hmap]
    exact ⟨fun hn => hn.map_on (fun p hp q hq hEq => by
      rw [← h p hp, ← h q hq, hEq]), List.Nodup.of_map _⟩
  have hb : countCheck false (w.run s) [false, false] = true ↔ bs.Nodup := by
    simp only [countCheck, hbs, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      List.length_cons, List.length_nil, not_le, List.nodup_iff_count_le_one]
    constructor
    · intro h p
      by_cases hp : p ∈ bs
      · have := h p hp
        omega
      · simp [List.count_eq_zero_of_not_mem hp]
    · intro h p _
      have := h p
      omega
  have hv : (∀ p ∈ bs, decodeNat p < decodeNat (n.run s)) ↔
      ∀ v ∈ W, v < decodeNat (n.run s) := by
    rw [← hmap, List.forall_mem_map]
  change (frameCountEq (n.run s) (w.run s) &&
    (countCheck false (w.run s) [false, false] && allF (fun c x =>
      (canonical (first input) ⋏ less (first input) (rest input)).run (delimit x ++ c))
        (n.run s) (w.run s))) = true ↔ _
  simp only [Bool.and_eq_true, frameCountEq_decode hw, decide_eq_true_eq, hb, hc,
    forall_and, ← hv]
  constructor
  · rintro ⟨hlen, hn, hh, hlt⟩
    exact ⟨hcanonical.mp hh, (hnd hh).mp hn, hlen, hlt⟩
  · rintro ⟨hcanon, hn, hlen, hlt⟩
    have hh := hcanonical.mpr hcanon
    exact ⟨hlen, (hnd hh).mpr hn, hh, hlt⟩

private def tourCheck (es w : Word) : Check :=
  let adj := adjacent (first input) (first (rest input)) (skip 2 input)
  ⟨fun s => all2 (fun e u v => adj.run (delimit e ++ (delimit u ++ v))) (es.run s) (w.run s)
        (afterFrame (w.run s) ++ delimit (firstFrame (w.run s))),
    polyAll2 ((polyPack polyFirstFrame
      (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp
        adj.poly) es.poly w.poly
      (polyAppend (w.poly.comp polyAfterFrame) ((w.poly.comp polyFirstFrame).comp polyDelimit))⟩

private theorem tour_spec {es w : Word} {s : Bits} {E : List (ℕ × ℕ)}
    {a : ℕ} {l : List ℕ} (he : bitDecode (es.run s) = some E)
    (hw : w.run s = bitEncode (a :: l)) :
    (tourCheck es w).run s = true ↔ (a :: l ++ [a]).IsChain (Edge E) := by
  classical
  unfold tourCheck
  dsimp only
  have hy : afterFrame (w.run s) ++ delimit (firstFrame (w.run s)) = bitEncode (l ++ [a]) := by
    rw [hw]
    change afterFrame (delimit (bitEncode a) ++ bitEncode l) ++
      delimit (firstFrame (delimit (bitEncode a) ++ bitEncode l)) = _
    simp only [afterFrame_delimit, firstFrame_delimit]
    clear hw
    induction l with
    | nil =>
      change [] ++ delimit (bitEncode a) = delimit (bitEncode a) ++ []
      simp
    | cons v vs ih =>
      change (delimit (bitEncode v) ++ bitEncode vs) ++ delimit (bitEncode a) =
        delimit (bitEncode v) ++ bitEncode (vs ++ [a])
      rw [List.append_assoc, ih]
  rw [all2_decode (Q := fun u v : ℕ => decide (Edge E u v))
    (by rw [hw]; exact bitDecode_bitEncode (a :: l))
    (by rw [hy]; exact bitDecode_bitEncode (l ++ [a]))]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]
    rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  · intro ub vb u v hu hv
    change some (decodeNat ub) = some u at hu
    change some (decodeNat vb) = some v at hv
    have he' : bitDecode ((first input).run (delimit (es.run s) ++ delimit ub ++ vb)) =
        some E := by simpa [first, input, List.append_assoc] using he
    apply Bool.eq_iff_iff.mpr
    simpa [skip, first, rest, input, List.append_assoc, Option.some.inj hu, Option.some.inj hv]
      using (adjacent_spec (u := first (rest input)) (v := skip 2 input) he')

private abbrev Certificate := List (ℕ × ℕ) × List ℕ × List (List ℕ)

private def decodes (α : Type) [BitstringEncoding α] (h : PolyDecodable α) (w : Word) : Check :=
  ⟨fun s => (bitDecode (α := α) (w.run s)).isSome, h _ w.poly⟩

private theorem polyInstance : PolyDecodable HamiltonianCycleUndirectedInstance :=
  polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))

private theorem polyCertificate : PolyDecodable Certificate :=
  polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))

private def graphCheck (g colors : Word) : Check :=
  ⟨fun s => GraphColoring.Verification.gcCheck (g.run s) (colors.run s),
    (polyPair g.poly colors.poly).comp GraphColoring.Verification.isPolyTime_gcCheck⟩

private def check (x y : Word) : Check :=
  let n := first x
  let es := rest x
  let colors := first y
  let tour := first (rest y)
  let rows := rest (rest y)
  decodes _ polyInstance x ⋏ decodes _ polyCertificate y ⋏
    graphCheck (pack n (pack es (constant (bitEncode (2 : ℕ))))) colors ⋏
    less (constant (bitEncode (2 : ℕ))) n ⋏
    vertexCheck n tour ⋏ tourCheck es tour ⋏ coverCheck es tour rows

private def verify (q : Bits × Bits) : Bool :=
  (check (first input) (rest input)).run (delimit q.1 ++ q.2)

private theorem verify_poly : IsPolyTime verify := by
  let p := check (first input) (rest input)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h := (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp p.poly
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  change p.run (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private def Valid (i : HamiltonianCycleUndirectedInstance) (colors : List (ℕ × ℕ))
    (W : List ℕ) (R : List (List ℕ)) : Prop :=
  GraphColoring.Verification.ok i.1 2 i.2 colors = true ∧
    3 ≤ i.1 ∧ W.Nodup ∧ W.length = i.1 ∧ (∀ v ∈ W, v < i.1) ∧
    (∀ a l, W = a :: l → (a :: l ++ [a]).IsChain (Edge i.2)) ∧
    (∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, Prefix (Edge i.2) a b c d →
      ∃ T ∈ R, d ∈ T ∧ a ∉ T ∧ ∀ u ∈ W, ∀ v ∈ W,
        Allowed (Edge i.2) a b c d u → Allowed (Edge i.2) a b c d v →
        Edge i.2 u v → u ∈ T → v ∈ T)

private theorem verify_decodes {x y : Bits} (h : verify (x, y) = true) :
    (bitDecode (α := HamiltonianCycleUndirectedInstance) x).isSome = true ∧
      (bitDecode (α := Certificate) y).isSome = true := by
  simp only [verify, check, test, decodes, first, rest, input, id_eq,
    firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true] at h
  exact ⟨h.1, h.2.1⟩

private theorem valid_iff {x y : Bits} {i : HamiltonianCycleUndirectedInstance}
    {colors : List (ℕ × ℕ)} {W : List ℕ} {R : List (List ℕ)}
    (hx : bitDecode x = some i) (hy : bitDecode y = some ((colors, W, R) : Certificate)) :
    verify (x, y) = true ↔ Valid i colors W R ∧ firstFrame (afterFrame y) = bitEncode W := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  change some (decodeNat (firstFrame x)) = some n at hn
  obtain ⟨hc, ht⟩ := decode_pair_fields hy
  obtain ⟨hw, hr⟩ := decode_pair_fields ht
  let s := delimit x ++ y
  let X := first input
  let Y := rest input
  have hn' : decodeNat ((first X).run s) = n := by
    simpa [s, X, first, input] using Option.some.inj hn
  have he' : bitDecode ((rest X).run s) = some es := by
    simpa [s, X, rest, first, input] using he
  have hw' : bitDecode ((first (rest Y)).run s) = some W := by
    simpa [s, Y, first, rest, input] using hw
  have hr' : bitDecode ((rest (rest Y)).run s) = some R := by
    simpa [s, Y, rest, input] using hr
  have hgc : (graphCheck (pack (first X)
      (pack (rest X) (constant (bitEncode (2 : ℕ))))) (first Y)).run s =
      GraphColoring.Verification.ok n 2 es colors := by
    obtain ⟨p, r, h, hp, hrr⟩ := decoded_pair_parts hx
    rw [h] at hn he
    rw [firstFrame_delimit] at hn
    rw [afterFrame_delimit] at he
    have hgraph : bitDecode (α := GraphColoring.GraphColoringInstance)
        (delimit p ++ (delimit r ++ encodeNat 2)) = some (n, es, 2) := by
      simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
        undelimit_delimit, hp, hrr, Option.bind_some]
      rfl
    simp [graphCheck, pack, constant, X, Y, s, first, rest, input, h,
      GraphColoring.Verification.gcCheck, hgraph, hc]
  change (check X Y).run s = true ↔ _
  simp only [check, test, Bool.and_eq_true, vertex_spec hw', cover_spec he' hw' hr', hgc, hn']
  have hthree : (less (constant (bitEncode (2 : ℕ))) (first X)).run s = true ↔ 3 ≤ n := by
    simp only [less, constant, BinaryNatEncoding.bitEncode_nat, decode_encodeNat, hn',
      decide_eq_true_eq]
    omega
  rw [hthree]
  have hpre : (decodes _ polyInstance X).run s = true ∧
      (decodes _ polyCertificate Y).run s = true := by
    simp [decodes, s, X, Y, first, rest, input, hx, hy]
  rw [hpre.1, hpre.2]
  simp only [true_and]
  constructor
  · rintro ⟨hcol, h3, ⟨henc, hnd, hlen, hlt⟩, htour, hcuts⟩
    refine ⟨⟨hcol, h3, hnd, hlen, hlt, ?_, hcuts⟩, ?_⟩
    · rintro a l rfl
      exact (tour_spec he' henc).mp htour
    · simpa [s, Y, first, rest, input] using henc
  · rintro ⟨⟨hcol, h3, hnd, hlen, hlt, htour, hcuts⟩, henc⟩
    have henc' : (first (rest Y)).run s = bitEncode W := by
      simpa [s, Y, first, rest, input] using henc
    refine ⟨hcol, h3, ⟨henc', hnd, hlen, hlt⟩, ?_, hcuts⟩
    cases W with
    | nil => simp at hlen; omega
    | cons a l => exact (tour_spec he' henc').mpr (htour _ _ rfl)

private theorem valid_sound {i : HamiltonianCycleUndirectedInstance}
    {colors : List (ℕ × ℕ)} {W : List ℕ} {R : List (List ℕ)}
    (h : Valid i colors W R) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨hc, h3, hnd, hlen, hlt, htour, hcuts⟩ := h
  obtain ⟨hgraph, hcolor⟩ := GraphColoring.Verification.sound hc
  let lift (v : ℕ) : Fin i.1 := ⟨v % i.1, Nat.mod_lt _ (by omega)⟩
  have hlift (v : ℕ) (hv : v ∈ W) : (lift v).val = v := Nat.mod_eq_of_lt (hlt v hv)
  have hnd' : (W.map lift).Nodup := hnd.map_on fun v hv u hu heq => by
    simpa only [hlift v hv, hlift u hu] using congrArg Fin.val heq
  have hall (v : Fin i.1) : v.val ∈ W := by
    have hcard : (W.map lift).toFinset.card = i.1 := by
      rw [List.toFinset_card_of_nodup hnd', List.length_map, hlen]
    have huniv : (W.map lift).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using hcard
    have hv : v ∈ W.map lift := List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hv
    rwa [← heq, hlift u hu]
  refine ⟨⟨⟨by omega, hgraph.1, hgraph.2⟩, hcolor, (cuts_iff (Graph i)).mp ?_⟩, h3, ?_⟩
  · intro a b c d hp
    have hp' : Prefix (Edge i.2) a.val b.val c.val d.val := by
      simpa only [Prefix, edge_fin, ne_eq, Fin.val_inj] using hp
    obtain ⟨T, -, hd, ha, hh⟩ := hcuts _ (hall a) _ (hall b) _ (hall c) _ (hall d) hp'
    refine ⟨{v | v.val ∈ T}, hd, ha, ?_⟩
    intro u v hu hv huv hmem
    exact hh _ (hall u) _ (hall v)
      (by simpa only [Allowed, edge_fin, ne_eq, Fin.val_inj] using hu)
      (by simpa only [Allowed, edge_fin, ne_eq, Fin.val_inj] using hv)
      ((edge_fin u v).mpr huv) hmem
  cases hW : W with
  | nil => simp [hW] at hlen; omega
  | cons a l =>
    have ha : a ∈ W := by simp [hW]
    have hl (v : ℕ) (hv : v ∈ l) : v ∈ W := by simp [hW, hv]
    have hchain : ((a :: l ++ [a]).map lift).IsChain (Graph i).Adj := by
      rw [List.isChain_map]
      refine (htour a l hW).imp_of_mem_imp ?_
      intro v u hv hu hadj
      have hmem (t : ℕ) (ht : t ∈ (a :: l) ++ [a]) : t ∈ W := by
        rcases List.mem_append.mp ht with ht | ht
        · rwa [hW]
        · rw [List.mem_singleton] at ht
          rwa [ht]
      apply (edge_fin (lift v) (lift u)).mp
      simpa only [hlift v (hmem v hv), hlift u (hmem u hu)] using hadj
    let L := lift a :: l.map lift ++ [lift a]
    have hL : L ≠ [] := by simp [L]
    have htail : L.tail.Nodup := by
      have hn : (lift a :: l.map lift).Nodup := by simpa [hW] using hnd'
      rw [List.nodup_cons] at hn
      change (l.map lift ++ [lift a]).Nodup
      rw [List.nodup_append]
      exact ⟨hn.2, List.nodup_singleton _, fun v hv u hu he => by
        rw [List.mem_singleton] at hu
        subst u
        exact hn.1 (he ▸ hv)⟩
    have hmem (v : Fin i.1) : v ∈ L.tail := by
      have hv := hall v
      rw [hW, List.mem_cons] at hv
      rcases hv with h | h
      · have heq : lift a = v := Fin.ext ((hlift a ha).trans h.symm)
        simp [L, heq]
      · have heq : lift v.val = v := Fin.ext (hlift _ (hl _ h))
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, heq⟩)
    apply IsHamiltonian.of_cyclic_list _ L hL (by simp [L])
    · simpa [L] using hchain
    · exact htail
    · exact hmem
    · have hlen' : l.length + 1 = i.1 := by
        simpa only [hW, List.length_cons] using hlen
      simp only [L, List.length_append, List.length_cons, List.length_map]
      omega

private theorem hamiltonian_order {i : HamiltonianCycleUndirectedInstance}
    (h : HamiltonianCycleUndirectedFeasible i) :
    ∃ W : List ℕ, W.Nodup ∧ W.length = i.1 ∧ (∀ v ∈ W, v < i.1) ∧
      (∀ v : Fin i.1, v.val ∈ W) ∧
      (∀ a l, W = a :: l → (a :: l ++ [a]).IsChain (Edge i.2)) := by
  classical
  have h3 := h.1
  obtain ⟨a, p, hp⟩ := h.2 (by simpa using (by omega : i.1 ≠ 1))
  let q := p.dropLast
  let W := q.support.map Fin.val
  have hq := hp.isHamiltonian_dropLast
  have hlen : W.length = i.1 := by
    simp only [W, q, List.length_map, Walk.length_support, Walk.length_dropLast, hp.length_eq,
      Fintype.card_fin]
    omega
  have ha : q.support.head (Walk.support_ne_nil q) = a := by simp
  refine ⟨W, hq.isPath.support_nodup.map Fin.val_injective, hlen, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact u.isLt
  · intro v
    exact List.mem_map.mpr ⟨v, hq.mem_support v, rfl⟩
  · intro b l hW
    have hb : b = a.val := by
      have hh := congrArg (fun xs : List ℕ => xs.head?) hW
      simpa [W, List.head?_eq_some_head (Walk.support_ne_nil q), ha] using hh.symm
    have hc : p.support.map Fin.val = W ++ [a.val] := by
      rw [← Walk.support_dropLast_concat hp.not_nil]
      simp [W, q]
    rw [← hW, hb, ← hc, List.isChain_map]
    exact p.isChain_adj_support.imp fun _ _ he => (edge_fin _ _).mpr he

private theorem vertices_bound {i : HamiltonianCycleUndirectedInstance}
    (h : HamiltonianCycleUndirectedFeasible i) : i.1 ≤ 2 * i.2.length := by
  classical
  have h3 := h.1
  obtain ⟨a, p, hp⟩ := h.2 (by simpa using (by omega : i.1 ≠ 1))
  let ends := i.2.flatMap fun e => [e.1, e.2]
  have hv (v : Fin i.1) : v.val ∈ ends := by
    have hmem := hp.isHamiltonian_dropLast.mem_support v
    rw [Walk.support_dropLast hp.not_nil] at hmem
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hmem
    have hj' : j < p.length := by simpa using hj
    have hEq : p.getVert j = v := by
      simpa [Walk.support_getElem_eq_getVert] using he
    have hadj := (edge_fin _ _).mpr (p.adj_getVert_succ hj')
    rw [hEq] at hadj
    rcases hadj.2 with he' | he'
    · exact List.mem_flatMap.mpr ⟨_, he', by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, he', by simp⟩
  let f : Fin i.1 → ends.toFinset := fun v => ⟨v.val, List.mem_toFinset.mpr (hv v)⟩
  calc
    i.1 ≤ ends.toFinset.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using
        Fintype.card_le_of_injective f (fun _ _ he => Fin.ext (congrArg Subtype.val he))
    _ ≤ ends.length := List.toFinset_card_le _
    _ = 2 * i.2.length := by simp [ends, List.length_flatMap, Nat.mul_comm]

private theorem list_encoding_bound {α : Type} [BitstringEncoding α] (l : List α) (b : ℕ)
    (hb : ∀ a ∈ l, (bitEncode a).length ≤ b) :
    (bitEncode l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ (l.length + 1) * (2 * b + 1)
    have ha := hb a (List.mem_cons_self ..)
    have hl := ih (fun v hv => hb v (List.mem_cons_of_mem _ hv))
    simp only [List.length_append, length_delimit, Nat.add_mul, Nat.one_mul]
    omega

private noncomputable def certificateBound : Polynomial ℕ :=
  Polynomial.C 37 * (Polynomial.C 2 * Polynomial.X + 1) ^ 6

private theorem valid_complete {i : HamiltonianCycleUndirectedInstance} {x : Bits}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hh : HamiltonianCycleUndirectedFeasible i) :
    ∃ w, w.length ≤ certificateBound.eval x.length ∧ verify (x, w) = true := by
  classical
  obtain ⟨col, hcol, hcolLen, hcolLt⟩ := GraphColoring.Verification.complete
    (n := i.1) (K := 2) (es := i.2) ⟨hw.1.2.1, hw.1.2.2⟩ hw.2.1
  obtain ⟨W, hnd, hlen, hlt, hall, htour⟩ := hamiltonian_order hh
  let Quad := Fin i.1 × Fin i.1 × Fin i.1 × Fin i.1
  let selects (q : Quad) (v : Fin i.1) : Prop :=
    (closingGraph (Graph i) q.1 q.2.1 q.2.2.1 q.2.2.2).Reachable q.2.2.2 v
  let row (q : Quad) : List ℕ :=
    ((List.finRange i.1).filter fun v => decide (selects q v)).map Fin.val
  let rows : List (List ℕ) := (Finset.univ.toList : List Quad).map row
  have row_mem (q : Quad) (v : Fin i.1) : v.val ∈ row q ↔ selects q v := by
    simp [row, Fin.val_inj]
  have hcuts : Valid i col W rows := by
    refine ⟨hcol, hh.1, hnd, hlen, hlt, htour, ?_⟩
    intro a ha b hb c hc d hd hp
    let A : Fin i.1 := ⟨a, hlt _ ha⟩
    let B : Fin i.1 := ⟨b, hlt _ hb⟩
    let C : Fin i.1 := ⟨c, hlt _ hc⟩
    let D : Fin i.1 := ⟨d, hlt _ hd⟩
    let q : Quad := (A, B, C, D)
    have hp' : Prefix (Graph i).Adj A B C D := by
      change Prefix (Edge i.2) A.val B.val C.val D.val at hp
      simpa only [Prefix, edge_fin, ne_eq, Fin.val_inj] using hp
    refine ⟨row q, List.mem_map.mpr ⟨q, by simp, rfl⟩,
      (row_mem q D).mpr (Reachable.refl D), ?_, ?_⟩
    · intro ha'
      have hr := ((row_mem q A).mp ha').symm
      obtain ⟨k, hk, he⟩ := longCycle_of_closingPath (Graph i) hp' hr
      exact hw.2.2 k hk he
    · intro u hu v hv hu' hv' huv hs
      let U : Fin i.1 := ⟨u, hlt _ hu⟩
      let V : Fin i.1 := ⟨v, hlt _ hv⟩
      apply (row_mem q V).mpr
      apply ((row_mem q U).mp hs).trans
      apply Adj.reachable
      exact ⟨by
        change Allowed (Edge i.2) A.val B.val C.val D.val U.val at hu'
        simpa only [Allowed, edge_fin, ne_eq, Fin.val_inj] using hu', by
        change Allowed (Edge i.2) A.val B.val C.val D.val V.val at hv'
        simpa only [Allowed, edge_fin, ne_eq, Fin.val_inj] using hv',
        (edge_fin U V).mp huv⟩
  let w := bitEncode ((col, W, rows) : Certificate)
  have haccept : verify (x, w) = true := by
    apply (valid_iff hx (bitDecode_bitEncode _)).mpr
    refine ⟨hcuts, ?_⟩
    change firstFrame (afterFrame
      (delimit (bitEncode col) ++ (delimit (bitEncode W) ++ bitEncode rows))) = _
    simp
  refine ⟨w, ?_, haccept⟩
  let t := 2 * x.length + 1
  have ht : 1 ≤ t := by omega
  have he : i.2.length ≤ x.length := decoded_snd_list_length_le hx
  have hn : i.1 ≤ t := by have := vertices_bound hh; omega
  have hcb : (bitEncode col).length ≤ 11 * t ^ 2 := by
    have h := list_encoding_bound col (4 * t + 1) fun e he' => by
      obtain ⟨h₁, h₂⟩ := hcolLt e he'
      have ht' : t.size ≤ t := Nat.size_le.mpr Nat.lt_two_pow_self
      have h₁' : e.1.size ≤ t := (Nat.size_le_size (by omega : e.1 ≤ t)).trans ht'
      have h₂' : e.2.size ≤ t := (Nat.size_le_size (by omega : e.2 ≤ t)).trans ht'
      have := BinaryNatEncoding.bitEncode_pair_nat_length_le e
      omega
    calc
      _ ≤ col.length * (2 * (4 * t + 1) + 1) := h
      _ ≤ t * (11 * t) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have vertexBound (L : List ℕ) (hl : L.length ≤ t) (hv : ∀ v ∈ L, v < t) :
      (bitEncode L).length ≤ 3 * t ^ 2 := calc
    _ ≤ t * (2 * t + 1) := bounded_nat_list_encode_length_le L t hl hv
    _ ≤ t * (3 * t) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hwb := vertexBound W (by omega) fun v hv => (hlt _ hv).trans_le hn
  have hrLen : rows.length ≤ t ^ 4 := by
    have h : rows.length = i.1 ^ 4 := by
      simp [rows, Quad, pow_succ, Nat.mul_comm]
    rw [h]
    exact Nat.pow_le_pow_left hn _
  have hrCode : (bitEncode rows).length ≤ 7 * t ^ 6 := by
    have h := list_encoding_bound rows (3 * t ^ 2) fun R hR => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hR
      apply vertexBound
      · simp only [row, List.length_map]
        exact (List.length_filter_le _ _).trans (by simpa using hn)
      · intro v hv
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
        exact u.isLt.trans_le hn
    calc
      _ ≤ rows.length * (2 * (3 * t ^ 2) + 1) := h
      _ ≤ t ^ 4 * (7 * t ^ 2) :=
        Nat.mul_le_mul hrLen (by have := Nat.one_le_pow 2 t ht; omega)
      _ = _ := by ring
  have hpow : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right ht (by decide)
  have hpos : 1 ≤ t ^ 6 := Nat.one_le_pow 6 t ht
  change (delimit (bitEncode col) ++ (delimit (bitEncode W) ++ bitEncode rows)).length ≤ _
  simp only [List.length_append, length_delimit, certificateBound, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  change _ ≤ 37 * t ^ 6
  omega

/-- **HAMILTONIAN CIRCUIT on chordal bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chordalBipartiteHamiltonianCircuit_mem_NP :
    chordalBipartiteHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  refine ⟨certificateBound, verify, verify_poly, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none =>
    simp only [chordalBipartiteHamiltonianCircuitDec, hx, Bool.false_eq_true, false_iff]
    rintro ⟨w, -, h⟩
    simpa [hx] using (verify_decodes h).1
  | some i =>
    simp only [chordalBipartiteHamiltonianCircuitDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      exact valid_complete hx hw hf
    · rintro ⟨w, -, h⟩
      cases hy : bitDecode (α := Certificate) w with
      | none => simpa [hy] using (verify_decodes h).2
      | some c =>
        obtain ⟨col, W, R⟩ := c
        exact valid_sound ((valid_iff hx hy).mp h).1

end MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit
