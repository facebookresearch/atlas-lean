/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoP3sDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Multiset.Range

/-!
# SAT reduces to PARTITION INTO PATHS OF LENGTH 2

Reduce from EXACT COVER BY 3-SETS. Each candidate gets a path of three centers and three
ports. Each port has a private leaf, one center, and one element as neighbors. The leaf forces
the port to pair it with either the center or the element. The remaining centers can only be
covered together, so the three choices agree. Only the list of candidates is enumerated, not
the universe whose cardinality is given in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s

open Multiset BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)

private abbrev Edges := List (ℕ × ℕ)

-- Keep each edge in increasing order so that the reverse is automatically absent.
private def Good (n : ℕ) (es : Edges) :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private abbrev PathTriple := ℕ × ℕ × ℕ

private def pathVertices (t : PathTriple) := [t.1, t.2.1, t.2.2]

private def edgeIn (es : Edges) (x y : ℕ) := (x, y) ∈ es ∨ (y, x) ∈ es

private def pathIn (es : Edges) (t : PathTriple) :=
  t.1 ≠ t.2.2 ∧ edgeIn es t.1 t.2.1 ∧ edgeIn es t.2.1 t.2.2

variable {n : ℕ} {es fs : Edges} {d : Multiset ℕ} {ts : List PathTriple}

private theorem Good.wf (h : Good n es) : WellFormed (n, es) := by
  refine ⟨h.1, fun e he => ?_⟩
  obtain ⟨hlt, hb⟩ := h.2 e he
  exact ⟨hlt.trans hb, hb, hlt.ne, fun hr => hlt.asymm (h.2 _ hr).1⟩

private theorem Good.extend {m : ℕ} (h : Good n es) (hne : n ≤ m) (hd : fs.Nodup)
    (hb : ∀ e ∈ fs, e.1 < e.2 ∧ n ≤ e.2 ∧ e.2 < m) : Good m (es ++ fs) := by
  refine ⟨List.nodup_append.mpr ⟨h.1, hd, ?_⟩, ?_⟩
  · rintro e he _ hf rfl
    exact (h.2 e he).2.not_ge (hb e hf).2.1
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨(h.2 _ he).1, (h.2 _ he).2.trans_le hne⟩
    · exact ⟨(hb _ he).1, (hb _ he).2.2⟩

-- `d` records the vertices already used by paths removed from the graph.
private def Tiling (n : ℕ) (es : Edges) (d : Multiset ℕ) :=
  ∃ ts : List PathTriple, ↑(ts.flatMap pathVertices) + d = range n ∧ ∀ t ∈ ts, pathIn es t

private theorem tiling_iff (h : Good n es) :
    Tiling n es 0 ↔ PartitionIntoP3sFeasible (n, es) := by
  have hr : ↑((List.finRange n).map Fin.val) = range n := by simp [coe_range]
  constructor
  · rintro ⟨ts, ht, hp⟩
    rw [add_zero, ← hr, coe_eq_coe] at ht
    have bounded (i : ℕ) (hi : i ∈ ts.flatMap pathVertices) : i < n := by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp (ht.subset hi)
      exact v.isLt
    let lift (p : {t // t ∈ ts}) (i : ℕ) (h : i ∈ pathVertices p.val) : Fin n :=
      ⟨i, bounded i (List.mem_flatMap.mpr ⟨_, p.property, h⟩)⟩
    let row (p : {t // t ∈ ts}) := [lift p p.val.1 (by simp [pathVertices]),
      lift p p.val.2.1 (by simp [pathVertices]), lift p p.val.2.2 (by simp [pathVertices])]
    have ne {a b : ℕ} (e : edgeIn es a b) : a ≠ b :=
      e.elim (fun he => (h.2 _ he).1.ne) (fun he => (h.2 _ he).1.ne')
    have adj (p : {t // t ∈ ts}) : ∃ x y z : Fin n, row p = [x, y, z] ∧
        x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ (Graph (n, es)).Adj x y ∧ (Graph (n, es)).Adj y z := by
      obtain ⟨hne, hxy, hyz⟩ := hp p.val p.property
      refine ⟨_, _, _, rfl, ?_⟩
      have h₁ := ne hxy
      have h₂ := ne hyz
      exact ⟨fun e => h₁ (congrArg Fin.val e), fun e => h₂ (congrArg Fin.val e),
        fun e => hne (congrArg Fin.val e), ⟨fun e => h₁ (congrArg Fin.val e), hxy⟩,
        ⟨fun e => h₂ (congrArg Fin.val e), hyz⟩⟩
    refine ⟨ts.attach.map row, (List.map_perm_map_iff Fin.val_injective).mp ?_, ?_, ?_⟩
    · rw [List.map_flatten, List.map_map]
      have hv : List.map Fin.val ∘ row = fun t => pathVertices t.val := rfl
      rw [hv, List.attach_map_val]
      exact ht
    · intro t hm
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hm
      obtain ⟨x, y, z, hr, hxy, hyz, hxz, -⟩ := adj p
      simp [hr, hxy, hyz, hxz]
    · intro t hm
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hm
      obtain ⟨x, y, z, hr, ha⟩ := adj p
      exact ⟨x, by simp [hr], y, by simp [hr], z, by simp [hr], ha⟩
  · rintro ⟨us, hu, hd, ha⟩
    suffices ∃ ts : List PathTriple, (ts.flatMap pathVertices).Perm (us.flatten.map Fin.val) ∧
        ∀ t ∈ ts, pathIn es t by
      obtain ⟨ts, he, hp⟩ := this
      exact ⟨ts, by rw [add_zero, ← hr]; exact coe_eq_coe.mpr (he.trans (hu.map Fin.val)), hp⟩
    clear hu
    induction us with
    | nil => exact ⟨[], .refl _, by simp⟩
    | cons u us ih =>
      obtain ⟨ts, he, hp⟩ := ih (List.forall_mem_cons.mp hd).2 (List.forall_mem_cons.mp ha).2
      obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, ex, ey⟩ := (List.forall_mem_cons.mp ha).1
      have perm : [x, y, z].Perm u := by
        refine (List.subperm_of_subset (by simp [hxy, hxz, hyz]) ?_).perm_of_length_le ?_
        · simp [List.cons_subset, hx, hy, hz]
        · simp [(List.forall_mem_cons.mp hd).1.1]
      refine ⟨(x.val, y.val, z.val) :: ts, ?_, List.forall_mem_cons.mpr
        ⟨⟨fun e => hxz (Fin.ext e), ex.2, ey.2⟩, hp⟩⟩
      rw [List.flatten_cons, List.map_append]
      exact (perm.map Fin.val).append he

private theorem trace_extend {t : PathTriple} (ht : pathIn es t) : pathIn (es ++ fs) t := by
  have lift {a b} (h : edgeIn es a b) : edgeIn (es ++ fs) a b :=
    h.imp (List.mem_append_left _) (List.mem_append_left _)
  exact ⟨ht.1, lift ht.2.1, lift ht.2.2⟩

private theorem trim (hb : ∀ e ∈ fs, n ≤ e.2)
    (he : ↑(ts.flatMap pathVertices) + d = range n) (ht : ∀ t ∈ ts, pathIn (es ++ fs) t) :
    Tiling n es d := by
  refine ⟨ts, he, ?_⟩
  rintro ⟨x, y, z⟩ hm
  have lt (u : ℕ) (hu : u ∈ pathVertices (x, y, z)) : u < n := by
    rw [← mem_range, ← he]
    exact mem_add.mpr (.inl (mem_coe.mpr (List.mem_flatMap.mpr ⟨_, hm, hu⟩)))
  have old {a b} (ha : a < n) (hb' : b < n) (h : edgeIn (es ++ fs) a b) : edgeIn es a b := by
    simp only [edgeIn, List.mem_append] at h ⊢
    exact h.imp (fun h => h.resolve_right fun hf => hb'.not_ge (hb _ hf))
      (fun h => h.resolve_right fun hf => ha.not_ge (hb _ hf))
  obtain ⟨hne, hxy, hyz⟩ := ht _ hm
  have hx := lt x (by simp [pathVertices])
  have hy := lt y (by simp [pathVertices])
  have hz := lt z (by simp [pathVertices])
  exact ⟨hne, old hx hy hxy, old hy hz hyz⟩

private theorem remove_path {t : PathTriple} {x y z : ℕ} (hm : t ∈ ts)
    (hv : (pathVertices t).Perm [x, y, z]) (he : ↑(ts.flatMap pathVertices) + d = range n) :
    x ::ₘ y ::ₘ z ::ₘ (↑((ts.erase t).flatMap pathVertices) + d) = range n := by
  rw [coe_eq_coe.mpr ((List.perm_cons_erase hm).flatMap_right pathVertices), List.flatMap_cons,
    ← coe_add, coe_eq_coe.mpr hv] at he
  simp only [← cons_coe, coe_nil, cons_add, zero_add] at he
  exact he

private def arm (k a c : ℕ) : Edges := [(a, k), (c, k), (k, k + 1)]

private theorem Good.addArm {a c : ℕ} (h : Good n es) (ha : a < n) (hc : c < n) (hne : a ≠ c) :
    Good (n + 2) (es ++ arm n a c) := by
  apply h.extend (by omega)
  · simp [arm, hne, ha.ne, hc.ne]
  · simp [arm, ha, hc]

private theorem Good.edge {i j : ℕ} (h : Good n es) (hij : edgeIn (es ++ fs) i j) :
    i < n ∧ j < n ∨ (i, j) ∈ fs ∨ (j, i) ∈ fs := by
  rw [edgeIn, List.mem_append, List.mem_append, or_or_or_comm] at hij
  refine hij.imp_left ?_
  rintro (he | he) <;> have := h.2 _ he <;> dsimp only at this <;> omega

private theorem arm_iff {a c : ℕ} (h : Good n es) (ha : a < n) (hc : c < n)
    (hd : ∀ i ∈ d, i < n) :
    Tiling (n + 2) (es ++ arm n a c) d ↔
      ∃ v, (v = a ∨ v = c) ∧ Tiling n es (v ::ₘ d) := by
  constructor
  · rintro ⟨ts, he, ht⟩
    have hm : n + 1 ∈ (ts.flatMap pathVertices : List ℕ) := by
      have hl : n + 1 ∈ range (n + 2) := by simp
      rw [← he, mem_add, mem_coe] at hl
      exact hl.resolve_right fun hn => (by have := hd _ hn; omega)
    obtain ⟨⟨x, y, z⟩, hm, hl⟩ := List.mem_flatMap.mp hm
    obtain ⟨hne, hxy, hyz⟩ := ht _ hm
    change x ≠ z at hne
    have e₁ := h.edge hxy
    have e₂ := h.edge hyz
    simp only [arm, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e₁ e₂
    simp only [pathVertices, List.mem_cons, List.not_mem_nil, or_false] at hl
    obtain ⟨v, hv, hp⟩ : ∃ v, (v = a ∨ v = c) ∧
        (pathVertices (x, y, z)).Perm [n + 1, n, v] := by
      rcases show x = n + 1 ∧ y = n ∨ z = n + 1 ∧ y = n by omega with ⟨hx, hy⟩ | ⟨hz, hy⟩
      · exact ⟨z, by omega, by simp [pathVertices, hx, hy]⟩
      · exact ⟨x, by omega, by simpa [pathVertices, hz, hy] using (List.reverse_perm [n + 1, n, x])⟩
    have hr := remove_path hm hp he
    rw [range_succ, range_succ n, cons_inj_right, cons_inj_right, ← add_cons] at hr
    exact ⟨v, hv, trim (fs := arm n a c) (by simp [arm]) hr
      (fun t hmem => ht t (List.mem_of_mem_erase hmem))⟩
  · rintro ⟨v, hv, ts, he, ht⟩
    refine ⟨(n + 1, n, v) :: ts, ?_, List.forall_mem_cons.mpr ⟨?_, fun t hm =>
      trace_extend (ht t hm)⟩⟩
    · rw [add_cons] at he
      change (n + 1) ::ₘ n ::ₘ v ::ₘ (↑(ts.flatMap pathVertices) : Multiset ℕ) + d = _
      rw [cons_add, cons_add, cons_add, he, range_succ, range_succ n]
    · exact ⟨by dsimp; omega, .inr (by simp [arm]),
        .inr (by rcases hv with rfl | rfl <;> simp [arm])⟩

private def centers (k : ℕ) : Edges := [(k, k + 1), (k + 1, k + 2)]

private theorem Good.addCenters (h : Good n es) : Good (n + 3) (es ++ centers n) := by
  apply h.extend (by omega)
  · simp [centers]
  · simp [centers]

-- The centers form a separate component after all three ports have been removed.
private theorem center_path (h : Good n es) {t : PathTriple} (ht : pathIn (es ++ centers n) t)
    {i : ℕ} (hi : i ∈ pathVertices t) (hle : n ≤ i) :
    (pathVertices t).Perm [n + 2, n + 1, n] := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hne, hxy, hyz⟩ := ht
  change x ≠ z at hne
  have e₁ := h.edge hxy
  have e₂ := h.edge hyz
  simp only [centers, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e₁ e₂
  simp only [pathVertices, List.mem_cons, List.not_mem_nil, or_false] at hi
  have hy : y = n + 1 := by omega
  rcases show x = n + 2 ∧ z = n ∨ x = n ∧ z = n + 2 by omega with ⟨hx, hz⟩ | ⟨hx, hz⟩
  · simp [pathVertices, hx, hy, hz]
  · simpa [pathVertices, hx, hy, hz] using List.reverse_perm [n + 2, n + 1, n]

private theorem center_choice {x y z a b c : ℕ} (h : Good n es) (hd : ∀ i ∈ d, i < n)
    (hb : b < n) (hc : c < n)
    (hx : x = a ∨ x = n + 2) (hy : y = b ∨ y = n + 1) (hz : z = c ∨ z = n)
    (hp : Tiling (n + 3) (es ++ centers n) (x ::ₘ y ::ₘ z ::ₘ d)) :
    Tiling n es d ∨ Tiling n es (a ::ₘ b ::ₘ c ::ₘ d) := by
  obtain ⟨ts, he, ht⟩ := hp
  have big : ∀ e ∈ centers n, n ≤ e.2 := by simp [centers]
  by_cases ho : ∀ i ∈ ts.flatMap pathVertices, i < n
  · have used (i : ℕ) (hi : n ≤ i) (hi' : i < n + 3) : i = x ∨ i = y ∨ i = z := by
      have hm := mem_range.mpr hi'
      rw [← he, mem_add, mem_coe, mem_cons, mem_cons, mem_cons] at hm
      exact (hm.resolve_left fun h' => hi.not_gt (ho _ h')).imp_right fun h' =>
        h'.imp_right fun h'' => h''.resolve_right fun h''' => hi.not_gt (hd _ h''')
    have u := used n le_rfl (by omega)
    have v := used (n + 1) (by omega) (by omega)
    have w := used (n + 2) (by omega) (by omega)
    rw [show x = n + 2 by omega, show y = n + 1 by omega, show z = n by omega,
      add_cons, add_cons, add_cons, range_succ, range_succ (n + 1), range_succ n,
      cons_inj_right, cons_inj_right, cons_inj_right] at he
    exact .inl (trim big he ht)
  · push Not at ho
    obtain ⟨i, hi, hle⟩ := ho
    obtain ⟨t, hm, hi⟩ := List.mem_flatMap.mp hi
    have hr := remove_path hm (center_path h (ht _ hm) hi hle) he
    rw [range_succ, range_succ (n + 1), range_succ n, cons_inj_right, cons_inj_right,
      cons_inj_right] at hr
    have lt (i : ℕ) (hi : i ∈ x ::ₘ y ::ₘ z ::ₘ d) : i < n :=
      mem_range.mp (hr ▸ mem_add.mpr (Or.inr hi))
    have ux := lt x (by simp)
    have uy := lt y (by simp)
    have uz := lt z (by simp)
    rw [show x = a by omega, show y = b by omega, show z = c by omega] at hr
    exact .inr (trim big hr (fun t hmem => ht t (List.mem_of_mem_erase hmem)))

private def gadget (n a b c : ℕ) : Edges :=
  centers n ++ arm (n + 3) a (n + 2) ++ arm (n + 5) b (n + 1) ++ arm (n + 7) c n

-- Peel the three leaf paths in reverse order. The old graph must cover either all of
-- its outstanding vertices or all but the candidate's three elements.
private theorem gadget_step {a b c : ℕ} (h : Good n es) (ha : a < n) (hb : b < n) (hc : c < n) :
    Good (n + 9) (es ++ gadget n a b c) ∧ ∀ d : Multiset ℕ, (∀ i ∈ d, i < n) →
      (Tiling (n + 9) (es ++ gadget n a b c) d ↔
        Tiling n es d ∨ Tiling n es (a ::ₘ b ::ₘ c ::ₘ d)) := by
  have h₀ := h.addCenters
  have h₁ := h₀.addArm (a := a) (c := n + 2) (by omega) (by omega) (by omega)
  have h₂ := h₁.addArm (a := b) (c := n + 1) (by omega) (by omega) (by omega)
  simp only [gadget, ← List.append_assoc]
  refine ⟨h₂.addArm (by omega) (by omega) (by omega), fun d hd => ?_⟩
  rw [arm_iff h₂ (by omega) (by omega) (fun i hi => by have := hd i hi; omega)]
  have choices {z : ℕ} (hz : z = c ∨ z = n) :
      Tiling (n + 7) (es ++ centers n ++ arm (n + 3) a (n + 2) ++ arm (n + 5) b (n + 1))
        (z ::ₘ d) ↔ ∃ y, (y = b ∨ y = n + 1) ∧ ∃ x, (x = a ∨ x = n + 2) ∧
          Tiling (n + 3) (es ++ centers n) (x ::ₘ y ::ₘ z ::ₘ d) := by
    have hzd : ∀ i ∈ z ::ₘ d, i < n + 3 := by
      rw [forall_mem_cons]
      exact ⟨by omega, fun i hi => by have := hd i hi; omega⟩
    rw [arm_iff h₁ (by omega) (by omega) (fun i hi => by have := hzd i hi; omega)]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    exact arm_iff h₀ (by omega) (by omega) (forall_mem_cons.mpr ⟨by omega, hzd⟩)
  constructor
  · rintro ⟨z, hz, hp⟩
    obtain ⟨y, hy, x, hx, ht⟩ := (choices hz).mp hp
    exact center_choice h hd hb hc hx hy hz ht
  · rintro (⟨ts, he, ht⟩ | ⟨ts, he, ht⟩)
    · refine ⟨n, .inr rfl, (choices (.inr rfl)).mpr ⟨n + 1, .inr rfl, n + 2, .inr rfl,
        ts, ?_, fun t hm => trace_extend (ht t hm)⟩⟩
      rw [add_cons, add_cons, add_cons, he, range_succ, range_succ (n + 1), range_succ n]
    · refine ⟨c, .inl rfl, (choices (.inl rfl)).mpr ⟨b, .inl rfl, a, .inl rfl,
        (n + 2, n + 1, n) :: ts, ?_, List.forall_mem_cons.mpr ⟨?_, fun t hm =>
          trace_extend (ht t hm)⟩⟩⟩
      · change (n + 2) ::ₘ (n + 1) ::ₘ n ::ₘ (↑(ts.flatMap pathVertices) : Multiset ℕ) + _ = _
        rw [cons_add, cons_add, cons_add, he, range_succ, range_succ (n + 1), range_succ n]
      · simp [pathIn, edgeIn, centers]

/-! ### One gadget per occurrence of a candidate -/

private def edges (u : ℕ) (C : List (List ℕ)) : Edges :=
  C.zipIdx.flatMap fun p =>
    gadget (u + 9 * p.2) (p.1.getD 0 0) (p.1.getD 1 0) (p.1.getD 2 0)

private def Selection (u : ℕ) (C : List (List ℕ)) (d : Multiset ℕ) :=
  ∃ S, List.Sublist S C ∧ ↑S.flatten + d = range u

private theorem selection_last {u a b c : ℕ} {C : List (List ℕ)} :
    Selection u (C ++ [[a, b, c]]) d ↔
      Selection u C d ∨ Selection u C (a ::ₘ b ::ₘ c ::ₘ d) := by
  have eq (S : List (List ℕ)) : ↑(S ++ [[a, b, c]]).flatten + d =
      ↑S.flatten + (a ::ₘ b ::ₘ c ::ₘ d) := by
    rw [List.flatten_append, ← coe_add, add_assoc]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← cons_coe, coe_nil,
      cons_add, zero_add]
  constructor
  · rintro ⟨S, hs, he⟩
    obtain ⟨L, R, rfl, hl, hr⟩ := List.sublist_append_iff.mp hs
    rcases List.sublist_singleton.mp hr with rfl | rfl
    · exact .inl ⟨L, hl, by simpa using he⟩
    · exact .inr ⟨L, hl, (eq L).symm.trans he⟩
  · rintro (⟨S, hs, he⟩ | ⟨S, hs, he⟩)
    · exact ⟨S, List.sublist_append_of_sublist_left hs, he⟩
    · exact ⟨_, hs.append_right _, (eq S).trans he⟩

private theorem tiling_selection {q : ℕ} {C : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, C)) :
    Good (3 * q + 9 * C.length) (edges (3 * q) C) ∧
      ∀ d : Multiset ℕ, (∀ x ∈ d, x < 3 * q) →
        (Tiling (3 * q + 9 * C.length) (edges (3 * q) C) d ↔ Selection (3 * q) C d) := by
  induction C using List.reverseRecOn with
  | nil =>
    simp only [edges, List.length_nil, Nat.mul_zero, Nat.add_zero, List.zipIdx_nil,
      List.flatMap_nil]
    refine ⟨by simp [Good], fun d _ => ?_⟩
    simp only [Selection, List.sublist_nil, exists_eq_left, List.flatten_nil, coe_nil, zero_add]
    constructor
    · rintro ⟨ts, he, ht⟩
      cases ts with
      | nil => simpa using he
      | cons t ts => simpa [pathIn, edgeIn] using ht t List.mem_cons_self
    · exact fun he => ⟨[], by simpa using he, by simp⟩
  | append_singleton C s ih =>
    obtain ⟨hg, ih⟩ := ih (fun t ht => hw t (List.mem_append_left _ ht))
    obtain ⟨hlen, -, hb⟩ := hw s (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
    change ∀ x ∈ [a, b, c], x < 3 * q at hb
    obtain ⟨ha, hb, hc⟩ : a < 3 * q ∧ b < 3 * q ∧ c < 3 * q := by simpa using hb
    have step := gadget_step (a := a) (b := b) (c := c) hg (by omega) (by omega) (by omega)
    have he : edges (3 * q) (C ++ [[a, b, c]]) =
        edges (3 * q) C ++ gadget (3 * q + 9 * C.length) a b c := by
      simp [edges, List.zipIdx_append]
    rw [he, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
    refine ⟨step.1, fun d hd => ?_⟩
    rw [step.2 d (fun i hi => (hd i hi).trans_le (Nat.le_add_right _ _)), selection_last,
      ih d hd, ih _ (by simpa [ha, hb, hc] using hd)]

-- Uniqueness in the source counts list values, not occurrences. Deduplicating the
-- witness preserves its coverage and makes its flattened list duplicate-free.
private theorem selection_iff {q : ℕ} {C : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, C)) :
    Selection (3 * q) C 0 ↔ ExactCoverBy3SetsFeasible (q, C) := by
  constructor
  · rintro ⟨S, hs, he⟩
    rw [add_zero, ← coe_range, coe_eq_coe] at he
    have hd := (List.nodup_flatten.mp (he.nodup_iff.mpr List.nodup_range)).2
    refine ⟨S, hs, fun x hx => ?_⟩
    obtain ⟨s, h, hx⟩ := List.mem_flatten.mp (he.mem_iff.mpr (List.mem_range.mpr hx))
    refine ⟨s, ⟨h, hx⟩, fun t ht => ?_⟩
    by_contra hne
    exact List.disjoint_left.mp (hd.forall ht.1 h hne) ht.2 hx
  · rintro ⟨S, hs, hc⟩
    have sub := (List.dedup_sublist S).trans hs
    have hn : S.dedup.flatten.Nodup := by
      refine List.nodup_flatten.mpr ⟨fun s h => (hw s (sub.subset h)).2.1,
        (List.nodup_dedup S).pairwise_of_forall_ne ?_⟩
      intro s h t ht hne
      refine List.disjoint_left.mpr fun x hx hx' => hne ?_
      exact (hc x ((hw s (sub.subset h)).2.2 x hx)).unique ⟨List.mem_dedup.mp h, hx⟩
        ⟨List.mem_dedup.mp ht, hx'⟩
    refine ⟨_, sub, ?_⟩
    rw [add_zero, ← coe_range, coe_eq_coe, List.perm_ext_iff_of_nodup hn List.nodup_range]
    intro x
    simp only [List.mem_flatten, List.mem_dedup, List.mem_range]
    exact ⟨by rintro ⟨s, h, hx⟩; exact (hw s (hs.subset h)).2.2 x hx,
      fun hx => (hc x hx).exists⟩

/-! ### Checking the input and constructing the graph in polynomial time -/

private def valid (u : ℕ) (s : List ℕ) : Bool :=
  let a := s.getD 0 0
  let b := s.getD 1 0
  let c := s.getD 2 0
  s.length == 3 && !(a == b) && !(a == c) && !(b == c) &&
    decide (a < u) && decide (b < u) && decide (c < u)

private theorem valid_iff (u : ℕ) (s : List ℕ) :
    valid u s ↔ s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < u := by
  by_cases hs : s.length = 3
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hs
    simp [valid, List.getD_eq_getElem?_getD, and_assoc]
  · simp [valid, hs]

private def toPaths (i : ExactCoverBy3SetsInstance) : PartitionIntoP3sInstance :=
  if i.2.all (valid (3 * i.1)) then (3 * i.1 + 9 * i.2.length, edges (3 * i.1) i.2)
  else (1, [])

private theorem rejected : ¬PartitionIntoP3sFeasible (1, []) := by
  rintro ⟨us, hu, -, hp⟩
  have hm := hu.mem_iff.mpr (List.mem_finRange (0 : Fin 1))
  obtain ⟨t, ht, -⟩ := List.mem_flatten.mp hm
  obtain ⟨x, -, y, -, z, -, hxy, -⟩ := hp t ht
  exact hxy (Subsingleton.elim _ _)

private theorem toPaths_iff (i : ExactCoverBy3SetsInstance) :
    (WellFormed (toPaths i) ∧ PartitionIntoP3sFeasible (toPaths i)) ↔
      ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i := by
  obtain ⟨q, C⟩ := i
  have validRows : C.all (valid (3 * q)) ↔ ExactCoverBy3Sets.WellFormed (q, C) := by
    simp only [List.all_eq_true, valid_iff, ExactCoverBy3Sets.WellFormed]
  by_cases hw : ExactCoverBy3Sets.WellFormed (q, C)
  · obtain ⟨hg, ht⟩ := tiling_selection hw
    simp only [toPaths, validRows.mpr hw, ite_true, hg.wf, ← tiling_iff hg,
      ht 0 (by simp), selection_iff hw, hw, true_and]
  · simp [toPaths, validRows, hw, rejected]

-- The default zero has the empty encoding, also returned by firstFrame on an empty list.
private theorem poly_entry : PolyRaw (fun p : List ℕ × ℕ => p.1.getD p.2 0) := by
  have head : PolyRaw (fun l : List ℕ => l.headD 0) := by
    refine ⟨FrameLoop.firstFrame, FrameLoop.polyFirstFrame, ?_⟩
    rintro (_ | ⟨a, l⟩)
    · rfl
    · rw [PolyRaw.encode_cons, FrameLoop.firstFrame_delimit]; rfl
  exact (PolyRaw.dropTakeOne.comp head).congr fun ⟨l, j⟩ => by
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
      List.getD_eq_getElem?_getD]

private theorem poly_valid : PolyRaw (fun p : ExactCoverBy3SetsInstance × List ℕ =>
    valid (3 * p.1.1) p.2) := by
  have get (j : ℕ) : PolyRaw (fun p : ExactCoverBy3SetsInstance × List ℕ => p.2.getD j 0) :=
    (PolyRaw.snd.pair (PolyRaw.const j)).comp poly_entry
  have u : PolyRaw (fun p : ExactCoverBy3SetsInstance × List ℕ => 3 * p.1.1) :=
    (PolyRaw.const 3).natMul (PolyRaw.fst.comp PolyRaw.fst)
  have diff (i j : ℕ) := PolyRaw.boolOp (fun b _ => !b)
    (((get i).pair (get j)).comp PolyRaw.natEq) (PolyRaw.const false)
  have size : PolyRaw (fun p : ExactCoverBy3SetsInstance × List ℕ => decide (p.2.length = 3)) :=
    ((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq
  have lt (j : ℕ) := ((get j).pair u).comp PolyRaw.natLt
  have pairwise := PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and size (diff 0 1)) (diff 0 2)) (diff 1 2)
  refine (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and pairwise (lt 0)) (lt 1)) (lt 2)).congr fun p => ?_
  rw [Bool.eq_iff_iff]
  simp [valid]

private theorem poly_edges :
    PolyRaw (fun i : ExactCoverBy3SetsInstance => edges (3 * i.1) i.2) := by
  refine PolyRaw.listFlatMapIdx (f := fun i (p : List ℕ × ℕ) =>
    gadget (3 * i.1 + 9 * p.2) (p.1.getD 0 0) (p.1.getD 1 0) (p.1.getD 2 0)) PolyRaw.snd ?_
  let A := ExactCoverBy3SetsInstance × List ℕ × ℕ
  have base : PolyRaw (fun p : A => 3 * p.1.1 + 9 * p.2.2) :=
    ((PolyRaw.const 3).natMul (PolyRaw.fst.comp PolyRaw.fst)).natAdd
      ((PolyRaw.const 9).natMul PolyRaw.snd_snd)
  have port (k j c : ℕ) : PolyRaw (fun p : A =>
      arm (3 * p.1.1 + 9 * p.2.2 + k) (p.2.1.getD j 0) (3 * p.1.1 + 9 * p.2.2 + c)) := by
    have v : PolyRaw (fun p : A => p.2.1.getD j 0) :=
      (PolyRaw.snd_fst.pair (PolyRaw.const j)).comp poly_entry
    have b := base.natAdd (PolyRaw.const k)
    exact (v.pair b).cons (((base.natAdd (PolyRaw.const c)).pair b).cons
      (b.pair (b.natAdd (PolyRaw.const 1))).singleton)
  have mid := base.natAdd (PolyRaw.const 1)
  have path := (base.pair mid).cons (mid.pair (base.natAdd (PolyRaw.const 2))).singleton
  exact ((path.append (port 3 0 2)).append (port 5 1 1)).append (port 7 2 0)

private theorem poly_toPaths : PolyRaw toPaths := by
  -- Emit one marker per invalid row and check that the resulting list is empty.
  have bad := PolyRaw.listFlatMap (h := fun i : ExactCoverBy3SetsInstance => i.2)
    (f := fun i s => if valid (3 * i.1) s then [] else [false]) PolyRaw.snd
    (poly_valid.ite PolyRaw.nil (PolyRaw.const [false]))
  have ok : PolyRaw (fun i : ExactCoverBy3SetsInstance => i.2.all (valid (3 * i.1))) := by
    refine (((bad.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr ?_
    intro i
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
      List.all_eq_true]
    simp
  exact ok.ite
    ((((PolyRaw.const 3).natMul PolyRaw.fst).natAdd
      ((PolyRaw.const 9).natMul (PolyRaw.snd.comp PolyRaw.length))).pair poly_edges)
    (PolyRaw.const (1, []))

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ExactCoverBy3SetsInstance) x).elim (1, []) toPaths)

private theorem reduce_correct (x : List Bool) :
    exactCoverBy3SetsDec x = partitionIntoP3sDec (reduce x) := by
  rw [Bool.eq_iff_iff]
  cases hx : bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [reduce, hx, exactCoverBy3SetsDec, partitionIntoP3sDec, rejected]
  | some i => simp [reduce, hx, exactCoverBy3SetsDec, partitionIntoP3sDec, toPaths_iff]

/-- **SAT reduces to PARTITION INTO PATHS OF LENGTH 2.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), PARTITION INTO PATHS; M. E. Dyer and A. M. Frieze, "On the complexity of
partitioning graphs into connected subgraphs", Discrete Applied Mathematics 10 (1985), 139-153. -/
public theorem satDec_polyManyOneRed_partitionIntoP3s :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoP3sDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets ⟨reduce, ?_, reduce_correct⟩
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list polyCanonical_nat))
  have hd := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
    (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat))
  exact (PolyRaw.decodeElim hc hd poly_toPaths (1, [])).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s
