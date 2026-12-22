/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding

import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- Internal reduction graph from 3-COLOR to SIMPLE MAX CUT on graphs of maximum degree 3.
-- Constructs the degree-at-most-3 target instance and proves well-formedness and cut equivalence.

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

-- Vertex tags and binary encodings

inductive Tag
  | z
  | zm
  | x (k : Fin 3)
  | xm (k : Fin 3)
  | w
  | u1 | u2 | u3
  | v1 | v2 | v3
  | ea (k : Fin 3)
  | eb (k : Fin 3)
  | ec (k : Fin 3)
  deriving DecidableEq

def Tag.ord : Tag → ℕ
  | .z => 0
  | .zm => 1
  | .x ⟨0, _⟩ => 2
  | .xm ⟨0, _⟩ => 3
  | .x ⟨1, _⟩ => 4
  | .xm ⟨1, _⟩ => 5
  | .x ⟨2, _⟩ => 6
  | .xm ⟨2, _⟩ => 7
  | .w => 8
  | .u1 => 9
  | .u2 => 10
  | .u3 => 11
  | .v1 => 12
  | .v2 => 13
  | .v3 => 14
  | .ea ⟨0, _⟩ => 15
  | .eb ⟨0, _⟩ => 16
  | .ec ⟨0, _⟩ => 17
  | .ea ⟨1, _⟩ => 18
  | .eb ⟨1, _⟩ => 19
  | .ec ⟨1, _⟩ => 20
  | .ea ⟨2, _⟩ => 21
  | .eb ⟨2, _⟩ => 22
  | .ec ⟨2, _⟩ => 23

def bits5 (n : ℕ) : List Bool :=
  [n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1, (n / 16) % 2 == 1]

def Tag.bits (t : Tag) : List Bool := bits5 t.ord

private theorem Tag.ord_lt (t : Tag) : t.ord < 24 := by
  cases t with
  | x k | xm k | ea k | eb k | ec k => fin_cases k <;> decide
  | _ => decide

private theorem Tag.ord_inj {t₁ t₂ : Tag} (h : t₁.ord = t₂.ord) : t₁ = t₂ := by
  cases t₁ with
  | x k₁ | xm k₁ | ea k₁ | eb k₁ | ec k₁ =>
    fin_cases k₁ <;> (cases t₂ with
      | x k₂ | xm k₂ | ea k₂ | eb k₂ | ec k₂ => fin_cases k₂ <;> simp_all [Tag.ord]
      | _ => simp_all [Tag.ord])
  | _ =>
    cases t₂ with
    | x k₂ | xm k₂ | ea k₂ | eb k₂ | ec k₂ => fin_cases k₂ <;> simp_all [Tag.ord]
    | _ => simp_all [Tag.ord]

private theorem bits5_inj {a b : ℕ} (ha : a < 24) (hb : b < 24) (h : bits5 a = bits5 b) :
    a = b := by
  have h' : ∀ x < 24, ∀ y < 24, bits5 x = bits5 y → x = y := by decide
  exact h' a ha b hb h

private theorem Tag.bits_inj {t₁ t₂ : Tag} (h : t₁.bits = t₂.bits) : t₁ = t₂ :=
  Tag.ord_inj (bits5_inj t₁.ord_lt t₂.ord_lt h)

private theorem Tag.bits_length (t : Tag) : t.bits.length = 5 := rfl

def vtxBits (t : Tag) (a b : ℕ) : List Bool :=
  t.bits ++ List.replicate a true ++ false :: List.replicate b true ++ [true]

def vtx (t : Tag) (a b : ℕ) : ℕ :=
  Computability.decodeNat (vtxBits t a b)

theorem bitEncode_vtx (t : Tag) (a b : ℕ) :
    bitEncode (vtx t a b) = vtxBits t a b := by
  change Computability.encodeNat (Computability.decodeNat (vtxBits t a b)) = vtxBits t a b
  rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  unfold Cslib.Complexity.FramedCNF.normalizeNat vtxBits
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

private theorem vtxBits_length (t : Tag) (a b : ℕ) :
    (vtxBits t a b).length = a + b + 7 := by
  simp [vtxBits, Tag.bits_length]
  omega

private theorem vtx_lt {t : Tag} {a b B : ℕ} (h : a + b + 7 ≤ B) :
    vtx t a b < 2 ^ B := by
  have hs : (vtx t a b).size = a + b + 7 := by
    rw [← BinaryNatEncoding.length_bitEncode, bitEncode_vtx, vtxBits_length]
  have hlt : vtx t a b < 2 ^ (vtx t a b).size := Nat.lt_size_self (vtx t a b)
  rw [hs] at hlt
  exact hlt.trans_le (Nat.pow_le_pow_right (by decide) h)

private theorem rep_false_eq {a₁ a₂ : ℕ} {r₁ r₂ : List Bool}
    (h : List.replicate a₁ true ++ false :: r₁ = List.replicate a₂ true ++ false :: r₂) :
    a₁ = a₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simpa using h
    | succ a₂ => simp [List.replicate_succ] at h
  | succ a₁ ih =>
    cases a₂ with
    | zero => simp [List.replicate_succ] at h
    | succ a₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

private theorem vtx_inj {t₁ t₂ : Tag} {a₁ a₂ b₁ b₂ : ℕ}
    (h : vtx t₁ a₁ b₁ = vtx t₂ a₂ b₂) : t₁ = t₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : vtxBits t₁ a₁ b₁ = vtxBits t₂ a₂ b₂ := by
    rw [← bitEncode_vtx, ← bitEncode_vtx, h]
  have ht : t₁.bits = t₂.bits := by
    have h1 := congrArg (List.take 5) hb
    simpa only [vtxBits, List.append_assoc, List.take_left' t₁.bits_length,
      List.take_left' t₂.bits_length] using h1
  have hd : List.replicate a₁ true ++ false :: (List.replicate b₁ true ++ [true]) =
      List.replicate a₂ true ++ false :: (List.replicate b₂ true ++ [true]) := by
    have h1 := congrArg (List.drop 5) hb
    simpa only [vtxBits, List.append_assoc, List.cons_append, List.drop_left' t₁.bits_length,
      List.drop_left' t₂.bits_length] using h1
  obtain ⟨ha, hr⟩ := rep_false_eq hd
  have hbl := congrArg List.length hr
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hbl
  exact ⟨Tag.bits_inj ht, ha, by omega⟩

private theorem vtx_eq_iff {t₁ t₂ : Tag} {a₁ a₂ b₁ b₂ : ℕ} :
    vtx t₁ a₁ b₁ = vtx t₂ a₂ b₂ ↔ t₁ = t₂ ∧ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨vtx_inj, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

-- Graph construction

def zStepEdges (s : ℕ) : List (ℕ × ℕ) :=
  [(vtx .z s 0, vtx .zm s 0), (vtx .z (s + 1) 0, vtx .zm s 0)]

def zChainEdges (R : ℕ) : List (ℕ × ℕ) :=
  (List.range R).flatMap zStepEdges

def xStepEdges (v s : ℕ) : List (ℕ × ℕ) :=
  [ (vtx (.x 0) v s, vtx (.xm 0) v s), (vtx (.x 0) v (s + 1), vtx (.xm 0) v s),
    (vtx (.x 1) v s, vtx (.xm 1) v s), (vtx (.x 1) v (s + 1), vtx (.xm 1) v s),
    (vtx (.x 2) v s, vtx (.xm 2) v s), (vtx (.x 2) v (s + 1), vtx (.xm 2) v s) ]

def xChainEdges (n m : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range m).flatMap fun s => xStepEdges v s

def vtxBlockEdges (v : ℕ) : List (ℕ × ℕ) :=
  [ (vtx .z v 0,     vtx .w v 0),
    (vtx .w v 0,     vtx .u1 v 0),
    (vtx (.x 0) v 0, vtx .u2 v 0),
    (vtx .u3 v 0,    vtx .v1 v 0),
    (vtx (.x 1) v 0, vtx .v2 v 0),
    (vtx (.x 2) v 0, vtx .v3 v 0),
    (vtx .u1 v 0,    vtx .u2 v 0),
    (vtx .u2 v 0,    vtx .u3 v 0),
    (vtx .u1 v 0,    vtx .u3 v 0),
    (vtx .v1 v 0,    vtx .v2 v 0),
    (vtx .v2 v 0,    vtx .v3 v 0),
    (vtx .v1 v 0,    vtx .v3 v 0) ]

def vtxGadgetEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap vtxBlockEdges

def edgeGad1Block (n t : ℕ) : List (ℕ × ℕ) :=
  [ (vtx .z (n + 3 * t) 0,     vtx (.ea 0) t 0),
    (vtx (.ea 0) t 0,          vtx (.eb 0) t 0),
    (vtx (.eb 0) t 0,          vtx (.ec 0) t 0),
    (vtx (.ea 0) t 0,          vtx (.ec 0) t 0),
    (vtx .z (n + 3 * t + 1) 0, vtx (.ea 1) t 0),
    (vtx (.ea 1) t 0,          vtx (.eb 1) t 0),
    (vtx (.eb 1) t 0,          vtx (.ec 1) t 0),
    (vtx (.ea 1) t 0,          vtx (.ec 1) t 0),
    (vtx .z (n + 3 * t + 2) 0, vtx (.ea 2) t 0),
    (vtx (.ea 2) t 0,          vtx (.eb 2) t 0),
    (vtx (.eb 2) t 0,          vtx (.ec 2) t 0),
    (vtx (.ea 2) t 0,          vtx (.ec 2) t 0) ]

def edgeGad1Edges (n m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap (edgeGad1Block n)

def edgeGad2Block (t u v : ℕ) : List (ℕ × ℕ) :=
  [ (vtx (.x 0) u (t + 1), vtx (.eb 0) t 0),
    (vtx (.x 0) v (t + 1), vtx (.ec 0) t 0),
    (vtx (.x 1) u (t + 1), vtx (.eb 1) t 0),
    (vtx (.x 1) v (t + 1), vtx (.ec 1) t 0),
    (vtx (.x 2) u (t + 1), vtx (.eb 2) t 0),
    (vtx (.x 2) v (t + 1), vtx (.ec 2) t 0) ]

def edgeGad2Aux : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | t, (u, v) :: es => edgeGad2Block t u v ++ edgeGad2Aux (t + 1) es

def edgeGad2Edges (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  edgeGad2Aux 0 es

def targetN (n m : ℕ) : ℕ := 2 ^ (n + 3 * m + 7)

def targetK (n m : ℕ) : ℕ := 12 * n + 21 * m + 6 * n * m

def targetEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  zChainEdges (n + 3 * es.length) ++ xChainEdges n es.length ++
    vtxGadgetEdges n ++ edgeGad1Edges n es.length ++ edgeGad2Edges es

def targetInstance (n : ℕ) (es : List (ℕ × ℕ)) : SimpleMaxCutDegreeThreeInstance :=
  (targetN n es.length, targetEdges n es, targetK n es.length)

-- Well-formedness and degree bound

private def EdgeTagLt (e : ℕ × ℕ) : Prop :=
  ∃ t₁ a₁ b₁ t₂ a₂ b₂, e = (vtx t₁ a₁ b₁, vtx t₂ a₂ b₂) ∧ t₁.ord < t₂.ord

private theorem ne_of_edgeTagLt {e : ℕ × ℕ} (h : EdgeTagLt e) : e.1 ≠ e.2 := by
  rcases h with ⟨t₁, a₁, b₁, t₂, a₂, b₂, rfl, hlt⟩
  intro heq
  obtain ⟨rfl, -, -⟩ := vtx_inj heq
  omega

private theorem swap_not_mem_of_edgeTagLt {E : List (ℕ × ℕ)} (h : ∀ e ∈ E, EdgeTagLt e)
    {e : ℕ × ℕ} (he : e ∈ E) : (e.2, e.1) ∉ E := by
  intro hrev
  rcases h e he with ⟨t₁, a₁, b₁, t₂, a₂, b₂, h1, hlt1⟩
  rcases h (e.2, e.1) hrev with ⟨s₁, c₁, d₁, s₂, c₂, d₂, h2, hlt2⟩
  rw [h1] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, -, -⟩ := vtx_inj h2.1
  obtain ⟨rfl, -, -⟩ := vtx_inj h2.2
  omega

private theorem zChain_bounds {R : ℕ} {e : ℕ × ℕ} (he : e ∈ zChainEdges R) :
    e.1 < 2 ^ (R + 7) ∧ e.2 < 2 ^ (R + 7) ∧ EdgeTagLt e ∧
    (∃ s, e.1 = vtx .z s 0 ∧ (e.2 = vtx .zm s 0 ∨ e.2 = vtx .zm (s - 1) 0)) := by
  simp only [zChainEdges, List.mem_flatMap, List.mem_range, zStepEdges, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨s, hs, rfl | rfl⟩
  · exact ⟨vtx_lt (by omega), vtx_lt (by omega),
      ⟨.z, s, 0, .zm, s, 0, rfl, by decide⟩, ⟨s, rfl, Or.inl rfl⟩⟩
  · exact ⟨vtx_lt (by omega), vtx_lt (by omega),
      ⟨.z, s + 1, 0, .zm, s, 0, rfl, by decide⟩, ⟨s + 1, rfl, Or.inr (by simp)⟩⟩

private theorem xChain_bounds {n m : ℕ} {e : ℕ × ℕ} (he : e ∈ xChainEdges n m) :
    e.1 < targetN n m ∧ e.2 < targetN n m ∧ EdgeTagLt e ∧
    (∃ k : Fin 3, ∃ v s, e.2 = vtx (.xm k) v s) := by
  simp only [xChainEdges, List.mem_flatMap, List.mem_range, xStepEdges, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨v, hv, s, hs, rfl | rfl | rfl | rfl | rfl | rfl⟩
  all_goals exact ⟨vtx_lt (by omega), vtx_lt (by omega),
    ⟨_, _, _, _, _, _, rfl, by decide⟩, ⟨_, v, s, rfl⟩⟩

private theorem vtxGadget_bounds {n m : ℕ} {e : ℕ × ℕ} (he : e ∈ vtxGadgetEdges n) :
    e.1 < targetN n m ∧ e.2 < targetN n m ∧ EdgeTagLt e ∧
    (∃ t : Tag, (t = .w ∨ t = .u1 ∨ t = .u2 ∨ t = .u3 ∨ t = .v1 ∨ t = .v2 ∨ t = .v3) ∧
      ∃ v, e.2 = vtx t v 0) := by
  simp only [vtxGadgetEdges, List.mem_flatMap, List.mem_range, vtxBlockEdges, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨v, hv, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
  all_goals exact ⟨vtx_lt (by omega), vtx_lt (by omega),
    ⟨_, _, _, _, _, _, rfl, by decide⟩, ⟨_, by simp, v, rfl⟩⟩

private theorem edgeGad1_bounds {n m : ℕ} {e : ℕ × ℕ} (he : e ∈ edgeGad1Edges n m) :
    e.1 < targetN n m ∧ e.2 < targetN n m ∧ EdgeTagLt e ∧
    (∃ t₁ t₂ : Tag, (t₁ = .z ∨ (∃ k, t₁ = .ea k) ∨ (∃ k, t₁ = .eb k)) ∧
      ((∃ k, t₂ = .ea k) ∨ (∃ k, t₂ = .eb k) ∨ (∃ k, t₂ = .ec k)) ∧
      ∃ a b c d, e = (vtx t₁ a b, vtx t₂ c d)) := by
  simp only [edgeGad1Edges, List.mem_flatMap, List.mem_range, edgeGad1Block, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨t, ht, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
  all_goals exact ⟨vtx_lt (by omega), vtx_lt (by omega),
    ⟨_, _, _, _, _, _, rfl, by decide⟩, ⟨_, _, by simp, by simp, _, _, _, _, rfl⟩⟩

private theorem edgeGad2Aux_mem {t₀ : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (he : e ∈ edgeGad2Aux t₀ es) :
    ∃ (j : ℕ) (hj : j < es.length), e ∈ edgeGad2Block (t₀ + j) (es[j]).1 (es[j]).2 := by
  induction es generalizing t₀ with
  | nil => simp [edgeGad2Aux] at he
  | cons p es ih =>
    rcases p with ⟨u, v⟩
    simp only [edgeGad2Aux, List.mem_append] at he
    rcases he with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    · obtain ⟨j, hj, hm⟩ := ih h
      refine ⟨j + 1, by simp [hj], ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hm

private theorem edgeGad2_bounds {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) {e : ℕ × ℕ} (he : e ∈ edgeGad2Edges es) :
    e.1 < targetN n es.length ∧ e.2 < targetN n es.length ∧ EdgeTagLt e ∧
    (∃ k : Fin 3, ∃ u t, (e = (vtx (.x k) u (t + 1), vtx (.eb k) t 0) ∨
      e = (vtx (.x k) u (t + 1), vtx (.ec k) t 0))) := by
  obtain ⟨j, hj, hm⟩ := edgeGad2Aux_mem he
  have hp := hb es[j] (List.getElem_mem hj)
  simp only [Nat.zero_add, edgeGad2Block, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨vtx_lt (by omega), vtx_lt (by omega), ⟨_, _, _, _, _, _, rfl, by decide⟩,
      ⟨0, es[j].1, j, Or.inl rfl⟩⟩
  · exact ⟨vtx_lt (by omega), vtx_lt (by omega), ⟨_, _, _, _, _, _, rfl, by decide⟩,
      ⟨0, es[j].2, j, Or.inr rfl⟩⟩
  · exact ⟨vtx_lt (by omega), vtx_lt (by omega), ⟨_, _, _, _, _, _, rfl, by decide⟩,
      ⟨1, es[j].1, j, Or.inl rfl⟩⟩
  · exact ⟨vtx_lt (by omega), vtx_lt (by omega), ⟨_, _, _, _, _, _, rfl, by decide⟩,
      ⟨1, es[j].2, j, Or.inr rfl⟩⟩
  · exact ⟨vtx_lt (by omega), vtx_lt (by omega), ⟨_, _, _, _, _, _, rfl, by decide⟩,
      ⟨2, es[j].1, j, Or.inl rfl⟩⟩
  · exact ⟨vtx_lt (by omega), vtx_lt (by omega), ⟨_, _, _, _, _, _, rfl, by decide⟩,
      ⟨2, es[j].2, j, Or.inr rfl⟩⟩

private theorem zChain_nodup (R : ℕ) : (zChainEdges R).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun s _ => ?_,
    List.nodup_range.imp_of_mem fun _ _ hne e h1 h2 => ?_⟩
  · simp [zStepEdges, vtx_eq_iff]
  · simp only [zStepEdges, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      (simp only [Prod.mk.injEq] at h; have := (vtx_inj h.2).2.1; exact hne this)

private theorem xStep_nodup (v s : ℕ) : (xStepEdges v s).Nodup := by
  simp [xStepEdges, vtx_eq_iff]

private theorem xChain_nodup (n m : ℕ) : (xChainEdges n m).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun v _ => ?_,
    List.nodup_range.imp_of_mem fun _ _ hne e h1 h2 => ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun s _ => xStep_nodup v s,
      List.nodup_range.imp_of_mem fun _ _ hne e h1 h2 => ?_⟩
    have hs (a : ℕ) (e : ℕ × ℕ) (he : e ∈ xStepEdges v a) : ∃ k, e.2 = vtx (.xm k) v a := by
      simp only [xStepEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨k₁, hk₁⟩ := hs _ e h1
    obtain ⟨k₂, hk₂⟩ := hs _ e h2
    rw [hk₁] at hk₂
    exact hne (vtx_inj hk₂).2.2
  · have hv (a : ℕ) (e : ℕ × ℕ) (he : e ∈ (List.range m).flatMap fun s => xStepEdges a s) :
        ∃ k s, e.2 = vtx (.xm k) a s := by
      simp only [List.mem_flatMap, xStepEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨s, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> exact ⟨_, s, rfl⟩
    obtain ⟨k₁, s₁, hk₁⟩ := hv _ e h1
    obtain ⟨k₂, s₂, hk₂⟩ := hv _ e h2
    rw [hk₁] at hk₂
    exact hne (vtx_inj hk₂).2.1

private theorem vtxBlock_nodup (v : ℕ) : (vtxBlockEdges v).Nodup := by
  simp [vtxBlockEdges, vtx_eq_iff]

private theorem vtxGadget_nodup (n : ℕ) : (vtxGadgetEdges n).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun v _ => vtxBlock_nodup v,
    List.nodup_range.imp_of_mem fun _ _ hne e h1 h2 => ?_⟩
  have hv (a : ℕ) (e : ℕ × ℕ) (he : e ∈ vtxBlockEdges a) : ∃ t, e.2 = vtx t a 0 := by
    simp only [vtxBlockEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl⟩
  obtain ⟨t₁, ht₁⟩ := hv _ e h1
  obtain ⟨t₂, ht₂⟩ := hv _ e h2
  rw [ht₁] at ht₂
  exact hne (vtx_inj ht₂).2.1

private theorem edgeGad1Block_nodup (n t : ℕ) : (edgeGad1Block n t).Nodup := by
  simp [edgeGad1Block, vtx_eq_iff]

private theorem edgeGad1_nodup (n m : ℕ) : (edgeGad1Edges n m).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun t _ => edgeGad1Block_nodup n t,
    List.nodup_range.imp_of_mem fun _ _ hne e h1 h2 => ?_⟩
  have ht (t : ℕ) (e : ℕ × ℕ) (he : e ∈ edgeGad1Block n t) : ∃ tag, e.2 = vtx tag t 0 := by
    simp only [edgeGad1Block, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl⟩
  obtain ⟨tag₁, h1'⟩ := ht _ e h1
  obtain ⟨tag₂, h2'⟩ := ht _ e h2
  rw [h1'] at h2'
  exact hne (vtx_inj h2').2.1

private theorem edgeGad2Block_nodup (t u v : ℕ) : (edgeGad2Block t u v).Nodup := by
  simp only [edgeGad2Block, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true, not_or]
  repeat' constructor
  all_goals intro h
  all_goals have := (vtx_inj h.2).1; cases this

private theorem edgeGad2Aux_nodup (t₀ : ℕ) (es : List (ℕ × ℕ)) :
    (edgeGad2Aux t₀ es).Nodup := by
  induction es generalizing t₀ with
  | nil => simp [edgeGad2Aux]
  | cons p es ih =>
    rcases p with ⟨u, v⟩
    rw [edgeGad2Aux, List.nodup_append]
    refine ⟨edgeGad2Block_nodup t₀ u v, ih (t₀ + 1), fun e h1 e' h2 hee => ?_⟩
    subst hee
    obtain ⟨j, _, hm⟩ := edgeGad2Aux_mem h2
    have ht (t a b : ℕ) (e : ℕ × ℕ) (he : e ∈ edgeGad2Block t a b) :
        ∃ tag, e.2 = vtx tag t 0 := by
      simp only [edgeGad2Block, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨tag₁, h1'⟩ := ht t₀ u v e h1
    obtain ⟨tag₂, h2'⟩ := ht (t₀ + 1 + j) _ _ e hm
    rw [h1'] at h2'
    have := (vtx_inj h2').2.1
    omega

private theorem targetEdges_nodup {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    (targetEdges n es).Nodup := by
  unfold targetEdges
  have disj_snd (L₁ L₂ : List (ℕ × ℕ)) (h : ∀ e₁ ∈ L₁, ∀ e₂ ∈ L₂, e₁ ≠ e₂)
      (h1 : L₁.Nodup) (h2 : L₂.Nodup) : (L₁ ++ L₂).Nodup :=
    List.nodup_append.mpr ⟨h1, h2, h⟩
  have h12 : (zChainEdges (n + 3 * es.length) ++ xChainEdges n es.length).Nodup := by
    refine disj_snd _ _ (fun e₁ h1 e₂ h2 he => ?_) (zChain_nodup _) (xChain_nodup _ _)
    subst he
    obtain ⟨-, -, -, s, -, hs | hs⟩ := zChain_bounds h1 <;>
      obtain ⟨-, -, -, k, v, s', hx⟩ := xChain_bounds h2 <;>
      (rw [hs] at hx; cases (vtx_inj hx).1)
  have h123 : (zChainEdges (n + 3 * es.length) ++ xChainEdges n es.length ++
      vtxGadgetEdges n).Nodup := by
    refine disj_snd _ _ (fun e₁ h1 e₂ h2 he => ?_) h12 (vtxGadget_nodup _)
    subst he
    obtain ⟨-, -, -, t, ht, v, hv⟩ := vtxGadget_bounds (m := es.length) h2
    rcases List.mem_append.mp h1 with h1 | h1
    · obtain ⟨-, -, -, s, -, hs | hs⟩ := zChain_bounds h1 <;>
        (rw [hs] at hv; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases (vtx_inj hv).1)
    · obtain ⟨-, -, -, k, v', s', hx⟩ := xChain_bounds h1
      rw [hx] at hv
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases (vtx_inj hv).1
  have h1234 : (zChainEdges (n + 3 * es.length) ++ xChainEdges n es.length ++
      vtxGadgetEdges n ++ edgeGad1Edges n es.length).Nodup := by
    refine disj_snd _ _ (fun e₁ h1 e₂ h2 he => ?_) h123 (edgeGad1_nodup _ _)
    subst he
    obtain ⟨-, -, -, t₁, t₂, -, ht₂, a, b, c, d, heq⟩ := edgeGad1_bounds h2
    have h2' : e₁.2 = vtx t₂ c d := congrArg Prod.snd heq
    rcases List.mem_append.mp h1 with h1 | h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · obtain ⟨-, -, -, s, -, hs | hs⟩ := zChain_bounds h1 <;>
          (rw [hs] at h2'; rcases ht₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
            cases (vtx_inj h2').1)
      · obtain ⟨-, -, -, k', v', s', hx⟩ := xChain_bounds h1
        rw [hx] at h2'
        rcases ht₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases (vtx_inj h2').1
    · obtain ⟨-, -, -, t, ht, v, hv⟩ := vtxGadget_bounds (m := es.length) h1
      rw [hv] at h2'
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases ht₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases (vtx_inj h2').1
  refine disj_snd _ _ (fun e₁ h1 e₂ h2 he => ?_) h1234 (edgeGad2Aux_nodup 0 es)
  subst he
  obtain ⟨-, -, -, k, u, t, h2' | h2'⟩ := edgeGad2_bounds hb h2 <;>
    (have hf1 : e₁.1 = vtx (.x k) u (t + 1) := congrArg Prod.fst h2';
     have hf2 : e₁.2 = _ := congrArg Prod.snd h2')
  all_goals
    rcases List.mem_append.mp h1 with h1 | h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · obtain ⟨-, -, -, s, hz, -⟩ := zChain_bounds h1
          rw [hz] at hf1; cases (vtx_inj hf1).1
        · obtain ⟨-, -, -, k', v', s', hx⟩ := xChain_bounds h1
          rw [hx] at hf2; cases (vtx_inj hf2).1
      · obtain ⟨-, -, -, tg, htg, v', hv⟩ := vtxGadget_bounds (m := es.length) h1
        rw [hv] at hf2
        rcases htg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases (vtx_inj hf2).1
    · obtain ⟨-, -, -, t₁, t₂, ht₁, -, a, b, c, d, heq⟩ := edgeGad1_bounds h1
      have h1' : e₁.1 = vtx t₁ a b := congrArg Prod.fst heq
      rw [h1'] at hf1
      rcases ht₁ with rfl | ⟨k', rfl⟩ | ⟨k', rfl⟩ <;> cases (vtx_inj hf1).1

private theorem maxCut_wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    MaxCut.WellFormed (targetInstance n es) := by
  have hall : ∀ e ∈ targetEdges n es,
      e.1 < targetN n es.length ∧ e.2 < targetN n es.length ∧ EdgeTagLt e := by
    intro e he
    simp only [targetEdges, List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · obtain ⟨h1, h2, h3, -⟩ := zChain_bounds he
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := xChain_bounds he
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := vtxGadget_bounds (m := es.length) he
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := edgeGad1_bounds he
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := edgeGad2_bounds hb he
      exact ⟨h1, h2, h3⟩
  refine ⟨targetEdges_nodup hb, fun e he => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall e he
  exact ⟨h1, h2, ne_of_edgeTagLt h3, swap_not_mem_of_edgeTagLt (fun x hx => (hall x hx).2.2) he⟩

-- Degree bound via incident edge counting

private def incCount (a : ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  (E.filter fun e => decide (e.1 = a ∨ e.2 = a)).length

private theorem incCount_append (a : ℕ) (E₁ E₂ : List (ℕ × ℕ)) :
    incCount a (E₁ ++ E₂) = incCount a E₁ + incCount a E₂ := by
  simp [incCount, List.filter_append]

private theorem incCount_flatMap {α : Type} (a : ℕ) (l : List α) (f : α → List (ℕ × ℕ)) :
    incCount a (l.flatMap f) = (l.map fun x => incCount a (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [incCount_append, ih]

open Classical in
private theorem degree_edgeGraph_le_incCount (N : ℕ) (E : List (ℕ × ℕ)) (v : Fin N) :
    (edgeGraph N E).degree v ≤ incCount v.1 E := by
  let nbrs : List ℕ := (E.filter fun e => decide (e.1 = v.1 ∨ e.2 = v.1)).map
    fun e => if e.1 = v.1 then e.2 else e.1
  have hsub : ((edgeGraph N E).neighborFinset v).image Fin.val ⊆ nbrs.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨w, hw, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, edgeGraph, SimpleGraph.fromRel_adj] at hw
    rcases hw with ⟨hvw, hmem | hmem⟩
    · simp only [nbrs, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨(v.1, w.1), ⟨hmem, Or.inl rfl⟩, by simp⟩
    · simp only [nbrs, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      have hne : w.1 ≠ v.1 := fun h => hvw (Fin.ext h.symm)
      exact ⟨(w.1, v.1), ⟨hmem, Or.inr rfl⟩, by simp [hne]⟩
  calc (edgeGraph N E).degree v
      = ((edgeGraph N E).neighborFinset v).card := rfl
    _ = (((edgeGraph N E).neighborFinset v).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ nbrs.toFinset.card := Finset.card_le_card hsub
    _ ≤ nbrs.length := List.toFinset_card_le _
    _ = incCount v.1 E := by simp [nbrs, incCount]

private theorem sum_range_le_of_unique {R k : ℕ} {f : ℕ → ℕ}
    (h : ∀ s < R, f s = 0 ∨ s = k) :
    ((List.range R).map f).sum ≤ f k := by
  rw [show ((List.range R).map f).sum = ∑ s ∈ Finset.range R, f s by
    rw [Finset.sum_eq_multiset_sum]; rfl]
  by_cases hk : k < R
  · rw [Finset.sum_eq_single k
      (fun s hs hne => (h s (Finset.mem_range.mp hs)).resolve_right hne)
      (fun hk' => absurd (Finset.mem_range.mpr hk) hk')]
  · rw [Finset.sum_eq_zero (fun s hs => (h s (Finset.mem_range.mp hs)).resolve_right
      (by have := Finset.mem_range.mp hs; omega))]
    exact Nat.zero_le _

private theorem sum_range_le_of_two {R k₁ k₂ : ℕ} {f : ℕ → ℕ} (hne : k₁ ≠ k₂)
    (h : ∀ s < R, f s = 0 ∨ s = k₁ ∨ s = k₂) :
    ((List.range R).map f).sum ≤ f k₁ + f k₂ := by
  rw [show ((List.range R).map f).sum = ∑ s ∈ Finset.range R, f s by
    rw [Finset.sum_eq_multiset_sum]; rfl]
  calc ∑ s ∈ Finset.range R, f s ≤ ∑ s ∈ {k₁, k₂}, f s := by
        rw [← Finset.sum_filter_ne_zero]
        apply Finset.sum_le_sum_of_subset
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        rcases h s hs.1 with h0 | rfl | rfl
        · exact absurd h0 hs.2
        · simp
        · simp
    _ = f k₁ + f k₂ := Finset.sum_pair hne

private theorem incCount_eq_zero {a : ℕ} {E : List (ℕ × ℕ)}
    (h : ∀ e ∈ E, e.1 ≠ a ∧ e.2 ≠ a) : incCount a E = 0 := by
  unfold incCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  have ⟨h1, h2⟩ := h e he
  simp [h1, h2]

private theorem incCount_le_length (a : ℕ) (E : List (ℕ × ℕ)) :
    incCount a E ≤ E.length :=
  List.length_filter_le _ _

private theorem incCount_zChain (R : ℕ) (t : Tag) (a b : ℕ) :
    incCount (vtx t a b) (zChainEdges R) ≤
      if (t = .z ∨ t = .zm) ∧ b = 0 then 2 else 0 := by
  rw [zChainEdges, incCount_flatMap]
  by_cases ht : (t = .z ∨ t = .zm) ∧ b = 0
  · simp only [ht]
    rcases ht with ⟨rfl | rfl, rfl⟩
    · cases a with
      | zero =>
        calc ((List.range R).map fun s => incCount (vtx .z 0 0) (zStepEdges s)).sum
            ≤ incCount (vtx .z 0 0) (zStepEdges 0) :=
              sum_range_le_of_unique (k := 0) fun s _ => by
                by_cases hs : s = 0
                · exact Or.inr hs
                · left
                  refine incCount_eq_zero fun e he => ?_
                  simp only [zStepEdges, List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl <;>
                    exact ⟨fun h => by have := (vtx_inj h).2.1; omega,
                      fun h => (by cases (vtx_inj h).1)⟩
          _ ≤ 2 := incCount_le_length _ _
      | succ a' =>
        have hstep : ∀ s, incCount (vtx .z (a' + 1) 0) (zStepEdges s) ≤ 1 := fun s => by
          simp only [incCount, zStepEdges, List.filter_cons, List.filter_nil]
          by_cases h1 : vtx .z s 0 = vtx .z (a' + 1) 0 ∨ vtx .zm s 0 = vtx .z (a' + 1) 0
          · have hs : s = a' + 1 := by
              rcases h1 with h1 | h1
              · exact (vtx_inj h1).2.1
              · cases (vtx_inj h1).1
            have h2 : ¬ (vtx .z (s + 1) 0 = vtx .z (a' + 1) 0 ∨
                vtx .zm s 0 = vtx .z (a' + 1) 0) := by
              rintro (h | h)
              · have := (vtx_inj h).2.1; omega
              · cases (vtx_inj h).1
            simp [h1, h2]
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
        calc ((List.range R).map fun s => incCount (vtx .z (a' + 1) 0) (zStepEdges s)).sum
            ≤ incCount (vtx .z (a' + 1) 0) (zStepEdges a') +
                incCount (vtx .z (a' + 1) 0) (zStepEdges (a' + 1)) :=
              sum_range_le_of_two (k₁ := a') (k₂ := a' + 1) (by omega) fun s _ => by
                by_cases h1 : s = a'
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : s = a' + 1
                  · exact Or.inr (Or.inr h2)
                  · left
                    refine incCount_eq_zero fun e he => ?_
                    simp only [zStepEdges, List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl <;>
                      exact ⟨fun h => by have := (vtx_inj h).2.1; omega,
                        fun h => (by cases (vtx_inj h).1)⟩
          _ ≤ 1 + 1 := Nat.add_le_add (hstep a') (hstep (a' + 1))
          _ = 2 := rfl
    · calc ((List.range R).map fun s => incCount (vtx .zm a 0) (zStepEdges s)).sum
          ≤ incCount (vtx .zm a 0) (zStepEdges a) :=
            sum_range_le_of_unique (k := a) fun s _ => by
              by_cases hs : s = a
              · exact Or.inr hs
              · left
                refine incCount_eq_zero fun e he => ?_
                simp only [zStepEdges, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl <;>
                  exact ⟨fun h => (by cases (vtx_inj h).1),
                    fun h => hs (vtx_inj h).2.1⟩
        _ ≤ 2 := incCount_le_length _ _
  · simp only [ht, ↓reduceIte, Nat.le_zero]
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    refine incCount_eq_zero fun e he => ?_
    simp only [zStepEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      exact ⟨fun h => ht ⟨Or.inl (vtx_inj h).1.symm, (vtx_inj h).2.2.symm⟩,
        fun h => ht ⟨Or.inr (vtx_inj h).1.symm, (vtx_inj h).2.2.symm⟩⟩

private theorem incCount_xStep_x (k : Fin 3) (v s a b : ℕ) :
    incCount (vtx (.x k) a b) (xStepEdges v s) ≤
      if v = a ∧ (s = b ∨ s + 1 = b) then 1 else 0 := by
  fin_cases k <;>
  · simp only [incCount, xStepEdges, List.filter_cons, List.filter_nil]
    by_cases hv : v = a
    · subst hv
      by_cases h1 : s = b
      · subst h1
        simp [vtx_eq_iff]
      · by_cases h2 : s + 1 = b
        · subst h2
          simp [vtx_eq_iff]
        · simp [vtx_eq_iff, h1, h2]
    · simp [vtx_eq_iff, hv]

private theorem incCount_xStep_xm (k : Fin 3) (v s a b : ℕ) :
    incCount (vtx (.xm k) a b) (xStepEdges v s) ≤
      if v = a ∧ s = b then 2 else 0 := by
  fin_cases k <;>
  · simp only [incCount, xStepEdges, List.filter_cons, List.filter_nil]
    by_cases hv : v = a
    · subst hv
      by_cases hs : s = b
      · subst hs; simp [vtx_eq_iff]
      · simp [vtx_eq_iff, hs]
    · simp [vtx_eq_iff, hv]

private theorem incCount_xChain (n m : ℕ) (t : Tag) (a b : ℕ) :
    incCount (vtx t a b) (xChainEdges n m) ≤
      match t with
      | .x _ => if b = 0 then 1 else 2
      | .xm _ => 2
      | _ => 0 := by
  rw [xChainEdges, incCount_flatMap]
  cases t with
  | x k =>
    have houter : ((List.range n).map fun v =>
        incCount (vtx (.x k) a b) ((List.range m).flatMap fun s => xStepEdges v s)).sum ≤
        incCount (vtx (.x k) a b) ((List.range m).flatMap fun s => xStepEdges a s) := by
      refine sum_range_le_of_unique (k := a) fun v _ => ?_
      by_cases hv : v = a
      · exact Or.inr hv
      · left
        rw [incCount_flatMap]
        refine List.sum_eq_zero fun _ hy => ?_
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
        simpa [hv] using incCount_xStep_x k v s a b
    refine houter.trans ?_
    rw [incCount_flatMap]
    cases b with
    | zero =>
      simp only [↓reduceIte]
      calc ((List.range m).map fun s => incCount (vtx (.x k) a 0) (xStepEdges a s)).sum
          ≤ incCount (vtx (.x k) a 0) (xStepEdges a 0) :=
            sum_range_le_of_unique (k := 0) fun s _ => by
              by_cases hs : s = 0
              · exact Or.inr hs
              · left
                simpa [hs] using incCount_xStep_x k a s a 0
        _ ≤ 1 := by simpa using incCount_xStep_x k a 0 a 0
    | succ b' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      calc ((List.range m).map fun s => incCount (vtx (.x k) a (b' + 1)) (xStepEdges a s)).sum
          ≤ incCount (vtx (.x k) a (b' + 1)) (xStepEdges a b') +
              incCount (vtx (.x k) a (b' + 1)) (xStepEdges a (b' + 1)) :=
            sum_range_le_of_two (k₁ := b') (k₂ := b' + 1) (by omega) fun s _ => by
              by_cases h1 : s = b'
              · exact Or.inr (Or.inl h1)
              · by_cases h2 : s = b' + 1
                · exact Or.inr (Or.inr h2)
                · left
                  simpa [h1, h2] using incCount_xStep_x k a s a (b' + 1)
        _ ≤ 1 + 1 := Nat.add_le_add
            (by simpa using incCount_xStep_x k a b' a (b' + 1))
            (by simpa using incCount_xStep_x k a (b' + 1) a (b' + 1))
        _ = 2 := rfl
  | xm k =>
    have houter : ((List.range n).map fun v =>
        incCount (vtx (.xm k) a b) ((List.range m).flatMap fun s => xStepEdges v s)).sum ≤
        incCount (vtx (.xm k) a b) ((List.range m).flatMap fun s => xStepEdges a s) := by
      refine sum_range_le_of_unique (k := a) fun v _ => ?_
      by_cases hv : v = a
      · exact Or.inr hv
      · left
        rw [incCount_flatMap]
        refine List.sum_eq_zero fun _ hy => ?_
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
        simpa [hv] using incCount_xStep_xm k v s a b
    refine houter.trans ?_
    rw [incCount_flatMap]
    calc ((List.range m).map fun s => incCount (vtx (.xm k) a b) (xStepEdges a s)).sum
        ≤ incCount (vtx (.xm k) a b) (xStepEdges a b) :=
          sum_range_le_of_unique (k := b) fun s _ => by
            by_cases hs : s = b
            · exact Or.inr hs
            · left
              simpa [hs] using incCount_xStep_xm k a s a b
      _ ≤ 2 := by simpa using incCount_xStep_xm k a b a b
  | _ =>
    simp only [Nat.le_zero]
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    rw [incCount_flatMap]
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    refine incCount_eq_zero fun e he => ?_
    simp only [xStepEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun h => (by cases (vtx_inj h).1), fun h => (by cases (vtx_inj h).1)⟩

private theorem incCount_vtxBlock (v : ℕ) (t : Tag) (a b : ℕ) :
    incCount (vtx t a b) (vtxBlockEdges v) ≤
      if v = a ∧ b = 0 then
        match t with
        | .z | .x _ => 1
        | .w => 2
        | .u1 | .u2 | .u3 | .v1 | .v2 | .v3 => 3
        | _ => 0
      else 0 := by
  by_cases hv : v = a ∧ b = 0
  · rcases hv with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    cases t with
    | x k => fin_cases k <;> simp [incCount, vtxBlockEdges, vtx_eq_iff]
    | xm k | ea k | eb k | ec k => fin_cases k <;> simp [incCount, vtxBlockEdges, vtx_eq_iff]
    | _ => simp [incCount, vtxBlockEdges, vtx_eq_iff]
  · simp only [hv, ↓reduceIte, Nat.le_zero]
    refine incCount_eq_zero fun e he => ?_
    simp only [vtxBlockEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun h => hv ⟨(vtx_inj h).2.1, (vtx_inj h).2.2.symm⟩,
        fun h => hv ⟨(vtx_inj h).2.1, (vtx_inj h).2.2.symm⟩⟩

private theorem incCount_vtxGadget (n : ℕ) (t : Tag) (a b : ℕ) :
    incCount (vtx t a b) (vtxGadgetEdges n) ≤
      if a < n ∧ b = 0 then
        match t with
        | .z | .x _ => 1
        | .w => 2
        | .u1 | .u2 | .u3 | .v1 | .v2 | .v3 => 3
        | _ => 0
      else 0 := by
  rw [vtxGadgetEdges, incCount_flatMap]
  by_cases ha : a < n ∧ b = 0
  · rcases ha with ⟨han, rfl⟩
    simp only [han, and_self, ↓reduceIte]
    calc ((List.range n).map fun v => incCount (vtx t a 0) (vtxBlockEdges v)).sum
        ≤ incCount (vtx t a 0) (vtxBlockEdges a) :=
          sum_range_le_of_unique (k := a) fun v _ => by
            by_cases hv : v = a
            · exact Or.inr hv
            · left
              simpa [hv] using incCount_vtxBlock v t a 0
      _ ≤ _ := by simpa using incCount_vtxBlock a t a 0
  · simp only [ha, ↓reduceIte, Nat.le_zero]
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    have hv := List.mem_range.mp hv
    have hne : ¬ (v = a ∧ b = 0) := fun ⟨h1, h2⟩ => ha ⟨h1 ▸ hv, h2⟩
    simpa [hne] using incCount_vtxBlock v t a b

private theorem incCount_edgeGad1Block (n s : ℕ) (t : Tag) (a b : ℕ) :
    incCount (vtx t a b) (edgeGad1Block n s) ≤
      if b = 0 then
        match t with
        | .z => if n + 3 * s ≤ a ∧ a < n + 3 * s + 3 then 1 else 0
        | .ea _ => if s = a then 3 else 0
        | .eb _ | .ec _ => if s = a then 2 else 0
        | _ => 0
      else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [↓reduceIte]
    cases t with
    | z =>
      simp only [incCount, edgeGad1Block, List.filter_cons, List.filter_nil, vtx_eq_iff,
        reduceCtorEq, false_and, or_false, and_true, true_and]
      by_cases h0 : n + 3 * s = a
      · simp [h0]
      · by_cases h1 : n + 3 * s + 1 = a
        · have h2 : n + 3 * s + 2 ≠ a := by omega
          have hlt : n + 3 * s ≤ a ∧ a < n + 3 * s + 3 := by omega
          simp [h0, h1, h2, hlt]
        · by_cases h2 : n + 3 * s + 2 = a
          · have hlt : n + 3 * s ≤ a ∧ a < n + 3 * s + 3 := by omega
            simp [h0, h1, h2, hlt]
          · have hlt : ¬ (n + 3 * s ≤ a ∧ a < n + 3 * s + 3) := by omega
            simp [h0, h1, h2, hlt]
    | ea k | eb k | ec k =>
      fin_cases k <;> (by_cases hs : s = a <;> simp [incCount, edgeGad1Block, vtx_eq_iff, hs])
    | x k | xm k =>
      fin_cases k <;> simp [incCount, edgeGad1Block, vtx_eq_iff]
    | _ => simp [incCount, edgeGad1Block, vtx_eq_iff]
  · simp only [hb, ↓reduceIte, Nat.le_zero]
    refine incCount_eq_zero fun e he => ?_
    simp only [edgeGad1Block, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun h => hb (vtx_inj h).2.2.symm, fun h => hb (vtx_inj h).2.2.symm⟩

private theorem incCount_edgeGad1 (n m : ℕ) (t : Tag) (a b : ℕ) :
    incCount (vtx t a b) (edgeGad1Edges n m) ≤
      if b = 0 then
        match t with
        | .z => if n ≤ a then 1 else 0
        | .ea _ => 3
        | .eb _ | .ec _ => 2
        | _ => 0
      else 0 := by
  rw [edgeGad1Edges, incCount_flatMap]
  by_cases hb : b = 0
  · subst hb
    simp only [↓reduceIte]
    cases t with
    | z =>
      by_cases hna : n ≤ a
      · simp only [hna, ↓reduceIte]
        calc ((List.range m).map fun s => incCount (vtx .z a 0) (edgeGad1Block n s)).sum
            ≤ incCount (vtx .z a 0) (edgeGad1Block n ((a - n) / 3)) :=
              sum_range_le_of_unique (k := (a - n) / 3) fun s _ => by
                by_cases hs : s = (a - n) / 3
                · exact Or.inr hs
                · left
                  have h := incCount_edgeGad1Block n s .z a 0
                  have hno : ¬ (n + 3 * s ≤ a ∧ a < n + 3 * s + 3) := by omega
                  simpa [hno] using h
          _ ≤ 1 := by
              have h := incCount_edgeGad1Block n ((a - n) / 3) .z a 0
              dsimp only at h
              split_ifs at h <;> omega
      · simp only [hna, ↓reduceIte, Nat.le_zero]
        refine List.sum_eq_zero fun _ hy => ?_
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
        have h := incCount_edgeGad1Block n s .z a 0
        have hno : ¬ (n + 3 * s ≤ a ∧ a < n + 3 * s + 3) := by omega
        simpa [hno] using h
    | ea k =>
      calc ((List.range m).map fun s => incCount (vtx (.ea k) a 0) (edgeGad1Block n s)).sum
          ≤ incCount (vtx (.ea k) a 0) (edgeGad1Block n a) :=
            sum_range_le_of_unique (k := a) fun s _ => by
              by_cases hs : s = a
              · exact Or.inr hs
              · left
                have h := incCount_edgeGad1Block n s (.ea k) a 0
                simpa [hs] using h
        _ ≤ 3 := by simpa using incCount_edgeGad1Block n a (.ea k) a 0
    | eb k =>
      calc ((List.range m).map fun s => incCount (vtx (.eb k) a 0) (edgeGad1Block n s)).sum
          ≤ incCount (vtx (.eb k) a 0) (edgeGad1Block n a) :=
            sum_range_le_of_unique (k := a) fun s _ => by
              by_cases hs : s = a
              · exact Or.inr hs
              · left
                have h := incCount_edgeGad1Block n s (.eb k) a 0
                simpa [hs] using h
        _ ≤ 2 := by simpa using incCount_edgeGad1Block n a (.eb k) a 0
    | ec k =>
      calc ((List.range m).map fun s => incCount (vtx (.ec k) a 0) (edgeGad1Block n s)).sum
          ≤ incCount (vtx (.ec k) a 0) (edgeGad1Block n a) :=
            sum_range_le_of_unique (k := a) fun s _ => by
              by_cases hs : s = a
              · exact Or.inr hs
              · left
                have h := incCount_edgeGad1Block n s (.ec k) a 0
                simpa [hs] using h
        _ ≤ 2 := by simpa using incCount_edgeGad1Block n a (.ec k) a 0
    | zm | x _ | xm _ | w | u1 | u2 | u3 | v1 | v2 | v3 =>
      simp only [Nat.le_zero]
      refine List.sum_eq_zero fun _ hy => ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
      exact Nat.eq_zero_of_le_zero (incCount_edgeGad1Block n s _ a 0)
  · simp only [hb, ↓reduceIte, Nat.le_zero]
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    simpa [hb] using incCount_edgeGad1Block n s t a b

private theorem incCount_edgeGad2Block {s u v : ℕ} (huv : u ≠ v) (t : Tag) (a b : ℕ) :
    incCount (vtx t a b) (edgeGad2Block s u v) ≤
      match t with
      | .x _ => if s + 1 = b then 1 else 0
      | .eb _ | .ec _ => if s = a ∧ b = 0 then 1 else 0
      | _ => 0 := by
  cases t with
  | x k =>
    fin_cases k <;>
    · simp only [incCount, edgeGad2Block, List.filter_cons, List.filter_nil, vtx_eq_iff,
        reduceCtorEq, false_and, or_false]
      by_cases hb : s + 1 = b
      · subst hb
        by_cases hu : u = a
        · subst hu; simp [huv.symm]
        · by_cases hv : v = a
          · subst hv; simp [hu]
          · simp [hu, hv]
      · simp [hb]
  | eb k | ec k =>
    fin_cases k <;>
      (by_cases hs : s = a <;> by_cases hb : b = 0 <;>
        simp [incCount, edgeGad2Block, vtx_eq_iff, hs, hb, Ne.symm])
  | xm k | ea k =>
    fin_cases k <;> simp [incCount, edgeGad2Block, vtx_eq_iff]
  | _ => simp [incCount, edgeGad2Block, vtx_eq_iff]

private theorem incCount_edgeGad2Aux {es : List (ℕ × ℕ)} (hb : ∀ p ∈ es, p.1 ≠ p.2)
    (t₀ : ℕ) (t : Tag) (a b : ℕ) :
    incCount (vtx t a b) (edgeGad2Aux t₀ es) ≤
      match t with
      | .x _ => if t₀ + 1 ≤ b then 1 else 0
      | .eb _ | .ec _ => if t₀ ≤ a ∧ b = 0 then 1 else 0
      | _ => 0 := by
  induction es generalizing t₀ with
  | nil =>
    simp only [edgeGad2Aux, incCount, List.filter_nil, List.length_nil]
    cases t <;> simp
  | cons p es ih =>
    rcases p with ⟨u, v⟩
    have huv : u ≠ v := hb (u, v) (by simp)
    have ih' := ih (fun q hq => hb q (List.mem_cons_of_mem _ hq)) (t₀ + 1)
    rw [edgeGad2Aux, incCount_append]
    have h1 := incCount_edgeGad2Block huv t a b (s := t₀)
    cases t with
    | x k =>
      dsimp only at h1 ih' ⊢
      split_ifs at h1 ih' ⊢ <;> omega
    | eb k | ec k =>
      dsimp only at h1 ih' ⊢
      split_ifs at h1 ih' ⊢ <;> omega
    | _ =>
      dsimp only at h1 ih' ⊢
      omega

open Classical in
private theorem degree_le_three_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) (w : Fin (targetN n es.length)) :
    (edgeGraph (targetN n es.length) (targetEdges n es)).degree w ≤ 3 := by
  refine (degree_edgeGraph_le_incCount _ _ w).trans ?_
  by_cases hv : ∃ t a b, w.1 = vtx t a b
  · obtain ⟨t, a, b, hw⟩ := hv
    rw [hw, targetEdges, incCount_append, incCount_append, incCount_append, incCount_append]
    have h1 := incCount_zChain (n + 3 * es.length) t a b
    have h2 := incCount_xChain n es.length t a b
    have h3 := incCount_vtxGadget n t a b
    have h4 := incCount_edgeGad1 n es.length t a b
    have h5 := incCount_edgeGad2Aux (fun p hp => (hb p hp).2.2) 0 t a b
    change incCount (vtx t a b) (zChainEdges (n + 3 * es.length)) +
      incCount (vtx t a b) (xChainEdges n es.length) +
      incCount (vtx t a b) (vtxGadgetEdges n) +
      incCount (vtx t a b) (edgeGad1Edges n es.length) +
      incCount (vtx t a b) (edgeGad2Aux 0 es) ≤ 3
    cases t <;> simp only [reduceCtorEq, or_self, false_and, true_or, or_true, true_and,
      ↓reduceIte] at h1 h2 h3 h4 h5 <;> split_ifs at h1 h2 h3 h4 h5 <;> omega
  · have h0 : incCount w.1 (targetEdges n es) = 0 := by
      refine incCount_eq_zero fun e he => ?_
      have hlt : EdgeTagLt e := by
        simp only [targetEdges, List.mem_append] at he
        rcases he with (((he | he) | he) | he) | he
        · exact (zChain_bounds he).2.2.1
        · exact (xChain_bounds he).2.2.1
        · exact (vtxGadget_bounds (m := es.length) he).2.2.1
        · exact (edgeGad1_bounds he).2.2.1
        · exact (edgeGad2_bounds hb he).2.2.1
      rcases hlt with ⟨t₁, a₁, b₁, t₂, a₂, b₂, rfl, -⟩
      exact ⟨fun h => hv ⟨t₁, a₁, b₁, h.symm⟩, fun h => hv ⟨t₂, a₂, b₂, h.symm⟩⟩
    omega

theorem wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    WellFormed (targetInstance n es) :=
  ⟨maxCut_wellFormed_target hb, degree_le_three_target hb,
    by change 0 < targetK n es.length; unfold targetK; omega⟩

-- Cut equivalence with 3-colorability

private def isCut (S : Finset ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ S) != decide (e.2 ∈ S)

private def cutCount (S : Finset ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  (E.filter (isCut S)).length

private theorem isCut_iff (S : Finset ℕ) (e : ℕ × ℕ) :
    isCut S e = true ↔ (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) := by
  by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [isCut, h1, h2]

private theorem cutCount_cons (S : Finset ℕ) (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    cutCount S (e :: es) = (if isCut S e then 1 else 0) + cutCount S es := by
  simp only [cutCount, List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private theorem cutCount_nil (S : Finset ℕ) : cutCount S [] = 0 := rfl

private theorem cutCount_append (S : Finset ℕ) (E₁ E₂ : List (ℕ × ℕ)) :
    cutCount S (E₁ ++ E₂) = cutCount S E₁ + cutCount S E₂ := by
  simp [cutCount, List.filter_append]

private theorem cutCount_flatMap {α : Type} (S : Finset ℕ) (l : List α) (f : α → List (ℕ × ℕ)) :
    cutCount S (l.flatMap f) = (l.map fun x => cutCount S (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [cutCount_append, ih]

private theorem cutCount_twoPath_le (S : Finset ℕ) (a b m : ℕ) :
    cutCount S [(a, m), (b, m)] ≤ 2 :=
  List.length_filter_le _ _

private theorem cutCount_twoPath_eq_two (S : Finset ℕ) (a b m : ℕ) :
    cutCount S [(a, m), (b, m)] = 2 ↔ (a ∈ S ↔ b ∈ S) ∧ (m ∈ S ↔ a ∉ S) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hm : m ∈ S <;>
    simp [cutCount, isCut, ha, hb, hm]

private theorem cutCount_tri_le (S : Finset ℕ) (a b c : ℕ) :
    cutCount S [(a, b), (b, c), (a, c)] ≤ 2 := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    simp [cutCount, isCut, ha, hb, hc]

private theorem cutCount_tri_eq_two (S : Finset ℕ) (a b c : ℕ) :
    cutCount S [(a, b), (b, c), (a, c)] = 2 ↔
      ¬ ((a ∈ S ↔ b ∈ S) ∧ (b ∈ S ↔ c ∈ S)) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    simp [cutCount, isCut, ha, hb, hc]

private theorem cutCount_vtxBlock_le (S : Finset ℕ) (v : ℕ) :
    cutCount S (vtxBlockEdges v) ≤ 10 := by
  have h : vtxBlockEdges v =
      [(vtx .z v 0, vtx .w v 0), (vtx .w v 0, vtx .u1 v 0), (vtx (.x 0) v 0, vtx .u2 v 0),
       (vtx .u3 v 0, vtx .v1 v 0), (vtx (.x 1) v 0, vtx .v2 v 0), (vtx (.x 2) v 0, vtx .v3 v 0)] ++
      [(vtx .u1 v 0, vtx .u2 v 0), (vtx .u2 v 0, vtx .u3 v 0), (vtx .u1 v 0, vtx .u3 v 0)] ++
      [(vtx .v1 v 0, vtx .v2 v 0), (vtx .v2 v 0, vtx .v3 v 0), (vtx .v1 v 0, vtx .v3 v 0)] := rfl
  rw [h, cutCount_append, cutCount_append]
  have h1 : cutCount S
      [(vtx .z v 0, vtx .w v 0), (vtx .w v 0, vtx .u1 v 0), (vtx (.x 0) v 0, vtx .u2 v 0),
       (vtx .u3 v 0, vtx .v1 v 0), (vtx (.x 1) v 0, vtx .v2 v 0), (vtx (.x 2) v 0, vtx .v3 v 0)] ≤
      6 := List.length_filter_le _ _
  have h2 := cutCount_tri_le S (vtx .u1 v 0) (vtx .u2 v 0) (vtx .u3 v 0)
  have h3 := cutCount_tri_le S (vtx .v1 v 0) (vtx .v2 v 0) (vtx .v3 v 0)
  omega

private theorem cutCount_vtxBlock_eq_ten {S : Finset ℕ} {v : ℕ}
    (h : cutCount S (vtxBlockEdges v) = 10) :
    ∃ k : Fin 3, vtx (.x k) v 0 ∈ S ↔ vtx .z v 0 ∈ S := by
  have hsp : vtxBlockEdges v =
      [(vtx .z v 0, vtx .w v 0), (vtx .w v 0, vtx .u1 v 0), (vtx (.x 0) v 0, vtx .u2 v 0),
       (vtx .u3 v 0, vtx .v1 v 0), (vtx (.x 1) v 0, vtx .v2 v 0), (vtx (.x 2) v 0, vtx .v3 v 0)] ++
      [(vtx .u1 v 0, vtx .u2 v 0), (vtx .u2 v 0, vtx .u3 v 0), (vtx .u1 v 0, vtx .u3 v 0)] ++
      [(vtx .v1 v 0, vtx .v2 v 0), (vtx .v2 v 0, vtx .v3 v 0), (vtx .v1 v 0, vtx .v3 v 0)] := rfl
  rw [hsp, cutCount_append, cutCount_append] at h
  have h1 : cutCount S
      [(vtx .z v 0, vtx .w v 0), (vtx .w v 0, vtx .u1 v 0), (vtx (.x 0) v 0, vtx .u2 v 0),
       (vtx .u3 v 0, vtx .v1 v 0), (vtx (.x 1) v 0, vtx .v2 v 0), (vtx (.x 2) v 0, vtx .v3 v 0)] ≤
      6 := List.length_filter_le _ _
  have h2 := cutCount_tri_le S (vtx .u1 v 0) (vtx .u2 v 0) (vtx .u3 v 0)
  have h3 := cutCount_tri_le S (vtx .v1 v 0) (vtx .v2 v 0) (vtx .v3 v 0)
  have heq1 : cutCount S
      [(vtx .z v 0, vtx .w v 0), (vtx .w v 0, vtx .u1 v 0), (vtx (.x 0) v 0, vtx .u2 v 0),
       (vtx .u3 v 0, vtx .v1 v 0), (vtx (.x 1) v 0, vtx .v2 v 0), (vtx (.x 2) v 0, vtx .v3 v 0)] =
      6 := by omega
  have heq2 : cutCount S [(vtx .u1 v 0, vtx .u2 v 0), (vtx .u2 v 0, vtx .u3 v 0),
      (vtx .u1 v 0, vtx .u3 v 0)] = 2 := by omega
  have heq3 : cutCount S [(vtx .v1 v 0, vtx .v2 v 0), (vtx .v2 v 0, vtx .v3 v 0),
      (vtx .v1 v 0, vtx .v3 v 0)] = 2 := by omega
  have hall : ∀ e ∈ [(vtx .z v 0, vtx .w v 0), (vtx .w v 0, vtx .u1 v 0),
      (vtx (.x 0) v 0, vtx .u2 v 0), (vtx .u3 v 0, vtx .v1 v 0),
      (vtx (.x 1) v 0, vtx .v2 v 0), (vtx (.x 2) v 0, vtx .v3 v 0)], isCut S e = true := by
    have hfl := List.length_filter_eq_length_iff.mp heq1
    intro e he; exact hfl e he
  have hzw := (isCut_iff S _).mp (hall (vtx .z v 0, vtx .w v 0) (by simp))
  have hwu1 := (isCut_iff S _).mp (hall (vtx .w v 0, vtx .u1 v 0) (by simp))
  have hx0u2 := (isCut_iff S _).mp (hall (vtx (.x 0) v 0, vtx .u2 v 0) (by simp))
  have hu3v1 := (isCut_iff S _).mp (hall (vtx .u3 v 0, vtx .v1 v 0) (by simp))
  have hx1v2 := (isCut_iff S _).mp (hall (vtx (.x 1) v 0, vtx .v2 v 0) (by simp))
  have hx2v3 := (isCut_iff S _).mp (hall (vtx (.x 2) v 0, vtx .v3 v 0) (by simp))
  have ht1 := (cutCount_tri_eq_two S _ _ _).mp heq2
  have ht2 := (cutCount_tri_eq_two S _ _ _).mp heq3
  by_contra hno
  have h0 : ¬ (vtx (.x 0) v 0 ∈ S ↔ vtx .z v 0 ∈ S) := fun hx => hno ⟨0, hx⟩
  have h1' : ¬ (vtx (.x 1) v 0 ∈ S ↔ vtx .z v 0 ∈ S) := fun hx => hno ⟨1, hx⟩
  have h2' : ¬ (vtx (.x 2) v 0 ∈ S ↔ vtx .z v 0 ∈ S) := fun hx => hno ⟨2, hx⟩
  have hu1 : vtx .u1 v 0 ∈ S ↔ vtx .z v 0 ∈ S := by
    rcases hzw with ⟨hz, hnw⟩ | ⟨hnz, hw⟩
    · rcases hwu1 with ⟨hw', _⟩ | ⟨_, hu1'⟩
      · exact absurd hw' hnw
      · exact ⟨fun _ => hz, fun _ => hu1'⟩
    · rcases hwu1 with ⟨_, hnu1⟩ | ⟨hnw', _⟩
      · exact ⟨fun h => absurd h hnu1, fun h => absurd h hnz⟩
      · exact absurd hw hnw'
  have iff_of_ne_cut : ∀ {a b : ℕ},
      ¬ (a ∈ S ↔ vtx .z v 0 ∈ S) → ((a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)) →
      (b ∈ S ↔ vtx .z v 0 ∈ S) := by
    intro a b hne hcut
    by_cases hz : vtx .z v 0 ∈ S
    · have ha : a ∉ S := fun h => hne ⟨fun _ => hz, fun _ => h⟩
      rcases hcut with ⟨h, _⟩ | ⟨_, hb⟩
      · exact absurd h ha
      · exact ⟨fun _ => hz, fun _ => hb⟩
    · have ha : a ∈ S := by_contra fun h => hne ⟨fun h' => absurd h' h, fun h' => absurd h' hz⟩
      rcases hcut with ⟨_, hnb⟩ | ⟨hna, _⟩
      · exact ⟨fun h => absurd h hnb, fun h => absurd h hz⟩
      · exact absurd ha hna
  have hu2 : vtx .u2 v 0 ∈ S ↔ vtx .z v 0 ∈ S := iff_of_ne_cut h0 hx0u2
  have hv2 : vtx .v2 v 0 ∈ S ↔ vtx .z v 0 ∈ S := iff_of_ne_cut h1' hx1v2
  have hv3 : vtx .v3 v 0 ∈ S ↔ vtx .z v 0 ∈ S := iff_of_ne_cut h2' hx2v3
  have hu3 : ¬ (vtx .u3 v 0 ∈ S ↔ vtx .z v 0 ∈ S) :=
    fun h => ht1 ⟨hu1.trans hu2.symm, hu2.trans h.symm⟩
  have hv1 : vtx .v1 v 0 ∈ S ↔ vtx .z v 0 ∈ S := iff_of_ne_cut hu3 hu3v1
  exact ht2 ⟨hv1.trans hv2.symm, hv2.trans hv3.symm⟩

private theorem cutCount_edgeGad1Block_le (S : Finset ℕ) (n t : ℕ) :
    cutCount S (edgeGad1Block n t) ≤ 9 := by
  have h : edgeGad1Block n t =
      [(vtx .z (n + 3 * t) 0, vtx (.ea 0) t 0)] ++
      [(vtx (.ea 0) t 0, vtx (.eb 0) t 0), (vtx (.eb 0) t 0, vtx (.ec 0) t 0),
       (vtx (.ea 0) t 0, vtx (.ec 0) t 0)] ++
      [(vtx .z (n + 3 * t + 1) 0, vtx (.ea 1) t 0)] ++
      [(vtx (.ea 1) t 0, vtx (.eb 1) t 0), (vtx (.eb 1) t 0, vtx (.ec 1) t 0),
       (vtx (.ea 1) t 0, vtx (.ec 1) t 0)] ++
      [(vtx .z (n + 3 * t + 2) 0, vtx (.ea 2) t 0)] ++
      [(vtx (.ea 2) t 0, vtx (.eb 2) t 0), (vtx (.eb 2) t 0, vtx (.ec 2) t 0),
       (vtx (.ea 2) t 0, vtx (.ec 2) t 0)] := rfl
  rw [h, cutCount_append, cutCount_append, cutCount_append, cutCount_append, cutCount_append]
  have ha0 : cutCount S [(vtx .z (n + 3 * t) 0, vtx (.ea 0) t 0)] ≤ 1 := List.length_filter_le _ _
  have ha1 : cutCount S [(vtx .z (n + 3 * t + 1) 0, vtx (.ea 1) t 0)] ≤ 1 :=
    List.length_filter_le _ _
  have ha2 : cutCount S [(vtx .z (n + 3 * t + 2) 0, vtx (.ea 2) t 0)] ≤ 1 :=
    List.length_filter_le _ _
  have ht0 := cutCount_tri_le S (vtx (.ea 0) t 0) (vtx (.eb 0) t 0) (vtx (.ec 0) t 0)
  have ht1 := cutCount_tri_le S (vtx (.ea 1) t 0) (vtx (.eb 1) t 0) (vtx (.ec 1) t 0)
  have ht2 := cutCount_tri_le S (vtx (.ea 2) t 0) (vtx (.eb 2) t 0) (vtx (.ec 2) t 0)
  omega

private theorem cutCount_edgeGad1Block_eq_nine {S : Finset ℕ} {n t : ℕ}
    (h : cutCount S (edgeGad1Block n t) = 9) (k : Fin 3) :
    (vtx .z (n + 3 * t + k.1) 0 ∈ S ↔ vtx (.ea k) t 0 ∉ S) ∧
    ¬ ((vtx (.ea k) t 0 ∈ S ↔ vtx (.eb k) t 0 ∈ S) ∧
       (vtx (.eb k) t 0 ∈ S ↔ vtx (.ec k) t 0 ∈ S)) := by
  have hsp : edgeGad1Block n t =
      [(vtx .z (n + 3 * t) 0, vtx (.ea 0) t 0)] ++
      [(vtx (.ea 0) t 0, vtx (.eb 0) t 0), (vtx (.eb 0) t 0, vtx (.ec 0) t 0),
       (vtx (.ea 0) t 0, vtx (.ec 0) t 0)] ++
      [(vtx .z (n + 3 * t + 1) 0, vtx (.ea 1) t 0)] ++
      [(vtx (.ea 1) t 0, vtx (.eb 1) t 0), (vtx (.eb 1) t 0, vtx (.ec 1) t 0),
       (vtx (.ea 1) t 0, vtx (.ec 1) t 0)] ++
      [(vtx .z (n + 3 * t + 2) 0, vtx (.ea 2) t 0)] ++
      [(vtx (.ea 2) t 0, vtx (.eb 2) t 0), (vtx (.eb 2) t 0, vtx (.ec 2) t 0),
       (vtx (.ea 2) t 0, vtx (.ec 2) t 0)] := rfl
  rw [hsp, cutCount_append, cutCount_append, cutCount_append, cutCount_append, cutCount_append] at h
  have ha0 : cutCount S [(vtx .z (n + 3 * t) 0, vtx (.ea 0) t 0)] ≤ 1 := List.length_filter_le _ _
  have ha1 : cutCount S [(vtx .z (n + 3 * t + 1) 0, vtx (.ea 1) t 0)] ≤ 1 :=
    List.length_filter_le _ _
  have ha2 : cutCount S [(vtx .z (n + 3 * t + 2) 0, vtx (.ea 2) t 0)] ≤ 1 :=
    List.length_filter_le _ _
  have ht0 := cutCount_tri_le S (vtx (.ea 0) t 0) (vtx (.eb 0) t 0) (vtx (.ec 0) t 0)
  have ht1 := cutCount_tri_le S (vtx (.ea 1) t 0) (vtx (.eb 1) t 0) (vtx (.ec 1) t 0)
  have ht2 := cutCount_tri_le S (vtx (.ea 2) t 0) (vtx (.eb 2) t 0) (vtx (.ec 2) t 0)
  have one_cut : ∀ a b, cutCount S [(a, b)] = 1 → (a ∈ S ↔ b ∉ S) := fun a b hc => by
    by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> simp [cutCount, isCut, h1, h2] at hc ⊢
  have he0 : cutCount S [(vtx .z (n + 3 * t) 0, vtx (.ea 0) t 0)] = 1 := by omega
  have he1 : cutCount S [(vtx .z (n + 3 * t + 1) 0, vtx (.ea 1) t 0)] = 1 := by omega
  have he2 : cutCount S [(vtx .z (n + 3 * t + 2) 0, vtx (.ea 2) t 0)] = 1 := by omega
  have hte0 : cutCount S [(vtx (.ea 0) t 0, vtx (.eb 0) t 0), (vtx (.eb 0) t 0, vtx (.ec 0) t 0),
      (vtx (.ea 0) t 0, vtx (.ec 0) t 0)] = 2 := by omega
  have hte1 : cutCount S [(vtx (.ea 1) t 0, vtx (.eb 1) t 0), (vtx (.eb 1) t 0, vtx (.ec 1) t 0),
      (vtx (.ea 1) t 0, vtx (.ec 1) t 0)] = 2 := by omega
  have hte2 : cutCount S [(vtx (.ea 2) t 0, vtx (.eb 2) t 0), (vtx (.eb 2) t 0, vtx (.ec 2) t 0),
      (vtx (.ea 2) t 0, vtx (.ec 2) t 0)] = 2 := by omega
  fin_cases k
  · exact ⟨by simpa using one_cut _ _ he0, (cutCount_tri_eq_two S _ _ _).mp hte0⟩
  · exact ⟨by simpa using one_cut _ _ he1, (cutCount_tri_eq_two S _ _ _).mp hte1⟩
  · exact ⟨by simpa using one_cut _ _ he2, (cutCount_tri_eq_two S _ _ _).mp hte2⟩

private theorem sum_eq_of_le {α : Type} {l : List α} {f g : α → ℕ}
    (hle : ∀ x ∈ l, f x ≤ g x) (hsum : (l.map g).sum ≤ (l.map f).sum) :
    ∀ x ∈ l, f x = g x := fun x hx => by
  by_contra hne
  exact absurd hsum (not_le.mpr (List.sum_lt_sum f g hle ⟨x, hx, lt_of_le_of_ne (hle x hx) hne⟩))

private theorem cutCount_zChain_le (S : Finset ℕ) (R : ℕ) :
    cutCount S (zChainEdges R) ≤ 2 * R := by
  rw [zChainEdges, cutCount_flatMap]
  calc ((List.range R).map fun s => cutCount S (zStepEdges s)).sum
      ≤ ((List.range R).map fun _ => 2).sum := by
        induction R with
        | zero => simp
        | succ R ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
          have h := cutCount_twoPath_le S (vtx .z R 0) (vtx .z (R + 1) 0) (vtx .zm R 0)
          simp only [List.map_singleton, List.sum_singleton]
          exact Nat.add_le_add ih h
    _ = 2 * R := by simp [Nat.mul_comm]

private theorem cutCount_xStep_le (S : Finset ℕ) (v s : ℕ) :
    cutCount S (xStepEdges v s) ≤ 6 :=
  List.length_filter_le _ _

private theorem cutCount_xChain_le (S : Finset ℕ) (n m : ℕ) :
    cutCount S (xChainEdges n m) ≤ 6 * n * m := by
  rw [xChainEdges, cutCount_flatMap]
  have hinner (v : ℕ) : cutCount S ((List.range m).flatMap fun s => xStepEdges v s) ≤ 6 * m := by
    rw [cutCount_flatMap]
    calc ((List.range m).map fun s => cutCount S (xStepEdges v s)).sum
        ≤ ((List.range m).map fun _ => 6).sum := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
            exact Nat.add_le_add ih (by simpa using cutCount_xStep_le S v m)
      _ = 6 * m := by simp [Nat.mul_comm]
  calc ((List.range n).map fun v =>
        cutCount S ((List.range m).flatMap fun s => xStepEdges v s)).sum
      ≤ ((List.range n).map fun _ => 6 * m).sum := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
          exact Nat.add_le_add ih (by simpa using hinner n)
    _ = 6 * n * m := by simp; ring

private theorem cutCount_vtxGadget_le (S : Finset ℕ) (n : ℕ) :
    cutCount S (vtxGadgetEdges n) ≤ 10 * n := by
  rw [vtxGadgetEdges, cutCount_flatMap]
  calc ((List.range n).map fun v => cutCount S (vtxBlockEdges v)).sum
      ≤ ((List.range n).map fun _ => 10).sum := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
          exact Nat.add_le_add ih (by simpa using cutCount_vtxBlock_le S n)
    _ = 10 * n := by simp [Nat.mul_comm]

private theorem cutCount_edgeGad1_le (S : Finset ℕ) (n m : ℕ) :
    cutCount S (edgeGad1Edges n m) ≤ 9 * m := by
  rw [edgeGad1Edges, cutCount_flatMap]
  calc ((List.range m).map fun t => cutCount S (edgeGad1Block n t)).sum
      ≤ ((List.range m).map fun _ => 9).sum := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
          exact Nat.add_le_add ih (by simpa using cutCount_edgeGad1Block_le S n m)
    _ = 9 * m := by simp [Nat.mul_comm]

private theorem cutCount_edgeGad2Aux_le (S : Finset ℕ) (t₀ : ℕ) (es : List (ℕ × ℕ)) :
    cutCount S (edgeGad2Aux t₀ es) ≤ 6 * es.length := by
  induction es generalizing t₀ with
  | nil => simp [edgeGad2Aux, cutCount]
  | cons p es ih =>
    rcases p with ⟨u, v⟩
    rw [edgeGad2Aux, cutCount_append, List.length_cons]
    have h1 : cutCount S (edgeGad2Block t₀ u v) ≤ 6 := List.length_filter_le _ _
    have h2 := ih (t₀ + 1)
    omega

private theorem edgeGad2Aux_all_cut {S : Finset ℕ} {t₀ : ℕ} {es : List (ℕ × ℕ)}
    (h : cutCount S (edgeGad2Aux t₀ es) = 6 * es.length) :
    ∀ (j : ℕ) (hj : j < es.length) (k : Fin 3),
      (vtx (.x k) (es[j]).1 (t₀ + j + 1) ∈ S ↔ vtx (.eb k) (t₀ + j) 0 ∉ S) ∧
      (vtx (.x k) (es[j]).2 (t₀ + j + 1) ∈ S ↔ vtx (.ec k) (t₀ + j) 0 ∉ S) := by
  induction es generalizing t₀ with
  | nil => intro j hj; simp at hj
  | cons p es ih =>
    rcases p with ⟨u, v⟩
    rw [edgeGad2Aux, cutCount_append, List.length_cons] at h
    have h1 : cutCount S (edgeGad2Block t₀ u v) ≤ 6 := List.length_filter_le _ _
    have h2 := cutCount_edgeGad2Aux_le S (t₀ + 1) es
    have heq1 : cutCount S (edgeGad2Block t₀ u v) = 6 := by omega
    have heq2 : cutCount S (edgeGad2Aux (t₀ + 1) es) = 6 * es.length := by omega
    intro j hj k
    cases j with
    | zero =>
      have hall := List.length_filter_eq_length_iff.mp heq1
      have one_cut : ∀ e ∈ edgeGad2Block t₀ u v, (e.1 ∈ S ↔ e.2 ∉ S) := fun e he => by
        have hc := (isCut_iff S e).mp (hall e he)
        tauto
      fin_cases k
      · exact ⟨by simpa using (one_cut (vtx (.x 0) u (t₀ + 1), vtx (.eb 0) t₀ 0)
            (by simp [edgeGad2Block])),
          by simpa using (one_cut (vtx (.x 0) v (t₀ + 1), vtx (.ec 0) t₀ 0)
            (by simp [edgeGad2Block]))⟩
      · exact ⟨by simpa using (one_cut (vtx (.x 1) u (t₀ + 1), vtx (.eb 1) t₀ 0)
            (by simp [edgeGad2Block])),
          by simpa using (one_cut (vtx (.x 1) v (t₀ + 1), vtx (.ec 1) t₀ 0)
            (by simp [edgeGad2Block]))⟩
      · exact ⟨by simpa using (one_cut (vtx (.x 2) u (t₀ + 1), vtx (.eb 2) t₀ 0)
            (by simp [edgeGad2Block])),
          by simpa using (one_cut (vtx (.x 2) v (t₀ + 1), vtx (.ec 2) t₀ 0)
            (by simp [edgeGad2Block]))⟩
    | succ j' =>
      have hrec := ih heq2 j' (Nat.lt_of_succ_lt_succ hj) k
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hrec

private theorem zChain_all_same {S : Finset ℕ} {R : ℕ}
    (h : cutCount S (zChainEdges R) = 2 * R) :
    ∀ s ≤ R, vtx .z s 0 ∈ S ↔ vtx .z 0 0 ∈ S := by
  have hall : ∀ s ∈ List.range R, cutCount S (zStepEdges s) = 2 := by
    apply sum_eq_of_le (g := fun _ => 2)
    · intro s _; exact cutCount_twoPath_le S _ _ _
    · rw [zChainEdges, cutCount_flatMap] at h
      simp [h, Nat.mul_comm]
  intro s hs
  induction s with
  | zero => rfl
  | succ s ih =>
    have hstep := (cutCount_twoPath_eq_two S _ _ _).mp (hall s (List.mem_range.mpr (by omega)))
    exact hstep.1.symm.trans (ih (by omega))

private theorem xChain_all_same {S : Finset ℕ} {n m : ℕ}
    (h : cutCount S (xChainEdges n m) = 6 * n * m) :
    ∀ v < n, ∀ k : Fin 3, ∀ s ≤ m, vtx (.x k) v s ∈ S ↔ vtx (.x k) v 0 ∈ S := by
  have hinner_le (v : ℕ) :
      cutCount S ((List.range m).flatMap fun s => xStepEdges v s) ≤ 6 * m := by
    rw [cutCount_flatMap]
    calc ((List.range m).map fun s => cutCount S (xStepEdges v s)).sum
        ≤ ((List.range m).map fun _ => 6).sum :=
          List.sum_le_sum fun s _ => cutCount_xStep_le S v s
      _ = 6 * m := by simp [Nat.mul_comm]
  have houter : ∀ v ∈ List.range n,
      cutCount S ((List.range m).flatMap fun s => xStepEdges v s) = 6 * m := by
    apply sum_eq_of_le (g := fun _ => 6 * m)
    · intro v _; exact hinner_le v
    · rw [xChainEdges, cutCount_flatMap] at h
      simp [h]; ring_nf; exact le_rfl
  intro v hv k s hs
  have hsteps : ∀ s' ∈ List.range m, cutCount S (xStepEdges v s') = 6 := by
    apply sum_eq_of_le (g := fun _ => 6)
    · intro s' _; exact cutCount_xStep_le S v s'
    · have hv' := houter v (List.mem_range.mpr hv)
      rw [cutCount_flatMap] at hv'
      simp [hv', Nat.mul_comm]
  induction s with
  | zero => rfl
  | succ s ih =>
    have hstep := List.length_filter_eq_length_iff.mp (hsteps s (List.mem_range.mpr (by omega)))
    have ha : isCut S (vtx (.x k) v s, vtx (.xm k) v s) = true := by
      fin_cases k <;> exact hstep _ (by simp [xStepEdges])
    have hb : isCut S (vtx (.x k) v (s + 1), vtx (.xm k) v s) = true := by
      fin_cases k <;> exact hstep _ (by simp [xStepEdges])
    have ha' := (isCut_iff S _).mp ha
    have hb' := (isCut_iff S _).mp hb
    have hsame : vtx (.x k) v (s + 1) ∈ S ↔ vtx (.x k) v s ∈ S := by tauto
    exact hsame.trans (ih (by omega))

private theorem colProper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2)
    (hf : SimpleMaxCutDegreeThreeFeasible (targetInstance n es)) :
    ∃ c : ℕ → Fin 3, ColProper c es := by
  classical
  rcases hf with ⟨S, _, cut, hsub, hlen, hcut⟩
  have hcf : cut.length ≤ cutCount S (targetEdges n es) := by
    have h1 : cut.filter (isCut S) = cut :=
      List.filter_eq_self.mpr fun e he => (isCut_iff S e).mpr (hcut e he)
    calc cut.length = (cut.filter (isCut S)).length := by rw [h1]
      _ ≤ ((targetEdges n es).filter (isCut S)).length := (hsub.filter (isCut S)).length_le
  have hge : targetK n es.length ≤ cutCount S (targetEdges n es) := hlen.trans hcf
  rw [targetEdges, cutCount_append, cutCount_append, cutCount_append, cutCount_append] at hge
  have hz_le := cutCount_zChain_le S (n + 3 * es.length)
  have hx_le := cutCount_xChain_le S n es.length
  have hv_le := cutCount_vtxGadget_le S n
  have he1_le := cutCount_edgeGad1_le S n es.length
  have he2_le : cutCount S (edgeGad2Edges es) ≤ 6 * es.length := cutCount_edgeGad2Aux_le S 0 es
  unfold targetK at hge
  have hz_eq : cutCount S (zChainEdges (n + 3 * es.length)) = 2 * (n + 3 * es.length) := by omega
  have hx_eq : cutCount S (xChainEdges n es.length) = 6 * n * es.length := by omega
  have hv_eq : cutCount S (vtxGadgetEdges n) = 10 * n := by omega
  have he1_eq : cutCount S (edgeGad1Edges n es.length) = 9 * es.length := by omega
  have he2_eq : cutCount S (edgeGad2Edges es) = 6 * es.length := by omega
  have hz_same := zChain_all_same hz_eq
  have hx_same := xChain_all_same hx_eq
  have hv_all : ∀ v ∈ List.range n, cutCount S (vtxBlockEdges v) = 10 := by
    apply sum_eq_of_le (g := fun _ => 10)
    · intro v _; exact cutCount_vtxBlock_le S v
    · rw [vtxGadgetEdges, cutCount_flatMap] at hv_eq
      simp [hv_eq, Nat.mul_comm]
  have he1_all : ∀ t ∈ List.range es.length, cutCount S (edgeGad1Block n t) = 9 := by
    apply sum_eq_of_le (g := fun _ => 9)
    · intro t _; exact cutCount_edgeGad1Block_le S n t
    · rw [edgeGad1Edges, cutCount_flatMap] at he1_eq
      simp [he1_eq, Nat.mul_comm]
  have he2_all := edgeGad2Aux_all_cut he2_eq
  let c : ℕ → Fin 3 := fun v =>
    if vtx (.x 0) v 0 ∈ S ↔ vtx .z 0 0 ∈ S then 0
    else if vtx (.x 1) v 0 ∈ S ↔ vtx .z 0 0 ∈ S then 1
    else 2
  have hc_match : ∀ v < n, vtx (.x (c v)) v 0 ∈ S ↔ vtx .z 0 0 ∈ S := by
    intro v hv
    obtain ⟨k, hk⟩ := cutCount_vtxBlock_eq_ten (hv_all v (List.mem_range.mpr hv))
    have hzk : vtx (.x k) v 0 ∈ S ↔ vtx .z 0 0 ∈ S := hk.trans (hz_same v (by omega))
    dsimp only [c]
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · fin_cases k
      · exact absurd hzk h0
      · exact absurd hzk h1
      · exact hzk
  refine ⟨c, fun e he => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨hu, hv, -⟩ := hb es[j] (List.getElem_mem hj)
  intro heq
  set k := c (es[j]).1
  have hku : vtx (.x k) (es[j]).1 0 ∈ S ↔ vtx .z 0 0 ∈ S := hc_match _ hu
  have hkv : vtx (.x k) (es[j]).2 0 ∈ S ↔ vtx .z 0 0 ∈ S := heq ▸ hc_match _ hv
  have hku' : vtx (.x k) (es[j]).1 (j + 1) ∈ S ↔ vtx .z 0 0 ∈ S :=
    (hx_same _ hu k (j + 1) (by omega)).trans hku
  have hkv' : vtx (.x k) (es[j]).2 (j + 1) ∈ S ↔ vtx .z 0 0 ∈ S :=
    (hx_same _ hv k (j + 1) (by omega)).trans hkv
  have hzj : vtx .z (n + 3 * j + k.1) 0 ∈ S ↔ vtx .z 0 0 ∈ S :=
    hz_same (n + 3 * j + k.1) (by have := k.2; omega)
  obtain ⟨hza, htri⟩ := cutCount_edgeGad1Block_eq_nine (he1_all j (List.mem_range.mpr hj)) k
  obtain ⟨hub, hvc⟩ := he2_all j hj k
  simp only [Nat.zero_add] at hub hvc
  have ha : vtx (.ea k) j 0 ∈ S ↔ vtx .z 0 0 ∉ S := by
    constructor
    · intro h h'; exact (hza.mp (hzj.mpr h')) h
    · intro h; by_contra hna; exact h (hzj.mp (hza.mpr hna))
  have hb' : vtx (.eb k) j 0 ∈ S ↔ vtx .z 0 0 ∉ S := by
    constructor
    · intro h h'; exact (hub.mp (hku'.mpr h')) h
    · intro h; by_contra hnb; exact h (hku'.mp (hub.mpr hnb))
  have hc' : vtx (.ec k) j 0 ∈ S ↔ vtx .z 0 0 ∉ S := by
    constructor
    · intro h h'; exact (hvc.mp (hkv'.mpr h')) h
    · intro h; by_contra hnc; exact h (hkv'.mp (hvc.mpr hnc))
  exact htri ⟨ha.trans hb'.symm, hb'.trans hc'.symm⟩

private def inCut (es : List (ℕ × ℕ)) (c : ℕ → Fin 3) : Tag → ℕ → ℕ → Bool
  | .z, _, _ => false
  | .zm, _, _ => true
  | .x k, v, _ => c v != k
  | .xm k, v, _ => c v == k
  | .w, _, _ => true
  | .u1, _, _ => false
  | .u2, v, _ => c v == 0
  | .u3, v, _ => c v != 0
  | .v1, v, _ => c v == 0
  | .v2, v, _ => c v == 1
  | .v3, v, _ => c v == 2
  | .ea _, _, _ => true
  | .eb k, t, _ => c (es.getD t (0, 0)).1 == k
  | .ec k, t, _ => c (es.getD t (0, 0)).2 == k

open Classical in
private noncomputable def cutSet (n : ℕ) (es : List (ℕ × ℕ)) (c : ℕ → Fin 3) : Finset ℕ :=
  (Finset.range (targetN n es.length)).filter fun w =>
    ∃ t a b, w = vtx t a b ∧ inCut es c t a b = true

private theorem mem_cutSet_vtx {n : ℕ} {es : List (ℕ × ℕ)} {c : ℕ → Fin 3}
    {t : Tag} {a b : ℕ} (h : a + b ≤ n + 3 * es.length) :
    vtx t a b ∈ cutSet n es c ↔ inCut es c t a b = true := by
  have hlt : vtx t a b < targetN n es.length := vtx_lt (by omega)
  simp only [cutSet, Finset.mem_filter, Finset.mem_range, hlt, true_and]
  constructor
  · rintro ⟨t', a', b', heq, hin⟩
    obtain ⟨rfl, rfl, rfl⟩ := vtx_inj heq
    exact hin
  · intro hin
    exact ⟨t, a, b, rfl, hin⟩

open Classical in
private theorem cutSet_lt {n : ℕ} {es : List (ℕ × ℕ)} {c : ℕ → Fin 3}
    {w : ℕ} (hw : w ∈ cutSet n es c) : w < targetN n es.length :=
  Finset.mem_range.mp (Finset.mem_filter.mp hw).1

private theorem feasible_of_colProper {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2)
    {c : ℕ → Fin 3} (hc : ColProper c es) :
    SimpleMaxCutDegreeThreeFeasible (targetInstance n es) := by
  classical
  let S := cutSet n es c
  have hcutVtx : ∀ (t₁ : Tag) (a₁ b₁ : ℕ) (t₂ : Tag) (a₂ b₂ : ℕ),
      a₁ + b₁ ≤ n + 3 * es.length → a₂ + b₂ ≤ n + 3 * es.length →
      isCut S (vtx t₁ a₁ b₁, vtx t₂ a₂ b₂) =
        (inCut es c t₁ a₁ b₁ != inCut es c t₂ a₂ b₂) := by
    intro t₁ a₁ b₁ t₂ a₂ b₂ h1 h2
    simp only [isCut, S, mem_cutSet_vtx h1, mem_cutSet_vtx h2, Bool.decide_eq_true]
  refine ⟨S, fun w hw => cutSet_lt hw, (targetEdges n es).filter (isCut S),
    List.filter_sublist, ?_, fun e he => (isCut_iff S e).mp (List.mem_filter.mp he).2⟩
  change targetK n es.length ≤ cutCount S (targetEdges n es)
  rw [targetEdges, cutCount_append, cutCount_append, cutCount_append, cutCount_append]
  have hz : cutCount S (zChainEdges (n + 3 * es.length)) = 2 * (n + 3 * es.length) := by
    rw [zChainEdges, cutCount_flatMap]
    have hs : ∀ s ∈ List.range (n + 3 * es.length), cutCount S (zStepEdges s) = 2 := by
      intro s hs
      rw [List.mem_range] at hs
      simp (disch := omega) [zStepEdges, cutCount_cons, cutCount_nil, hcutVtx, inCut]
    rw [List.map_congr_left hs]
    simp [Nat.mul_comm]
  have hx : cutCount S (xChainEdges n es.length) = 6 * n * es.length := by
    rw [xChainEdges, cutCount_flatMap]
    have hv : ∀ v ∈ List.range n,
        cutCount S ((List.range es.length).flatMap fun s => xStepEdges v s) = 6 * es.length := by
      intro v hv
      rw [List.mem_range] at hv
      rw [cutCount_flatMap]
      have hs : ∀ s ∈ List.range es.length, cutCount S (xStepEdges v s) = 6 := by
        intro s hs
        rw [List.mem_range] at hs
        generalize hcv : c v = cv
        fin_cases cv <;>
          simp (disch := omega) [xStepEdges, cutCount_cons, cutCount_nil, hcutVtx, inCut, hcv]
      rw [List.map_congr_left hs]
      simp [Nat.mul_comm]
    rw [List.map_congr_left hv]
    simp; ring
  have hv : cutCount S (vtxGadgetEdges n) = 10 * n := by
    rw [vtxGadgetEdges, cutCount_flatMap]
    have h1 : ∀ v ∈ List.range n, cutCount S (vtxBlockEdges v) = 10 := by
      intro v hv
      rw [List.mem_range] at hv
      generalize hcv : c v = cv
      fin_cases cv <;>
        simp (disch := omega) [vtxBlockEdges, cutCount_cons, cutCount_nil, hcutVtx, inCut, hcv]
    rw [List.map_congr_left h1]
    simp [Nat.mul_comm]
  have he1 : cutCount S (edgeGad1Edges n es.length) = 9 * es.length := by
    rw [edgeGad1Edges, cutCount_flatMap]
    have h1 : ∀ t ∈ List.range es.length, cutCount S (edgeGad1Block n t) = 9 := by
      intro t ht
      rw [List.mem_range] at ht
      have hne : c (es[t]).1 ≠ c (es[t]).2 := hc es[t] (List.getElem_mem ht)
      generalize hc1 : c (es[t]).1 = c1 at hne
      generalize hc2 : c (es[t]).2 = c2 at hne
      fin_cases c1 <;> fin_cases c2
      all_goals first
        | exact absurd rfl hne
        | simp (disch := omega) [edgeGad1Block, cutCount_cons, cutCount_nil, hcutVtx, inCut,
            hc1, hc2]
    rw [List.map_congr_left h1]
    simp [Nat.mul_comm]
  have he2 : cutCount S (edgeGad2Edges es) = 6 * es.length := by
    have haux : ∀ (t₀ : ℕ) (ls : List (ℕ × ℕ)),
        (∀ j (hj : j < ls.length), ∃ hlt : t₀ + j < es.length, es[t₀ + j] = ls[j] ∧
          (ls[j]).1 < n ∧ (ls[j]).2 < n) →
        cutCount S (edgeGad2Aux t₀ ls) = 6 * ls.length := by
      intro t₀ ls
      induction ls generalizing t₀ with
      | nil => intro _; simp [edgeGad2Aux, cutCount]
      | cons p ls ih =>
        rcases p with ⟨u, v⟩
        intro hls
        rw [edgeGad2Aux, cutCount_append, List.length_cons]
        obtain ⟨hlt, heq, hu, hv⟩ := hls 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hlt heq hu hv
        have hb0 : cutCount S (edgeGad2Block t₀ u v) = 6 := by
          generalize hc1 : c u = c1
          generalize hc2 : c v = c2
          fin_cases c1 <;> fin_cases c2 <;>
            simp (disch := omega) [edgeGad2Block, cutCount_cons, cutCount_nil, hcutVtx, inCut,
              heq, hc1, hc2]
        have hrec := ih (t₀ + 1) fun j hj => by
          have h := hls (j + 1) (Nat.succ_lt_succ hj)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
        omega
    refine haux 0 es fun j hj => ?_
    have hp := hb es[j] (List.getElem_mem hj)
    exact ⟨by omega, by simp, hp.1, hp.2.1⟩
  unfold targetK
  omega

theorem target_correct {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    col3Dec (encodeE n es) = simpleMaxCutDegreeThreeDec (bitEncode (targetInstance n es)) := by
  classical
  have hr : ∀ p ∈ es, p.1 < n ∧ p.2 < n := fun p hp => ⟨(hb p hp).1, (hb p hp).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, simpleMaxCutDegreeThreeDec, bitDecode_bitEncode,
    decide_eq_true_eq, and_iff_right hr, and_iff_right (wellFormed_target hn hb),
    colorable_iff_exists_colProper hb]
  exact ⟨fun ⟨c, hc⟩ => feasible_of_colProper hb hc, colProper_of_feasible hb⟩


end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal
