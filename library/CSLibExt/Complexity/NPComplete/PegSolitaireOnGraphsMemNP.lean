/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Chain

/-!
# SOLVABILITY OF PEG SOLITAIRE ON GRAPHS belongs to NP

A certificate gives the initial hole and a sequence of positions, each listing the vertices
with a peg. The verifier checks that the graph is well formed, the first position has a peg
on every vertex except the initial hole, and the last has one peg. For each consecutive pair
of positions it searches for a legal jump from the first to the second.

On a well-formed, solvable instance with `n` vertices and edge list `E`, the verifier accepts
the positions of a solution. Each jump removes one peg, and an isolated vertex keeps its
contents, so `n ≤ 2 * E.length + 2`. These bounds give a cubic bound on the encoded length of
the witness constructed in `check_complete` in terms of the canonical instance encoding length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

/-! ### The check on decoded instances -/

/-- The initial hole and the lists of occupied vertices. -/
private abbrev Certificate := ℕ × List (List ℕ)

/-- Search for two pegs in `P` and a landing vertex in `Q` that give a jump from `P` to `Q`
along edges of `E` in either orientation. -/
private def jumpB (E : List (ℕ × ℕ)) (P Q : List ℕ) : Bool :=
  P.any fun x => P.any fun y => Q.any fun z =>
    decide ((x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)) ∧ (y ≠ z ∧ ((y, z) ∈ E ∨ (z, y) ∈ E)) ∧
      z ∉ P ∧ (∀ v ∈ Q, v = z ∨ v ≠ y ∧ v ≠ x ∧ v ∈ P) ∧
      (∀ v ∈ P, v = x ∨ v = y ∨ v ∈ Q))

/-- The check of a certificate against a decoded instance. -/
private def check (i : PegSolitaireOnGraphsInstance) (w : Certificate) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  decide (WellFormed i ∧ w.2 ≠ [] ∧ w.1 < i.1 ∧ w.1 ∉ w.2.headD [] ∧
    (w.2.headD []).length + 1 = i.1 ∧ (w.2.reverse.headD []).length = 1 ∧
    (∀ P ∈ w.2, (∀ v ∈ P, v < i.1) ∧ P.Nodup) ∧
    (w.2.dropLast.zip w.2.tail).all (fun p => jumpB i.2 p.1 p.2))

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail PolyRaw.reverse

private theorem polyCheck :
    PolyRaw (fun p : PegSolitaireOnGraphsInstance × Certificate => check p.1 p.2) := by
  simp only [check, WellFormed, jumpB, ← List.dedup_eq_self, List.dropLast_eq_take,
    Bool.decide_and, Bool.decide_or, ne_eq, decide_not, List.decide_forall_mem,
    Bool.decide_eq_true]
  fun_prop

private theorem jumps_iff {E : List (ℕ × ℕ)} {R : List (List ℕ)} :
    (R.dropLast.zip R.tail).all (fun p => jumpB E p.1 p.2) = true ↔
      R.IsChain (fun P Q => jumpB E P Q = true) := by
  simp [List.isChain_iff_forall₂, List.forall₂_iff_zip, List.all_eq_true, Prod.forall]

/-! ### Soundness -/

/-- The vertices of `Fin n` whose number is in `l`. -/
private def toFin (n : ℕ) (l : List ℕ) : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ l

private theorem mem_toFin {n : ℕ} {l : List ℕ} {v : Fin n} : v ∈ toFin n l ↔ v.val ∈ l := by
  simp [toFin]

private theorem card_toFin {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < n) (hnd : l.Nodup) :
    (toFin n l).card = l.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  have h : (toFin n l).map Fin.valEmbedding = l.toFinset := by
    ext a
    simp only [Finset.mem_map, mem_toFin, Fin.valEmbedding_apply, List.mem_toFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro ha
      exact ⟨⟨a, hl a ha⟩, ha, rfl⟩
  rw [← h, Finset.card_map]

private theorem graph_adj {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, E)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

private theorem jump_of_jumpB {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    {P Q : List ℕ} (h : jumpB E P Q = true) :
    Jump (Graph (n, E)) (toFin n P) (toFin n Q) := by
  simp only [jumpB, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, y, hy, z, hz', hxy, hyz, hz, h₁, h₂⟩ := h
  have bound : ∀ {a b : ℕ}, (a, b) ∈ E ∨ (b, a) ∈ E → a < n ∧ b < n := by
    rintro a b (he | he)
    · exact ⟨(hw.2 _ he).1, (hw.2 _ he).2.1⟩
    · exact ⟨(hw.2 _ he).2.1, (hw.2 _ he).1⟩
  obtain ⟨hxn, hyn⟩ := bound hxy.2
  have hzn := (bound hyz.2).2
  refine ⟨⟨x, hxn⟩, ⟨y, hyn⟩, ⟨z, hzn⟩, ?_, ?_, mem_toFin.2 hx, mem_toFin.2 hy,
    fun h => hz (mem_toFin.1 h), ?_⟩
  · exact graph_adj.2 ⟨fun h => hxy.1 (congrArg Fin.val h), hxy.2⟩
  · exact graph_adj.2 ⟨fun h => hyz.1 (congrArg Fin.val h), hyz.2⟩
  · ext v
    simp only [mem_toFin, Finset.mem_insert, Finset.mem_erase, ne_eq, Fin.ext_iff]
    refine ⟨h₁ v.val, ?_⟩
    rintro (hv | ⟨hvy, hvx, hv⟩)
    · rw [hv]; exact hz'
    · exact ((h₂ _ hv).resolve_left hvx).resolve_left hvy

/-- **Soundness.** A passing certificate gives a well-formed, solvable instance. -/
private theorem check_sound {i : PegSolitaireOnGraphsInstance} {w : Certificate}
    (h : check i w = true) : WellFormed i ∧ PegSolitaireOnGraphsFeasible i := by
  obtain ⟨n, E⟩ := i
  obtain ⟨s, R⟩ := w
  simp only [check, decide_eq_true_eq, jumps_iff] at h
  obtain ⟨hw, hR, hs, hs0, hlen, hlast, hpos, hsteps⟩ := h
  simp only [List.headD_eq_head?_getD, List.head?_reverse, List.head?_eq_some_head hR,
    List.getLast?_eq_some_getLast hR, Option.getD_some] at hs0 hlen hlast
  have hcard : ∀ P ∈ R, (toFin n P).card = P.length := fun P hp =>
    card_toFin (hpos P hp).1 (hpos P hp).2
  have hinit : toFin n (R.head hR) = Finset.univ.erase ⟨s, hs⟩ := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · refine Finset.mem_erase.2 ⟨fun hvs => hs0 ?_, Finset.mem_univ _⟩
      rw [hvs, mem_toFin] at hv
      exact hv
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        hcard _ (List.head_mem hR)]
      omega
  have hch := List.isChain_map_of_isChain (toFin n) (fun _ _ => jump_of_jumpB hw) hsteps
  have hj := List.relationReflTransGen_of_exists_isChain _ hch (by simpa using hR)
  rw [List.head_map, List.getLast_map, hinit] at hj
  exact ⟨hw, ⟨s, hs⟩, _, hj, (hcard _ (List.getLast_mem hR)).trans hlast⟩

/-! ### Encoding a sequence of jumps -/

/-- The numbers of the vertices of a position, in increasing order. -/
private def sortL {n : ℕ} (P : Finset (Fin n)) : List ℕ := (P.map Fin.valEmbedding).sort

private theorem mem_sortL {n : ℕ} {P : Finset (Fin n)} {a : ℕ} :
    a ∈ sortL P ↔ ∃ v ∈ P, v.val = a := by
  simp [sortL, Finset.mem_sort]

private theorem val_mem_sortL {n : ℕ} {P : Finset (Fin n)} {v : Fin n} :
    v.val ∈ sortL P ↔ v ∈ P := by
  rw [mem_sortL]
  constructor
  · rintro ⟨w, hw, h⟩
    rwa [← Fin.ext h]
  · intro hv
    exact ⟨v, hv, rfl⟩

private theorem lt_of_mem_sortL {n : ℕ} {P : Finset (Fin n)} {a : ℕ} (h : a ∈ sortL P) : a < n := by
  obtain ⟨v, -, rfl⟩ := mem_sortL.1 h
  exact v.isLt

private theorem length_sortL {n : ℕ} (P : Finset (Fin n)) : (sortL P).length = P.card := by
  simp [sortL, Finset.length_sort]

private theorem jumpB_of_jump {n : ℕ} {E : List (ℕ × ℕ)} {P Q : Finset (Fin n)}
    (h : Jump (Graph (n, E)) P Q) : jumpB E (sortL P) (sortL Q) = true := by
  obtain ⟨x, y, z, hxy, hyz, hx, hy, hz, rfl⟩ := h
  rw [graph_adj] at hxy hyz
  simp only [jumpB, List.any_eq_true, decide_eq_true_eq]
  refine ⟨x.val, val_mem_sortL.2 hx, y.val, val_mem_sortL.2 hy, z.val,
    val_mem_sortL.2 (Finset.mem_insert_self _ _), ⟨fun h => hxy.1 (Fin.ext h), hxy.2⟩,
    ⟨fun h => hyz.1 (Fin.ext h), hyz.2⟩, fun h => hz (val_mem_sortL.1 h), ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_sortL.1 hv
    simpa only [Finset.mem_insert, Finset.mem_erase, ne_eq, Fin.ext_iff, val_mem_sortL] using hw
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_sortL.1 hv
    by_cases hwx : w = x
    · exact Or.inl (congrArg Fin.val hwx)
    by_cases hwy : w = y
    · exact Or.inr (Or.inl (congrArg Fin.val hwy))
    · exact Or.inr (Or.inr (val_mem_sortL.2 (Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨hwy, Finset.mem_erase.2 ⟨hwx, hw⟩⟩))))

/-! ### Bounding the witness built from a solution -/

private theorem card_toFin_le {n : ℕ} (l : List ℕ) : (toFin n l).card ≤ l.length := by
  have h : (toFin n l).map Fin.valEmbedding ⊆ l.toFinset := by
    intro a ha
    simp only [Finset.mem_map, mem_toFin, Fin.valEmbedding_apply] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    exact List.mem_toFinset.2 hv
  calc (toFin n l).card = ((toFin n l).map Fin.valEmbedding).card := (Finset.card_map _).symm
    _ ≤ l.toFinset.card := Finset.card_le_card h
    _ ≤ l.length := List.toFinset_card_le l

-- A vertex on no edge keeps its contents along jumps.
private theorem keep_of_isolated {n : ℕ} {E : List (ℕ × ℕ)} {v : Fin n}
    (hv : v ∉ toFin n (E.map Prod.fst ++ E.map Prod.snd)) {P P' : Finset (Fin n)}
    (h : Relation.ReflTransGen (Jump (Graph (n, E))) P P') : v ∈ P ↔ v ∈ P' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hj ih =>
    rw [ih]
    obtain ⟨x, y, z, hxy, hyz, -, -, -, rfl⟩ := hj
    have hT : ∀ {a b : Fin n}, (Graph (n, E)).Adj a b →
        a ∈ toFin n (E.map Prod.fst ++ E.map Prod.snd) := by
      intro a b hab
      rw [graph_adj] at hab
      rw [mem_toFin]
      rcases hab.2 with h | h
      · exact List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
    have hvx : v ≠ x := fun h => hv (h ▸ hT hxy)
    have hvy : v ≠ y := fun h => hv (h ▸ hT hyz)
    have hvz : v ≠ z := fun h => hv (h ▸ hT hyz.symm)
    simp [Finset.mem_insert, Finset.mem_erase, hvx, hvy, hvz]

/-- **A solvable graph has at most two isolated vertices.** Every vertex on no edge keeps its
contents, so it is the initial hole or carries the last peg; hence `n ≤ 2 |E| + 2`. -/
private theorem vertex_bound {n : ℕ} {E : List (ℕ × ℕ)} {s : Fin n} {Q : Finset (Fin n)}
    (hQ : Relation.ReflTransGen (Jump (Graph (n, E))) (Finset.univ.erase s) Q)
    (hc : Q.card = 1) : n ≤ 2 * E.length + 2 := by
  have hT : (toFin n (E.map Prod.fst ++ E.map Prod.snd)).card ≤ 2 * E.length := by
    have := card_toFin_le (n := n) (E.map Prod.fst ++ E.map Prod.snd)
    simp only [List.length_append, List.length_map] at this
    omega
  set T := toFin n (E.map Prod.fst ++ E.map Prod.snd)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ T ∪ ({s} ∪ Q) := by
    intro v _
    by_cases hv : v ∈ T
    · exact Finset.mem_union_left _ hv
    · by_cases hvs : v = s
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton.2 hvs))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          ((keep_of_isolated hv hQ).1 (Finset.mem_erase.2 ⟨hvs, Finset.mem_univ _⟩)))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le T ({s} ∪ Q)
  have h3 := Finset.card_union_le ({s} : Finset (Fin n)) Q
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.card_singleton] at h3
  omega

private theorem jump_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P Q : Finset V}
    (h : Jump G P Q) : Q.card + 1 = P.card := by
  obtain ⟨x, y, z, hxy, -, hx, hy, hz, rfl⟩ := h
  have hne : x ≠ y := hxy.ne
  have hy' : y ∈ P.erase x := Finset.mem_erase.2 ⟨hne.symm, hy⟩
  have hz' : z ∉ (P.erase x).erase y := fun h => hz (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase h))
  have h2 : 1 < P.card := Finset.one_lt_card.2 ⟨x, hx, y, hy, hne⟩
  rw [Finset.card_insert_of_notMem hz', Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
  omega

private theorem chain_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ (P : Finset V) (ps : List (Finset V)), List.IsChain (Jump G) (P :: ps) →
      ((P :: ps).getLast (List.cons_ne_nil _ _)).card + ps.length = P.card
  | P, [], _ => by simp
  | P, P' :: ps, h => by
    rw [List.isChain_cons_cons] at h
    have h₁ := chain_card P' ps h.2
    have h₂ := jump_card h.1
    rw [List.getLast_cons_cons, List.length_cons]
    omega

open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le size_le_self)
open Polynomial (C X)

/-- A well-formed, solvable instance has an accepted witness with encoded length at most
`32 L³ + 8 L² + 6 L + 1`, where `L` is the canonical encoding length of the instance. -/
private theorem check_complete {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    (hf : PegSolitaireOnGraphsFeasible (n, E)) :
    ∃ w, check (n, E) w = true ∧ (bitEncode w).length ≤
      (C 32 * X ^ 3 + C 8 * X ^ 2 + C 6 * X + 1 : Polynomial ℕ).eval (bitEncode (n, E)).length := by
  obtain ⟨s, Q, hQ, hc⟩ := hf
  obtain ⟨ps, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hQ
  let R := Finset.univ.erase s :: ps
  have hR : R ≠ [] := List.cons_ne_nil _ _
  have hlen : (Finset.univ.erase s).card + 1 = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have := s.isLt
    omega
  refine ⟨(s.val, R.map sortL), ?_, ?_⟩
  · simp only [check, decide_eq_true_eq, jumps_iff]
    refine ⟨hw, by simp [R], s.isLt, ?_, ?_, ?_, ?_,
      List.isChain_map_of_isChain sortL (fun _ _ => jumpB_of_jump) hch⟩
    · simp [R, val_mem_sortL]
    · simpa [R, length_sortL] using hlen
    · simp only [List.headD_eq_head?_getD, List.head?_reverse, List.getLast?_map,
        List.getLast?_eq_some_getLast hR, Option.map_some, Option.getD_some, length_sortL]
      rwa [hlast]
    · intro P hp
      obtain ⟨S, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨fun _ hv => lt_of_mem_sortL hv, (Finset.sortedLT_sort _).nodup⟩
  · have hnum : (R.map sortL).length ≤ n := by
      have h := chain_card _ ps hch
      rw [hlast, hc] at h
      rw [List.length_map, List.length_cons]
      omega
    have hpos (S : Finset (Fin n)) : (bitEncode (sortL S)).length ≤ n * (2 * n + 1) := by
      have hs : (sortL S).length ≤ n := by rw [length_sortL]; simpa using Finset.card_le_univ S
      refine (length_bitEncode_list_le (m := n) ?_).trans (Nat.mul_le_mul_right _ hs)
      intro v hv
      rw [BinaryNatEncoding.length_bitEncode]
      exact (size_le_self v).trans (lt_of_mem_sortL hv).le
    have hrows : (bitEncode (R.map sortL)).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
      refine (length_bitEncode_list_le ?_).trans (Nat.mul_le_mul_right _ hnum)
      intro P hp
      obtain ⟨S, -, rfl⟩ := List.mem_map.1 hp
      exact hpos S
    let L := (bitEncode (n, E)).length
    have hn : n ≤ 2 * L := by
      have := vertex_bound hQ hc
      have := PolyRaw.length_le_encode_list E
      simp only [L, length_bitEncode_prod]
      omega
    have hs := (size_le_self s.val).trans s.isLt.le
    rw [length_bitEncode_prod]
    simp only [BinaryNatEncoding.length_bitEncode, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    calc
      _ ≤ 2 * n + 1 + n * (2 * (n * (2 * n + 1)) + 1) := by omega
      _ ≤ 2 * (2 * L) + 1 + 2 * L * (2 * (2 * L * (2 * (2 * L) + 1)) + 1) := by gcongr
      _ = _ := by unfold L; ring

open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **SOLVABILITY OF PEG SOLITAIRE ON GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem pegSolitaireOnGraphs_mem_NP :
    pegSolitaireOnGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PegSolitaireOnGraphsFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    (fun x => ?_) polyCheck (fun _ _ => check_sound) _ (fun _ h => check_complete h.1 h.2)
  cases hx : bitDecode (α := PegSolitaireOnGraphsInstance) x <;> simp [pegSolitaireOnGraphsDec, hx]

end MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs
