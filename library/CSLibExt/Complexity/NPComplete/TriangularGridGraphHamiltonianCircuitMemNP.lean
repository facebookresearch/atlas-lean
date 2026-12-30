/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS belongs to NP

This module proves that HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuit

-- A certificate is a number `N` and the circuit, written as a list of pairs `(k, v)`: a key `k`
-- and the position `v` of the site visited. The verifier checks that the list of sites and the
-- circuit have `N` entries, `N ≥ 3`, that the keys increase strictly below `N` and the positions
-- stay below `N`, that entries with different keys visit different sites, and that each visited
-- site is a neighbour of the next one in the triangular lattice, the last one of the first.
-- Different keys at different entries make the circuit a permutation of the positions, so the
-- same test also shows that the listed sites are pairwise distinct. Neighbours are recognized
-- from sums of coordinates, without multiplying them.

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedFeasible)
open GridGraphHamiltonianCircuit (GridGraphHamiltonianCircuitInstance site)
open PlanarInterconnectionGrid (EncodedPoint)
open MaximumLeafSpanningTree (ascending ascending_iff decode_shift keyLtRaw)
open MinimumEquivalentDigraph (length_encode_list_le)
open KAnonymity (bitDecode_pair)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Sites and neighbours read from coordinates -/

-- The point read at a position beyond the end of the list of sites.
private abbrev origin : EncodedPoint := ((0, 0), (0, 0))

-- Two encoded points name the same site: both coordinates `a - b` agree.
private def sameSite (p q : EncodedPoint) : Bool :=
  decide (p.1.1 + q.1.2 = q.1.1 + p.1.2) && decide (p.2.1 + q.2.2 = q.2.1 + p.2.2)

-- With `a = p.1.1 + q.1.2`, `a' = q.1.1 + p.1.2`, `b = p.2.1 + q.2.2` and `b' = q.2.1 + p.2.2`,
-- the coordinate differences are `Δa = a - a'` and `Δb = b - b'`; the sites are neighbours when
-- `(Δa, Δb)` is `(±1, 0)`, `(0, ±1)` or `±(1, -1)`.
private def nearBy (a a' b b' : ℕ) : Bool :=
  decide (a = a' + 1 ∧ b = b') || decide (a' = a + 1 ∧ b = b') || decide (a = a' ∧ b = b' + 1) ||
    decide (a = a' ∧ b' = b + 1) || decide (a = a' + 1 ∧ b' = b + 1) ||
    decide (a' = a + 1 ∧ b = b' + 1)

-- The sites of two encoded points are neighbours in the triangular lattice.
private def neighbour (p q : EncodedPoint) : Bool :=
  nearBy (p.1.1 + q.1.2) (q.1.1 + p.1.2) (p.2.1 + q.2.2) (q.2.1 + p.2.2)

private theorem sameSite_iff (p q : EncodedPoint) : sameSite p q = true ↔ site p = site q := by
  simp only [sameSite, Bool.and_eq_true, decide_eq_true_eq, site]
  constructor
  · rintro ⟨h₁, h₂⟩
    funext j
    fin_cases j <;> simp <;> omega
  · intro h
    have h₁ := congrFun h 0
    have h₂ := congrFun h 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at h₁ h₂
    omega

-- The form `x² + x y + y² = 4⁻¹ ((2 x + y)² + 3 y²)` takes the value `1` at six points only.
private theorem form_eq_one {x y : ℤ} :
    x * x + x * y + y * y = 1 ↔ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨
      (x = 0 ∧ y = -1) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) := by
  constructor
  · intro h
    have hy : y * y ≤ 1 := by nlinarith [sq_nonneg (2 * x + y)]
    have hx : x * x ≤ 1 := by nlinarith [sq_nonneg (x + 2 * y)]
    have hy₁ : -1 ≤ y := by nlinarith
    have hy₂ : y ≤ 1 := by nlinarith
    have hx₁ : -1 ≤ x := by nlinarith
    have hx₂ : x ≤ 1 := by nlinarith
    interval_cases x <;> interval_cases y <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num

private theorem neighbour_iff (p q : EncodedPoint) :
    neighbour p q = true ↔ TriAdj (site p) (site q) := by
  simp only [TriAdj, site, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, form_eq_one, neighbour, nearBy, Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem triAdj_comm {x y : StatMech.Lattice.Site 2} : TriAdj x y ↔ TriAdj y x := by
  unfold TriAdj
  constructor <;> intro h <;> linear_combination h

private theorem not_triAdj_self (x : StatMech.Lattice.Site 2) : ¬ TriAdj x x := by simp [TriAdj]

/-! ### The triangular grid graph -/

private theorem mem_triangularEdges {i : GridGraphHamiltonianCircuitInstance} {a b : ℕ} :
    (a, b) ∈ triangularEdges i ↔ a < b ∧ b < i.length ∧
      TriAdj (site (i.getD a origin)) (site (i.getD b origin)) := by
  simp only [triangularEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u, -, v, ⟨hv, huv, ht⟩, rfl, rfl⟩
    exact ⟨huv, hv, ht⟩
  · rintro ⟨hab, hb, ht⟩
    exact ⟨a, by omega, b, ⟨hb, hab, ht⟩, rfl, rfl⟩

-- Two positions are adjacent in the triangular grid graph exactly when their sites are neighbours.
private theorem adj_iff {i : GridGraphHamiltonianCircuitInstance}
    {u v : Fin (toHamiltonianInstance i).1} :
    (Graph (toHamiltonianInstance i)).Adj u v ↔
      neighbour (i.getD u origin) (i.getD v origin) = true := by
  rw [neighbour_iff]
  change u ≠ v ∧
    (((u : ℕ), (v : ℕ)) ∈ triangularEdges i ∨ ((v : ℕ), (u : ℕ)) ∈ triangularEdges i) ↔ _
  rw [mem_triangularEdges, mem_triangularEdges]
  constructor
  · rintro ⟨-, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩
    · exact h
    · exact triAdj_comm.1 h
  · intro h
    refine ⟨fun huv => not_triAdj_self _ (by rwa [huv] at h), ?_⟩
    rcases lt_trichotomy (u : ℕ) v with huv | huv | huv
    · exact Or.inl ⟨huv, v.isLt, h⟩
    · exact absurd (by rwa [Fin.ext huv] at h) (not_triAdj_self _)
    · exact Or.inr ⟨huv, u.isLt, triAdj_comm.1 h⟩

/-! ### The certificate on decoded data -/

-- Entries with different keys visit different sites.
private def keyed (i : GridGraphHamiltonianCircuitInstance) (W : List (ℕ × ℕ)) : Bool :=
  W.all fun ρ => W.all fun σ =>
    decide (ρ.1 = σ.1) || !sameSite (i.getD ρ.2 origin) (i.getD σ.2 origin)

-- Each visited site is a neighbour of the next one, and the last one of the first.
private def closes (i : GridGraphHamiltonianCircuitInstance) (W : List (ℕ × ℕ)) : Bool :=
  decide (W.length = (W.tail ++ [W.headD (0, 0)]).length) &&
    (W.zip (W.tail ++ [W.headD (0, 0)])).all fun e =>
      neighbour (i.getD e.1.2 origin) (i.getD e.2.2 origin)

-- A certificate `(N, W)`: a bound `N` and the circuit `W`, one pair `(k, v)` per visited site, with
-- a key `k` and the position `v` of the site in the list. The certificate passes all tests.
private def Accepts (i : GridGraphHamiltonianCircuitInstance) (c : ℕ × List (ℕ × ℕ)) : Prop :=
  2 < c.1 ∧ i.length = c.1 ∧ c.2.length = c.1 ∧ ascending Prod.fst c.2 (c.1, 0) = true ∧
    (∀ ρ ∈ c.2, ρ.2 < c.1) ∧ keyed i c.2 = true ∧ closes i c.2 = true

-- Two lists of the same length satisfy a test on all paired entries when each index does.
private theorem all_zip_iff {α β : Type} {l : List α} {m : List β} (h : l.length = m.length)
    {f : α × β → Bool} :
    (l.zip m).all f = true ↔ ∀ k (hk : k < l.length), f (l[k], m[k]'(h ▸ hk)) = true := by
  simp only [List.all_eq_true, List.mem_iff_getElem, List.length_zip, List.getElem_zip]
  constructor
  · intro H k hk
    exact H _ ⟨k, by simp [← h, hk], rfl⟩
  · rintro H _ ⟨k, hk, rfl⟩
    exact H k (by simp at hk; omega)

private theorem closes_iff {i : GridGraphHamiltonianCircuitInstance} {W : List (ℕ × ℕ)}
    (hW : W ≠ []) : closes i W = true ↔ ∀ k (hk : k < W.length),
      neighbour (i.getD W[k].2 origin)
        (i.getD (W[(k + 1) % W.length]'(Nat.mod_lt _ (by omega))).2 origin) = true := by
  obtain _ | ⟨a, t⟩ := W
  · contradiction
  have hlen : (a :: t).length = (t ++ [a]).length := by simp
  unfold closes
  rw [List.tail_cons, List.headD_cons, decide_eq_true hlen, Bool.true_and, all_zip_iff hlen]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have h := List.getElem_rotate (a :: t) 1 k (by simpa using hk)
  simp only [List.rotate_cons_succ, List.rotate_zero] at h
  rw [h]

/-! ### Soundness -/

private theorem sound {i : GridGraphHamiltonianCircuitInstance} {c : ℕ × List (ℕ × ℕ)}
    (h : Accepts i c) :
    GridGraphHamiltonianCircuit.WellFormed i ∧
      HamiltonianCycleUndirectedFeasible (toHamiltonianInstance i) := by
  obtain ⟨N, W⟩ := c
  obtain ⟨h2, hlen, hW, hasc, hrange, hkey, hclose⟩ := h
  dsimp only at h2 hlen hW hasc hrange hkey hclose
  obtain ⟨hne, hpw, -⟩ := ascending_iff.1 hasc
  -- Entries with different keys visit different sites, so the circuit visits each site once.
  have hsites : (W.map fun ρ => site (i.getD ρ.2 origin)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    rw [List.pairwise_map] at hpw
    refine hpw.imp_of_mem fun {ρ σ} hρ hσ hlt => ?_
    have := List.all_eq_true.1 (List.all_eq_true.1 hkey ρ hρ) σ hσ
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      sameSite_iff] at this
    exact this.resolve_left hlt.ne
  have hV : (W.map Prod.snd).Nodup :=
    List.Nodup.of_map (fun v => site (i.getD v origin)) (by rwa [List.map_map])
  have hsub : W.map Prod.snd ⊆ List.range N := by
    intro v hv
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hv
    exact List.mem_range.2 (hrange ρ hρ)
  have hperm : (W.map Prod.snd).Perm (List.range N) :=
    (List.subperm_of_subset hV hsub).perm_of_length_le (by simp [hW])
  refine ⟨?_, by change 3 ≤ i.length; omega, ?_⟩
  · -- The listed sites are the sites the circuit visits.
    change (i.map site).Nodup
    have he : i.map site = (List.range N).map fun j => site (i.getD j origin) := by
      conv_lhs => rw [← Cslib.Complexity.Karp.EmitClique.map_getD_range i origin]
      rw [List.map_map, hlen]
      rfl
    rw [he, ← (hperm.map fun j => site (i.getD j origin)).nodup_iff, List.map_map]
    exact hsites
  · -- The circuit, closed up, is a Hamiltonian cycle.
    let vs : List (Fin (toHamiltonianInstance i).1) := (W.map Prod.snd).attach.map fun v =>
      ⟨v.1, by have := List.mem_range.1 (hsub v.2); change v.1 < i.length; omega⟩
    have hvs : vs.map Fin.val = W.map Prod.snd := by simp [vs]
    have hlvs : vs.length = W.length := by simp [vs]
    have hvne : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hget : ∀ k (hk : k < vs.length), (vs[k] : ℕ) = (W[k]'(by omega)).2 := by
      intro k hk
      simp [vs]
    have hvnd : vs.Nodup := List.Nodup.of_map Fin.val (by rw [hvs]; exact hV)
    have hall : ∀ v : Fin (toHamiltonianInstance i).1, v ∈ vs := fun v => by
      rw [← List.mem_map_of_injective Fin.val_injective, hvs, hperm.mem_iff, List.mem_range]
      have := v.isLt
      change v.1 < i.length at this
      omega
    -- Each visited vertex is adjacent to the next one, the last one to the first.
    have step : ∀ j (hj : j < vs.length) (hj' : (j + 1) % vs.length < vs.length),
        (Graph (toHamiltonianInstance i)).Adj vs[j] (vs[(j + 1) % vs.length]'hj') := by
      intro j hj hj'
      rw [adj_iff, hget, hget]
      have := (closes_iff hne).1 hclose j (by omega)
      simpa [hlvs] using this
    refine SimpleGraph.IsHamiltonian.of_cyclic_list _ (vs.getLast hvne :: vs) (by simp)
      (by simp [List.getLast_cons hvne]) ?_ hvnd hall (by simp; omega)
    rw [List.isChain_iff_getElem]
    intro k hk
    rcases k with _ | j
    · have hpos : 0 < vs.length := List.length_pos_iff.2 hvne
      have h := step (vs.length - 1) (by omega) (Nat.mod_lt _ hpos)
      simp only [Nat.sub_add_cancel hpos, Nat.mod_self] at h
      simpa [List.getLast_eq_getElem] using h
    · have hj : j + 1 < vs.length := by simp at hk; omega
      have h := step j (by omega) (Nat.mod_lt _ (by omega))
      simp only [Nat.mod_eq_of_lt hj] at h
      simpa using h

/-! ### Completeness -/

private theorem complete {i : GridGraphHamiltonianCircuitInstance}
    (hw : GridGraphHamiltonianCircuit.WellFormed i)
    (hf : HamiltonianCycleUndirectedFeasible (toHamiltonianInstance i)) :
    ∃ W : List (ℕ × ℕ), Accepts i (i.length, W) ∧ ∀ ρ ∈ W, ρ.1 < i.length ∧ ρ.2 < i.length := by
  obtain ⟨h3, hg⟩ := hf
  have hn : (toHamiltonianInstance i).1 = i.length := rfl
  change 3 ≤ i.length at h3
  have : Nontrivial (Fin (toHamiltonianInstance i).1) :=
    Fin.nontrivial_iff_two_le.2 (by rw [hn]; omega)
  obtain ⟨p, hp⟩ := hg.exists_isHamiltonianCycle ⟨0, by rw [hn]; omega⟩
  -- The circuit visits the vertices after the start, ending at the start.
  have hnil : ¬ p.Nil := hp.isCycle.not_nil
  have htail : p.tail.support = p.support.tail := p.support_tail_of_not_nil hnil
  set T := p.support.tail with hT
  have hcount : ∀ v, T.count v = 1 := fun v => htail ▸ hp.isHamiltonian_tail v
  have hTnd : T.Nodup := List.nodup_iff_count_eq_one.2 fun v _ => hcount v
  have hTlen : T.length = i.length := by
    rw [← htail, hp.isHamiltonian_tail.length_support, Fintype.card_fin, hn]
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hchain : (⟨0, by rw [hn]; omega⟩ :: T).IsChain (Graph (toHamiltonianInstance i)).Adj := by
    have h := p.isChain_adj_support
    rw [← SimpleGraph.Walk.cons_tail_support] at h
    exact h
  have hlast : T.getLast hTne = ⟨0, by rw [hn]; omega⟩ := by
    have h := p.getLast_support
    have he : p.support = ⟨0, by rw [hn]; omega⟩ :: T := (SimpleGraph.Walk.cons_tail_support p).symm
    simp only [he, List.getLast_cons hTne] at h
    exact h
  let W := (List.range i.length).zip (T.map Fin.val)
  have hWlen : W.length = i.length := by simp [W, hTlen]
  have hWget : ∀ k (hk : k < W.length), W[k] = (k, (T[k]'(by omega) : ℕ)) := by
    intro k hk
    simp [W]
  have hWne : W ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmem : ∀ ρ ∈ W, ∃ k, ∃ hk : k < W.length, ρ = (k, (T[k]'(by omega) : ℕ)) := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hρ
    exact ⟨k, hk, hWget k hk⟩
  have hbound : ∀ ρ ∈ W, ρ.1 < i.length ∧ ρ.2 < i.length := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := hmem ρ hρ
    exact ⟨by omega, (T[k]'(by omega)).isLt⟩
  refine ⟨W, ⟨by omega, rfl, hWlen, ?_, fun ρ hρ => (hbound ρ hρ).2, ?_, ?_⟩, hbound⟩
  · refine ascending_iff.2 ⟨hWne, ?_, fun ρ hρ => (hbound ρ hρ).1⟩
    rw [List.map_fst_zip (by simp [hTlen])]
    exact List.pairwise_lt_range
  · -- Different keys are different positions of the circuit, hence different vertices and sites.
    refine List.all_eq_true.2 fun ρ hρ => List.all_eq_true.2 fun σ hσ => ?_
    obtain ⟨k, hk, rfl⟩ := hmem ρ hρ
    obtain ⟨l, hl, rfl⟩ := hmem σ hσ
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, sameSite_iff]
    by_cases hkl : k = l
    · exact Or.inl hkl
    refine Or.inr fun he => hkl ?_
    have hu : (T[k]'(by omega) : ℕ) < i.length := (T[k]'(by omega)).isLt
    have hu' : (T[l]'(by omega) : ℕ) < i.length := (T[l]'(by omega)).isLt
    have hv : T[k]'(by omega) = T[l]'(by omega) := by
      apply Fin.ext
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
        List.getElem?_eq_getElem hu', Option.getD_some] at he
      exact (hw.getElem_inj_iff (hi := by rw [List.length_map]; exact hu)
        (hj := by rw [List.length_map]; exact hu')).1 (by simpa using he)
    exact (hTnd.getElem_inj_iff).1 hv
  · -- The circuit closes along the walk.
    refine (closes_iff hWne).2 fun k hk => ?_
    rw [hWget k hk, hWget _ (Nat.mod_lt _ (by omega))]
    dsimp only
    have hk' : k < T.length := by omega
    have key : (Graph (toHamiltonianInstance i)).Adj (T[k]'hk')
        (T[(k + 1) % W.length]'(by rw [hWlen, ← hTlen]; exact Nat.mod_lt _ (by omega))) := by
      rcases Nat.lt_or_ge (k + 1) T.length with h | h
      · have := hchain.getElem (k + 1) (by simp; omega)
        simpa [Nat.mod_eq_of_lt (show k + 1 < W.length by omega)] using this
      · have hk1 : k + 1 = W.length := by omega
        have h0 := hchain.getElem 0 (by simp; omega)
        have hT0 : T[k]'hk' = ⟨0, by rw [hn]; omega⟩ := by
          rw [← hlast, List.getLast_eq_getElem]
          congr 1
          omega
        simp only [hk1, Nat.mod_self, hT0]
        simpa using h0
    exact adj_iff.1 key

/-! ### Points read off bit strings -/

-- The encoded point read off a frame, field by field; an empty frame reads as the origin.
private def readPoint (p : List Bool) : EncodedPoint :=
  ((decodeNat (firstFrame (firstFrame p)), decodeNat (afterFrame (firstFrame p))),
    (decodeNat (firstFrame (afterFrame p)), decodeNat (afterFrame (afterFrame p))))

-- The frame at a position of an encoded list of points reads as the point there, and as the
-- origin beyond the end.
private theorem readPoint_frameAt {I : List Bool} {i : GridGraphHamiltonianCircuitInstance}
    (hI : bitDecode I = some i) (j : List Bool) :
    readPoint (frameAt j I) = i.getD (decodeNat j) origin := by
  by_cases hj : decodeNat j < i.length
  · obtain ⟨h₁, h₂⟩ := decode_pair_fields (frameAt_decode hI hj)
    obtain ⟨h₃, h₄⟩ := decode_pair_fields h₁
    obtain ⟨h₅, h₆⟩ := decode_pair_fields h₂
    simp only [readPoint, Option.some.inj h₃, Option.some.inj h₄, Option.some.inj h₅,
      Option.some.inj h₆, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some]
    rfl
  · have hnil : frameAt j I = [] := by
      change (undelimitBlocks I).bind (List.mapM bitDecode) = some i at hI
      cases hb : undelimitBlocks I with
      | none => simp [frameAt, hb]
      | some bs =>
        rw [hb, Option.bind_some] at hI
        have hl := length_eq_of_mapM_eq_some _ hI
        simp only [frameAt, hb]
        exact List.getD_eq_default _ _ (by omega)
    have h₀ : firstFrame [] = [] := by decide
    have h₁ : afterFrame [] = [] := by decide
    rw [hnil, List.getD_eq_default _ _ (by omega)]
    simp [readPoint, h₀, h₁, decodeNat_eq_zero_iff]

-- The raw sum of two raw numbers.
private def plus (x y : List Bool) : List Bool := encodeNat (decodeNat x + decodeNat y)

-- Two raw numbers are equal.
private def same (x y : List Bool) : Bool := decide (decodeNat x = decodeNat y)

-- `sameSite` on raw points.
private def rSameSite (p q : List Bool) : Bool :=
  same (plus (firstFrame (firstFrame p)) (afterFrame (firstFrame q)))
      (plus (firstFrame (firstFrame q)) (afterFrame (firstFrame p))) &&
    same (plus (firstFrame (afterFrame p)) (afterFrame (afterFrame q)))
      (plus (firstFrame (afterFrame q)) (afterFrame (afterFrame p)))

-- `nearBy` on raw numbers.
private def rNearBy (a a' b b' : List Bool) : Bool :=
  same a (plus a' (encodeNat 1)) && same b b' || same a' (plus a (encodeNat 1)) && same b b' ||
    same a a' && same b (plus b' (encodeNat 1)) || same a a' && same b' (plus b (encodeNat 1)) ||
    same a (plus a' (encodeNat 1)) && same b' (plus b (encodeNat 1)) ||
    same a' (plus a (encodeNat 1)) && same b (plus b' (encodeNat 1))

-- `neighbour` on raw points.
private def rNeighbour (p q : List Bool) : Bool :=
  rNearBy (plus (firstFrame (firstFrame p)) (afterFrame (firstFrame q)))
    (plus (firstFrame (firstFrame q)) (afterFrame (firstFrame p)))
    (plus (firstFrame (afterFrame p)) (afterFrame (afterFrame q)))
    (plus (firstFrame (afterFrame q)) (afterFrame (afterFrame p)))

private theorem decodeNat_plus (x y : List Bool) :
    decodeNat (plus x y) = decodeNat x + decodeNat y :=
  decode_encodeNat _

private theorem rSameSite_eq (p q : List Bool) :
    rSameSite p q = sameSite (readPoint p) (readPoint q) := by
  have h : ∀ x y u w : List Bool, same (plus x y) (plus u w) =
      decide (decodeNat x + decodeNat y = decodeNat u + decodeNat w) :=
    fun x y u w => decide_eq_decide.2 (by rw [decodeNat_plus, decodeNat_plus])
  rw [rSameSite, h, h]
  rfl

private theorem rNearBy_eq (a a' b b' : List Bool) :
    rNearBy a a' b b' = nearBy (decodeNat a) (decodeNat a') (decodeNat b) (decodeNat b') := by
  have h : ∀ x y : List Bool, same x (plus y (encodeNat 1)) =
      decide (decodeNat x = decodeNat y + 1) :=
    fun x y => decide_eq_decide.2 (by rw [decodeNat_plus, decode_encodeNat])
  simp only [rNearBy, nearBy, h, Bool.decide_and]
  rfl

private theorem rNeighbour_eq (p q : List Bool) :
    rNeighbour p q = neighbour (readPoint p) (readPoint q) := by
  rw [rNeighbour, rNearBy_eq]
  simp only [decodeNat_plus]
  rfl

private theorem polyRNearBy {a a' b b' : List Bool → List Bool} (ha : IsPolyTime a)
    (ha' : IsPolyTime a') (hb : IsPolyTime b) (hb' : IsPolyTime b') :
    IsPolyTime fun s => rNearBy (a s) (a' s) (b s) (b' s) := by
  have h₁ := polyConst (encodeNat 1)
  have inc : ∀ {f : List Bool → List Bool}, IsPolyTime f →
      IsPolyTime fun s => plus (f s) (encodeNat 1) := fun hf => polyEncodeAdd hf h₁
  unfold rNearBy
  exact combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.and (polyNatEq ha (inc ha')) (polyNatEq hb hb'))
    (combine Bool.and (polyNatEq ha' (inc ha)) (polyNatEq hb hb')))
    (combine Bool.and (polyNatEq ha ha') (polyNatEq hb (inc hb'))))
    (combine Bool.and (polyNatEq ha ha') (polyNatEq hb' (inc hb))))
    (combine Bool.and (polyNatEq ha (inc ha')) (polyNatEq hb' (inc hb))))
    (combine Bool.and (polyNatEq ha' (inc ha)) (polyNatEq hb (inc hb')))

-- The four coordinates of a raw point are polynomial-time in the point.
private theorem polyCoords {p : List Bool → List Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun s => firstFrame (firstFrame (p s))) ∧
      IsPolyTime (fun s => afterFrame (firstFrame (p s))) ∧
      IsPolyTime (fun s => firstFrame (afterFrame (p s))) ∧
      IsPolyTime (fun s => afterFrame (afterFrame (p s))) :=
  ⟨(hp.comp polyFirstFrame).comp polyFirstFrame, (hp.comp polyFirstFrame).comp polyAfterFrame,
    (hp.comp polyAfterFrame).comp polyFirstFrame, (hp.comp polyAfterFrame).comp polyAfterFrame⟩

private theorem polyRSameSite {p q : List Bool → List Bool} (hp : IsPolyTime p)
    (hq : IsPolyTime q) : IsPolyTime fun s => rSameSite (p s) (q s) := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := polyCoords hp
  obtain ⟨q₁, q₂, q₃, q₄⟩ := polyCoords hq
  unfold rSameSite
  exact combine Bool.and (polyNatEq (polyEncodeAdd p₁ q₂) (polyEncodeAdd q₁ p₂))
    (polyNatEq (polyEncodeAdd p₃ q₄) (polyEncodeAdd q₃ p₄))

private theorem polyRNeighbour {p q : List Bool → List Bool} (hp : IsPolyTime p)
    (hq : IsPolyTime q) : IsPolyTime fun s => rNeighbour (p s) (q s) := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := polyCoords hp
  obtain ⟨q₁, q₂, q₃, q₄⟩ := polyCoords hq
  unfold rNeighbour
  exact polyRNearBy (polyEncodeAdd p₁ q₂) (polyEncodeAdd q₁ p₂) (polyEncodeAdd p₃ q₄)
    (polyEncodeAdd q₃ p₄)

/-! ### The tests on bit strings -/

-- Entries with different keys visit different sites, read on `delimit ρ ++ I` and an entry `σ`.
private def keyPair (c σ : List Bool) : Bool :=
  same (firstFrame (firstFrame c)) (firstFrame σ) ||
    !rSameSite (frameAt (afterFrame (firstFrame c)) (afterFrame c))
      (frameAt (afterFrame σ) (afterFrame c))

-- `keyPair` against every entry, read on `delimit W ++ I` and an entry `ρ`.
private def keyRow (c ρ : List Bool) : Bool :=
  allF keyPair (delimit ρ ++ afterFrame c) (firstFrame c)

-- The sites visited at two entries are neighbours, read on the list `I` of sites.
private def stepOk (I ρ σ : List Bool) : Bool :=
  rNeighbour (frameAt (afterFrame ρ) I) (frameAt (afterFrame σ) I)

-- `Accepts`, read off an encoding of the instance followed by the certificate.
private def checks (z : List Bool) : Bool :=
  decide (decodeNat (encodeNat 2) < decodeNat (firstFrame (afterFrame z))) &&
    frameCountEq (firstFrame (afterFrame z)) (firstFrame z) &&
    frameCountEq (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) &&
    all2 keyLtRaw [] (afterFrame (afterFrame z))
      (afterFrame (afterFrame (afterFrame z)) ++ delimit (delimit (firstFrame (afterFrame z)))) &&
    allF (fun N ρ => decide (decodeNat (afterFrame ρ) < decodeNat N)) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) &&
    allF keyRow (delimit (afterFrame (afterFrame z)) ++ firstFrame z) (afterFrame (afterFrame z)) &&
    all2 stepOk (firstFrame z) (afterFrame (afterFrame z))
      (afterFrame (afterFrame (afterFrame z)) ++ delimit (frameAt [] (afterFrame (afterFrame z))))

private theorem isPolyTime_checks : IsPolyTime checks := by
  have pN : IsPolyTime fun s => firstFrame (afterFrame s) := polyAfterFrame.comp polyFirstFrame
  have pW : IsPolyTime fun s => afterFrame (afterFrame s) := polyAfterFrame.comp polyAfterFrame
  have hKey : IsPolyTime fun s =>
      keyLtRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    unfold keyLtRaw
    exact polyNatLt (pN.comp polyFirstFrame) (pW.comp polyFirstFrame)
  have hRange : IsPolyTime fun s => decide (decodeNat (afterFrame (afterFrame s)) <
      decodeNat (firstFrame s)) :=
    polyNatLt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame
  have hPair : IsPolyTime fun s => keyPair (firstFrame s) (afterFrame s) := by
    have pI : IsPolyTime fun s => afterFrame (firstFrame s) := polyFirstFrame.comp polyAfterFrame
    unfold keyPair
    exact combine Bool.or
      (polyNatEq ((polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame)
        (polyAfterFrame.comp polyFirstFrame))
      (polyNotB (polyRSameSite
        (polyFrameAt ((polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame) pI)
        (polyFrameAt (polyAfterFrame.comp polyAfterFrame) pI)))
  have hRow : IsPolyTime fun s => keyRow (firstFrame s) (afterFrame s) := by
    unfold keyRow
    exact polyAllF hPair (polyPack polyAfterFrame (polyFirstFrame.comp polyAfterFrame))
      (polyFirstFrame.comp polyFirstFrame)
  have hStep : IsPolyTime fun s =>
      stepOk (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    unfold stepOk
    exact polyRNeighbour (polyFrameAt (pN.comp polyAfterFrame) polyFirstFrame)
      (polyFrameAt (pW.comp polyAfterFrame) polyFirstFrame)
  unfold checks
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyNatLt (polyConst _) pN)
      (polyFrameCountEq pN polyFirstFrame)) (polyFrameCountEq pN pW)) ?_)
    (polyAllF hRange pN pW)) (polyAllF hRow (polyPack pW polyFirstFrame) pW)) ?_
  · exact polyAll2 hKey (polyConst []) pW (StreamScan.polyAppend (pW.comp polyAfterFrame)
      ((pN.comp StreamScan.polyDelimit).comp StreamScan.polyDelimit))
  · exact polyAll2 hStep polyFirstFrame pW (StreamScan.polyAppend (pW.comp polyAfterFrame)
      ((polyFrameAt (polyConst []) pW).comp StreamScan.polyDelimit))

/-! ### The tests on bit strings read the decoded tests -/

private theorem keyLtRaw_pair (c : List Bool) {ρ σ : List Bool} {a b : ℕ × ℕ}
    (hρ : bitDecode ρ = some a) (hσ : bitDecode σ = some b) :
    keyLtRaw c ρ σ = decide (a.1 < b.1) := by
  simp only [keyLtRaw, Option.some.inj (decode_pair_fields hρ).1,
    Option.some.inj (decode_pair_fields hσ).1]

-- The frame of a raw number `N` decodes to the pair `(N, 0)`.
private theorem decode_bound (N : List Bool) :
    bitDecode (α := ℕ × ℕ) (delimit N) = some (decodeNat N, 0) := by
  rw [← List.append_nil (delimit N), bitDecode_pair]; rfl

private theorem checks_iff {z : List Bool} {i : GridGraphHamiltonianCircuitInstance}
    {c : ℕ × List (ℕ × ℕ)}
    (h : bitDecode z = some (i, c)) : checks z = true ↔ Accepts i c := by
  obtain ⟨n, W⟩ := c
  obtain ⟨hI, hC⟩ := decode_pair_fields h
  obtain ⟨hN, hW⟩ := decode_pair_fields hC
  have hn : decodeNat (firstFrame (afterFrame z)) = n := Option.some.inj hN
  have hasc : all2 keyLtRaw [] (afterFrame (afterFrame z))
      (afterFrame (afterFrame (afterFrame z)) ++ delimit (delimit (firstFrame (afterFrame z)))) =
      ascending Prod.fst W (n, 0) := by
    rw [all2_decode hW (decode_shift hW (decode_bound _)) (Q := fun a b => decide (a.1 < b.1))
      fun _ _ _ _ ha hb => keyLtRaw_pair _ ha hb, hn]
    rfl
  have hrange : allF (fun N ρ => decide (decodeNat (afterFrame ρ) < decodeNat N))
      (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) =
      W.all fun ρ => decide (ρ.2 < n) := by
    refine allF_decode hW fun ρ a hρ => ?_
    rw [Option.some.inj (decode_pair_fields hρ).2, hn]
  have hkey : allF keyRow (delimit (afterFrame (afterFrame z)) ++ firstFrame z)
      (afterFrame (afterFrame z)) = keyed i W := by
    refine allF_decode hW fun ρ a hρ => ?_
    simp only [keyRow, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hW fun σ b hσ => ?_
    simp only [keyPair, firstFrame_delimit, afterFrame_delimit, same, rSameSite_eq,
      readPoint_frameAt hI, Option.some.inj (decode_pair_fields hρ).1,
      Option.some.inj (decode_pair_fields hρ).2, Option.some.inj (decode_pair_fields hσ).1,
      Option.some.inj (decode_pair_fields hσ).2]
  unfold checks
  rw [hasc, hrange, hkey, frameCountEq_decode hI, frameCountEq_decode hW, hn, decode_encodeNat]
  rcases W with _ | ⟨ρ₀, W'⟩
  · simp [Accepts, ascending]
  · have h₀ : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).2 rfl
    have hfirst : bitDecode (frameAt [] (afterFrame (afterFrame z))) = some ρ₀ :=
      frameAt_decode hW (j := []) (by rw [h₀]; simp)
    rw [all2_decode hW (decode_shift hW hfirst)
      (Q := fun a b => neighbour (i.getD a.2 origin) (i.getD b.2 origin))
      fun ρ σ a b hρ hσ => by
        simp only [stepOk, rNeighbour_eq, readPoint_frameAt hI,
          Option.some.inj (decode_pair_fields hρ).2, Option.some.inj (decode_pair_fields hσ).2]]
    change (decide (2 < n) && decide (i.length = n) && decide ((ρ₀ :: W').length = n) &&
      ascending Prod.fst (ρ₀ :: W') (n, 0) && ((ρ₀ :: W').all fun ρ => decide (ρ.2 < n)) &&
      keyed i (ρ₀ :: W') && closes i (ρ₀ :: W')) = true ↔ _
    simp only [Accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-! ### Membership -/

-- The certificate built from a circuit is at most quadratic in the input.
private theorem length_witness_le {x : List Bool} {i : GridGraphHamiltonianCircuitInstance}
    (hx : bitDecode x = some i) {W : List (ℕ × ℕ)} (hW : W.length = i.length)
    (hb : ∀ ρ ∈ W, ρ.1 < i.length ∧ ρ.2 < i.length) :
    (bitEncode ((i.length, W) : ℕ × List (ℕ × ℕ))).length ≤ 10 * (x.length + 1) ^ 2 := by
  have hn : i.length ≤ x.length := decoded_list_length_le hx
  have hsize : ∀ m, m ≤ i.length → m.size ≤ x.length := fun m hm =>
    (Nat.size_le.2 (lt_of_le_of_lt hm (Nat.lt_two_pow_self))).trans hn
  have hentry : ∀ ρ ∈ W, (bitEncode ρ).length ≤ 3 * x.length + 1 := by
    intro ρ hρ
    change (delimit (bitEncode ρ.1) ++ bitEncode ρ.2).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have h₁ := hsize ρ.1 (hb ρ hρ).1.le
    have h₂ := hsize ρ.2 (hb ρ hρ).2.le
    omega
  have hlist := length_encode_list_le W _ hentry
  change (delimit (bitEncode i.length) ++ bitEncode W).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have h₀ := hsize i.length le_rfl
  rw [hW] at hlist
  have h₃ := Nat.mul_le_mul_right (2 * (3 * x.length + 1) + 1) hn
  nlinarith

-- The verifier: the instance and the certificate decode, and the tests pass.
private def verifier (q : List Bool × List Bool) : Bool :=
  checks (delimit q.1 ++ q.2) &&
    (bitDecode (α := GridGraphHamiltonianCircuitInstance × ℕ × List (ℕ × ℕ))
      (delimit q.1 ++ q.2)).isSome

private theorem isPolyTime_verifier : IsPolyTime verifier := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hData : PolyDecodable (GridGraphHamiltonianCircuitInstance × ℕ × List (ℕ × ℕ)) :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hp hp))
      (polyDecodable_prod hn (polyDecodable_list hp))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hjoin := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (hjoin.comp (combine Bool.and isPolyTime_checks
    (hData _ polyId))) fun q => ?_
  obtain ⟨u, w⟩ := q
  have he : bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verifier]

private theorem verifier_decode {x w : List Bool} {i : GridGraphHamiltonianCircuitInstance}
    {c : ℕ × List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verifier (x, w) = true ↔ Accepts i c := by
  have hd : bitDecode (α := GridGraphHamiltonianCircuitInstance × ℕ × List (ℕ × ℕ))
      (delimit x ++ w) =
      some (i, c) := by
    simp [bitDecode_pair, hx, hw]
  simp only [verifier, hd, Option.isSome_some, Bool.and_true]
  exact checks_iff hd

/-- **HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem triangularGridGraphHamiltonianCircuit_mem_NP :
    triangularGridGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verifier, isPolyTime_verifier,
    fun x => ?_⟩
  cases hx : bitDecode (α := GridGraphHamiltonianCircuitInstance) x with
  | none =>
    simp [triangularGridGraphHamiltonianCircuitDec, verifier, hx, bitDecode_pair]
  | some i =>
    simp only [triangularGridGraphHamiltonianCircuitDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨W, hacc, hb⟩ := complete hw hf
      refine ⟨bitEncode ((i.length, W) : ℕ × List (ℕ × ℕ)), ?_, ?_⟩
      · simpa using length_witness_le hx hacc.2.2.1 hb
      · exact (verifier_decode hx (bitDecode_bitEncode _)).2 hacc
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := ℕ × List (ℕ × ℕ)) w with
      | none => simp [verifier, bitDecode_pair, hx, hc] at hv
      | some c => exact sound ((verifier_decode hx hc).1 hv)

end MetaMathlibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuit
