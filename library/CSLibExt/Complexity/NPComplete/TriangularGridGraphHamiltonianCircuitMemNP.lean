/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS belongs to NP

This module proves that HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuit

-- A certificate is a number `N` and the circuit, written as a list of pairs `(k, v)`: a key `k`
-- and the position `v` of the site visited. The verifier checks that the list of sites and the
-- circuit have `N` entries, `N ≥ 3`, that the keys count up from zero and the positions stay
-- below `N`, that entries with different keys visit different sites, and that each visited
-- site is a neighbour of the next one in the triangular lattice, the last one of the first.
-- The positions then form a permutation, so the listed sites are pairwise distinct. Neighbours
-- are recognized from sums of coordinates, without multiplying them.

open MetaMathlibExt BitstringEncoding
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedFeasible)
open GridGraphHamiltonianCircuit (GridGraphHamiltonianCircuitInstance site)
open PlanarInterconnectionGrid (EncodedPoint)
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

-- With one entry per site, strictly increasing keys below the site count must be `0, 1, …`.
private def keysInOrder (W : List (ℕ × ℕ)) : Bool :=
  decide (W.map Prod.fst = List.range W.length)

-- Entries with different keys visit different sites.
private def keyed (i : GridGraphHamiltonianCircuitInstance) (W : List (ℕ × ℕ)) : Bool :=
  W.all fun ρ => W.all fun σ =>
    decide (ρ.1 = σ.1) || !sameSite (i.getD ρ.2 origin) (i.getD σ.2 origin)

-- Each visited site is a neighbour of the next one, and the last one of the first.
private def closes (i : GridGraphHamiltonianCircuitInstance) (W : List (ℕ × ℕ)) : Bool :=
  (W.zip (W.drop 1 ++ W.take 1)).all fun e =>
    neighbour (i.getD e.1.2 origin) (i.getD e.2.2 origin)

private abbrev Accepts (i : GridGraphHamiltonianCircuitInstance) (c : ℕ × List (ℕ × ℕ)) : Prop :=
  2 < c.1 ∧ i.length = c.1 ∧ c.2.length = c.1 ∧ keysInOrder c.2 = true ∧
    (∀ ρ ∈ c.2, ρ.2 < c.1) ∧ keyed i c.2 = true ∧ closes i c.2 = true

private def verifier (z : GridGraphHamiltonianCircuitInstance × ℕ × List (ℕ × ℕ)) : Bool :=
  decide (Accepts z.1 z.2)

attribute [local fun_prop] PolyRaw.zip

private theorem polyRaw_verifier : PolyRaw verifier := by
  unfold verifier Accepts
  simp only [Bool.decide_and, List.decide_forall_mem, Bool.decide_eq_true, keysInOrder,
    keyed, sameSite, closes, neighbour, nearBy]
  fun_prop

private theorem closes_iff {i : GridGraphHamiltonianCircuitInstance} {W : List (ℕ × ℕ)}
    (hW : W ≠ []) : closes i W = true ↔ ∀ k (hk : k < W.length),
      neighbour (i.getD W[k].2 origin)
        (i.getD (W[(k + 1) % W.length]'(Nat.mod_lt _ (by omega))).2 origin) = true := by
  rw [closes, ← List.rotate_eq_drop_append_take (List.length_pos_iff.2 hW)]
  simp only [List.all_eq_true, List.forall_mem_iff_getElem, List.getElem_zip,
    List.getElem_rotate, List.length_zip, List.length_rotate, min_self]

/-! ### Soundness -/

private theorem sound {i : GridGraphHamiltonianCircuitInstance} {c : ℕ × List (ℕ × ℕ)}
    (h : Accepts i c) :
    GridGraphHamiltonianCircuit.WellFormed i ∧
      HamiltonianCycleUndirectedFeasible (toHamiltonianInstance i) := by
  obtain ⟨N, W⟩ := c
  obtain ⟨h2, hlen, hW, hasc, hrange, hkey, hclose⟩ := h
  dsimp only at h2 hlen hW hasc hrange hkey hclose
  have hne : W ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [keysInOrder, decide_eq_true_eq] at hasc
  have hpw : (W.map Prod.fst).Pairwise (· < ·) := by
    rw [hasc]
    exact List.pairwise_lt_range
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
      apply List.ext_getElem (by simp [hlen])
      intro j hj _
      rw [List.getElem_map, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by simpa using hj)]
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
  · rw [keysInOrder, decide_eq_true_eq, hWlen]
    exact List.map_fst_zip (by simp [hTlen])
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

/-! ### Membership -/

-- The witness built by `complete` has at most quadratic encoded length.
open Cslib.Complexity.PolyTimeKit in
private theorem length_witness_le {i : GridGraphHamiltonianCircuitInstance}
    {W : List (ℕ × ℕ)} (hW : W.length = i.length)
    (hb : ∀ ρ ∈ W, ρ.1 < i.length ∧ ρ.2 < i.length) :
    (bitEncode (i.length, W)).length ≤ 6 * ((bitEncode i).length + 1) ^ 2 := by
  have hn := PolyRaw.length_le_encode_list i
  have hentry : ∀ ρ ∈ W, (bitEncode ρ).length ≤ 3 * (bitEncode i).length + 1 := by
    intro ρ hρ
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have h₁ := (size_le_self ρ.1).trans (hb ρ hρ).1.le
    have h₂ := (size_le_self ρ.2).trans (hb ρ hρ).2.le
    omega
  have hlist := (length_bitEncode_list_le hentry).trans (Nat.mul_le_mul_right _ (hW.le.trans hn))
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith [size_le_self i.length]

/-- **HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem triangularGridGraphHamiltonianCircuit_mem_NP :
    triangularGridGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => GridGraphHamiltonianCircuit.WellFormed i ∧
      HamiltonianCycleUndirectedFeasible (toHamiltonianInstance i))
    (polyCanonical_list (polyCanonical_prod hc hc)) (polyDecodable_list (polyDecodable_prod hd hd))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd))
    ?_ polyRaw_verifier (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 6 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := GridGraphHamiltonianCircuitInstance) x <;>
      simp [triangularGridGraphHamiltonianCircuitDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨W, hacc, hb⟩ := complete hw hf
    refine ⟨(i.length, W), decide_eq_true hacc, ?_⟩
    simpa using length_witness_le hacc.2.2.1 hb

end MetaMathlibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuit
