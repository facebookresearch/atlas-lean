/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveSetsMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Sort

/-!
# CONSECUTIVE SETS is NP-hard

This module proves `satDec_polyManyOneRed_consecutiveSets`: SAT has a polynomial-time many-one
reduction to CONSECUTIVE SETS. The reduction and its correctness proof are derived here.

## References

* L. T. Kou, SIAM Journal on Computing 6 (1977), 67-75, doi:10.1137/0206004 (not read;
  unverified).
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SR18] CONSECUTIVE SETS (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets

open BitstringEncoding ComplexityTheory
open HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible hamiltonianPathUndirectedDec)

/-! ### The instance of a graph -/

-- A graph on the vertices `0, …, n - 1` with edges `E₀, …, E_{m-1}` gives the symbols `2 v` for
-- the vertices and `2 j + 1` for the edges, one subset `S_v = {2 v} ∪ {2 j + 1 : v ∈ E_j}` per
-- vertex, the alphabet size `4 m + 3` and the bound `K = 2 m + 1`.
private def touches (e : ℕ × ℕ) (v : ℕ) : Bool := decide (e.1 = v) || decide (e.2 = v)

private def edgesAt (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  (List.range E.length).filter fun j => touches (E.getD j (0, 0)) v

private def subset (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  2 * v :: (edgesAt E v).map fun j => 2 * j + 1

private def inst (n : ℕ) (E : List (ℕ × ℕ)) : ConsecutiveSetsInstance :=
  (4 * E.length + 3, (List.range n).map (subset E), 2 * E.length + 1)

section Graph

variable {n : ℕ} {E : List (ℕ × ℕ)}

private def WFG (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  HamiltonianPathUndirected.WellFormed ((n, E) : HamiltonianPathUndirectedInstance)

private theorem mem_subset {v x : ℕ} :
    x ∈ subset E v ↔ x = 2 * v ∨ ∃ j < E.length, touches (E.getD j (0, 0)) v ∧ x = 2 * j + 1 := by
  simp only [subset, edgesAt, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro (h | ⟨j, ⟨hj, ht⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, ht, rfl⟩
  · rintro (h | ⟨j, hj, ht, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, ⟨hj, ht⟩, rfl⟩

private theorem subset_nodup (v : ℕ) : (subset E v).Nodup := by
  rw [subset, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_map]
    rintro ⟨j, -, h⟩
    omega
  · refine List.Nodup.map (fun a b h => by simpa using h) ?_
    exact (List.nodup_range).filter _

private theorem length_subset (v : ℕ) : (subset E v).length = 1 + (edgesAt E v).length := by
  simp [subset, Nat.add_comm]

private theorem vertex_mem_subset {u v : ℕ} : 2 * v ∈ subset E u ↔ u = v := by
  rw [mem_subset]
  constructor
  · rintro (h | ⟨j, -, -, h⟩) <;> omega
  · rintro rfl
    exact Or.inl rfl

-- An edge touches at most two values.
private theorem touches_three {e : ℕ × ℕ} {x y z : ℕ} (hx : touches e x) (hy : touches e y)
    (hz : touches e z) : x = y ∨ y = z ∨ x = z := by
  simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at hx hy hz
  omega

private theorem eq_of_touches (hw : WFG n E) {j : ℕ} (hj : j < E.length) {u v : ℕ}
    (hu : touches (E.getD j (0, 0)) u) (hv : touches (E.getD j (0, 0)) v) (huv : u ≠ v) :
    E[j] = (u, v) ∨ E[j] = (v, u) := by
  have hl := (hw.2.2 E[j] (List.getElem_mem hj)).2.2.1
  rw [List.getD_eq_getElem _ _ hj] at hu hv
  simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at hu hv
  generalize E[j] = e at hu hv hl ⊢
  obtain ⟨a, b⟩ := e
  simp only [Prod.mk.injEq] at hu hv hl ⊢
  omega

-- Two subsets of distinct vertices share at most one symbol: the symbol of the edge between
-- them.
private theorem common_eq (hw : WFG n E) {u v x y : ℕ} (huv : u ≠ v)
    (hxu : x ∈ subset E u) (hxv : x ∈ subset E v) (hyu : y ∈ subset E u)
    (hyv : y ∈ subset E v) : x = y := by
  have edge {z : ℕ} (hzu : z ∈ subset E u) (hzv : z ∈ subset E v) :
      ∃ j, ∃ hj : j < E.length, z = 2 * j + 1 ∧ (E[j] = (u, v) ∨ E[j] = (v, u)) := by
    rcases mem_subset.1 hzu with rfl | ⟨j, hj, htu, rfl⟩
    · exact absurd (vertex_mem_subset.1 hzv) (Ne.symm huv)
    rcases mem_subset.1 hzv with h | ⟨j', hj', htv, h⟩
    · omega
    obtain rfl : j = j' := by omega
    exact ⟨j, hj, rfl, eq_of_touches hw hj htu htv huv⟩
  obtain ⟨j, hj, rfl, hE⟩ := edge hxu hxv
  obtain ⟨j', hj', rfl, hE'⟩ := edge hyu hyv
  have hnd := hw.2.1
  have hsw := fun e he => (hw.2.2 e he).2.2.2
  have key : E[j] = E[j'] := by
    rcases hE with h | h <;> rcases hE' with h' | h'
    · rw [h, h']
    · exact absurd (h' ▸ List.getElem_mem hj') (by simpa [h] using hsw _ (List.getElem_mem hj))
    · exact absurd (h' ▸ List.getElem_mem hj') (by simpa [h] using hsw _ (List.getElem_mem hj))
    · rw [h, h']
  rw [(hnd.getElem_inj_iff).1 key]

-- A symbol shared by the subsets of distinct vertices `u, v < n` makes them adjacent.
private theorem adj_of_common (hw : WFG n E) {u v : Fin n} {x : ℕ} (huv : u ≠ v)
    (hxu : x ∈ subset E u) (hxv : x ∈ subset E v) :
    (HamiltonianPathUndirected.Graph ((n, E) : HamiltonianPathUndirectedInstance)).Adj u v := by
  have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
  rcases mem_subset.1 hxu with rfl | ⟨j, hj, htu, rfl⟩
  · exact absurd (vertex_mem_subset.1 hxv) (Ne.symm hne)
  rcases mem_subset.1 hxv with h | ⟨j', hj', htv, h⟩
  · omega
  obtain rfl : j = j' := by omega
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨huv, ?_⟩
  rcases eq_of_touches hw hj htu htv hne with h | h
  · exact Or.inl (h ▸ List.getElem_mem hj)
  · exact Or.inr (h ▸ List.getElem_mem hj)

private theorem sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ v ∈ Finset.range n, f v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

-- The subsets of all vertices have total size `n + 2 m`: every edge has two distinct ends below
-- `n`.
private theorem sum_length_subset (hw : WFG n E) :
    ((List.range n).map fun v => (subset E v).length).sum = n + 2 * E.length := by
  classical
  have hcount (v : ℕ) : (edgesAt E v).length =
      ∑ j ∈ Finset.range E.length, if touches (E.getD j (0, 0)) v then 1 else 0 := by
    rw [edgesAt, ← List.countP_eq_length_filter, ← Finset.card_filter]
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext j
    simp
  have hedge (j : ℕ) (hj : j < E.length) :
      ∑ v ∈ Finset.range n, (if touches (E.getD j (0, 0)) v then 1 else 0) = 2 := by
    obtain ⟨ha, hb, hab, -⟩ := hw.2.2 E[j] (List.getElem_mem hj)
    rw [← Finset.card_filter, List.getD_eq_getElem _ _ hj]
    have : (Finset.range n).filter (fun v => touches E[j] v = true) = {E[j].1, E[j].2} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, touches, Bool.or_eq_true,
        decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h | h⟩ <;> [exact Or.inl h.symm; exact Or.inr h.symm]
      · rintro (rfl | rfl) <;> simp_all
    rw [this, Finset.card_pair hab]
  rw [sum_map_range]
  simp only [length_subset, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one, hcount]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j hj => hedge j (Finset.mem_range.1 hj)]
  simp [Nat.mul_comm]

end Graph

/-! ### From a Hamiltonian path to a string -/

private def AdjN (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

open Classical in
private noncomputable def edgeIdx (E : List (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  if h : ∃ j, j < E.length ∧ (E.getD j (0, 0) = (u, v) ∨ E.getD j (0, 0) = (v, u)) then
    Classical.choose h else 0

-- The symbol of the edge between two adjacent vertices.
private noncomputable def sym (E : List (ℕ × ℕ)) (u v : ℕ) : ℕ := 2 * edgeIdx E u v + 1

private def eraseOpt (l : List ℕ) : Option ℕ → List ℕ
  | none => l
  | some a => l.erase a

-- The string of a path: the subset of each vertex, the shared edge symbols between consecutive
-- vertices written once, at the end of one block and the start of the next.
private noncomputable def build (E : List (ℕ × ℕ)) : Option ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, [v] => eraseOpt (subset E v) prev
  | prev, v :: v' :: rest =>
    (eraseOpt (subset E v) prev).erase (sym E v v') ++
      sym E v v' :: build E (some (sym E v v')) (v' :: rest)

section Forward

variable {n : ℕ} {E : List (ℕ × ℕ)}

private theorem edgeIdx_spec {u v : ℕ} (h : AdjN E u v) :
    edgeIdx E u v < E.length ∧ (E.getD (edgeIdx E u v) (0, 0) = (u, v) ∨
      E.getD (edgeIdx E u v) (0, 0) = (v, u)) := by
  have hex : ∃ j, j < E.length ∧ (E.getD j (0, 0) = (u, v) ∨ E.getD j (0, 0) = (v, u)) := by
    rcases h.2 with h | h
    · obtain ⟨j, hj, he⟩ := List.getElem_of_mem h
      exact ⟨j, hj, Or.inl (by rw [List.getD_eq_getElem _ _ hj, he])⟩
    · obtain ⟨j, hj, he⟩ := List.getElem_of_mem h
      exact ⟨j, hj, Or.inr (by rw [List.getD_eq_getElem _ _ hj, he])⟩
  simp only [edgeIdx, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem sym_mem {u v : ℕ} (h : AdjN E u v) :
    sym E u v ∈ subset E u ∧ sym E u v ∈ subset E v := by
  obtain ⟨hj, hE⟩ := edgeIdx_spec h
  have ht (x : ℕ) (hx : x = u ∨ x = v) : touches (E.getD (edgeIdx E u v) (0, 0)) x := by
    rcases hE with hE | hE <;> rw [hE] <;> simp [touches] <;> omega
  exact ⟨mem_subset.2 (Or.inr ⟨_, hj, ht u (Or.inl rfl), rfl⟩),
    mem_subset.2 (Or.inr ⟨_, hj, ht v (Or.inr rfl), rfl⟩)⟩

private theorem touches_of_adj {u v x : ℕ} (h : AdjN E u v) (hx : x = u ∨ x = v) :
    touches (E.getD (edgeIdx E u v) (0, 0)) x := by
  obtain ⟨-, hE⟩ := edgeIdx_spec h
  rcases hE with hE | hE <;> rw [hE] <;> simp [touches] <;> omega

private theorem sym_ne {p v v' : ℕ} (h₁ : AdjN E p v) (h₂ : AdjN E v v') (hp : p ≠ v') :
    sym E p v ≠ sym E v v' := by
  intro he
  have hi : edgeIdx E p v = edgeIdx E v v' := by unfold sym at he; omega
  have a := touches_of_adj h₁ (x := p) (Or.inl rfl)
  have b := touches_of_adj h₁ (x := v) (Or.inr rfl)
  have c := touches_of_adj h₂ (x := v') (Or.inr rfl)
  rw [hi] at a b
  rcases touches_three a b c with h | h | h
  · exact h₁.1 h
  · exact h₂.1 h
  · exact hp h

private theorem perm_eraseOpt {S : List ℕ} {o : Option ℕ} (h : ∀ a, o = some a → a ∈ S) :
    (o.toList ++ eraseOpt S o).Perm S := by
  cases o with
  | none => simp [eraseOpt]
  | some a => exact (List.perm_cons_erase (h a rfl)).symm

private theorem mem_eraseOpt {S : List ℕ} {o : Option ℕ} {x : ℕ} (hx : x ∈ S) (hne : o ≠ some x) :
    x ∈ eraseOpt S o := by
  cases o with
  | none => exact hx
  | some a => exact (List.mem_erase_of_ne fun h => hne (by rw [h])).2 hx

private theorem subset_eraseOpt {S : List ℕ} {o : Option ℕ} : eraseOpt S o ⊆ S := by
  cases o with
  | none => exact fun _ h => h
  | some a => exact List.erase_subset

private def PrevOK (E : List (ℕ × ℕ)) (prev : Option ℕ) (v : ℕ) (Q : List ℕ) : Prop :=
  prev = none ∨ ∃ p, p ∉ Q ∧ AdjN E p v ∧ prev = some (sym E p v)

private theorem prev_mem {prev : Option ℕ} {v : ℕ} {Q : List ℕ} (h : PrevOK E prev v Q) :
    ∀ a, prev = some a → a ∈ subset E v := by
  rintro a rfl
  rcases h with h | ⟨p, -, hp, h⟩
  · cases h
  · cases h
    exact (sym_mem hp).2

-- Along a path `v :: rest` started after the edge symbol `prev`: every subset of a vertex of the
-- path is a block of `prev ++ build prev (v :: rest)`, this string has the total size of the
-- subsets minus one per edge of the path, and its symbols come from these subsets.
private theorem build_spec : ∀ (rest : List ℕ) (v : ℕ) (prev : Option ℕ),
    (v :: rest).Nodup → (v :: rest).IsChain (AdjN E) → PrevOK E prev v (v :: rest) →
      (∀ u ∈ v :: rest, ∃ b, b <:+: prev.toList ++ build E prev (v :: rest) ∧
        b.Perm (subset E u)) ∧
      (prev.toList ++ build E prev (v :: rest)).length + rest.length =
        ((v :: rest).map fun u => (subset E u).length).sum ∧
      ∀ x ∈ build E prev (v :: rest), ∃ u ∈ v :: rest, x ∈ subset E u := by
  intro rest
  induction rest with
  | nil =>
    intro v prev _ _ hp
    have hperm := perm_eraseOpt (prev_mem hp)
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [List.mem_singleton] at hu
      subst hu
      exact ⟨_, List.infix_refl _, hperm⟩
    · simp [build, hperm.length_eq]
    · intro x hx
      exact ⟨v, List.mem_singleton_self v, subset_eraseOpt hx⟩
  | cons v' rest ih =>
    intro v prev hnd hch hp
    rw [List.isChain_cons_cons] at hch
    have hnd' := hnd.of_cons
    have hvv : v ∉ v' :: rest := (List.nodup_cons.1 hnd).1
    obtain ⟨hs₁, hs₂⟩ := sym_mem hch.1
    have hp' : PrevOK E (some (sym E v v')) v' (v' :: rest) := Or.inr ⟨v, hvv, hch.1, rfl⟩
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih v' _ hnd' hch.2 hp'
    set s := sym E v v'
    have hne : prev ≠ some s := by
      rcases hp with h | ⟨p, hpQ, hpv, h⟩
      · rw [h]; simp
      · rw [h]
        intro he
        exact sym_ne hpv hch.1 (fun h => hpQ (by simp [h]))
          (Option.some.inj he)
    have hsm : s ∈ eraseOpt (subset E v) prev := mem_eraseOpt hs₁ hne
    have hbuild : build E prev (v :: v' :: rest) =
        (eraseOpt (subset E v) prev).erase s ++ s :: build E (some s) (v' :: rest) := rfl
    have hsplit : prev.toList ++ build E prev (v :: v' :: rest) =
        (prev.toList ++ ((eraseOpt (subset E v) prev).erase s ++ [s])) ++
          build E (some s) (v' :: rest) := by
      rw [hbuild]; simp
    have hblock : (prev.toList ++ ((eraseOpt (subset E v) prev).erase s ++ [s])).Perm
        (subset E v) := by
      refine List.Perm.trans ?_ (perm_eraseOpt (prev_mem hp))
      refine List.Perm.append_left _ ?_
      exact (List.perm_append_comm.trans (List.perm_cons_erase hsm).symm)
    have htail : (some s).toList ++ build E (some s) (v' :: rest) <:+:
        prev.toList ++ build E prev (v :: v' :: rest) := by
      rw [hbuild]
      refine List.IsSuffix.isInfix ?_
      exact ⟨prev.toList ++ (eraseOpt (subset E v) prev).erase s, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨_, by rw [hsplit]; exact (List.prefix_append _ _).isInfix, hblock⟩
      · obtain ⟨b, hb, hbp⟩ := ih₁ u hu
        exact ⟨b, hb.trans htail, hbp⟩
    · have hl := hblock.length_eq
      have hl' : ((eraseOpt (subset E v) prev).erase s).length + 1 =
          (eraseOpt (subset E v) prev).length := by
        rw [List.length_erase_of_mem hsm]
        have := List.length_pos_of_mem hsm
        omega
      have hwl : (prev.toList ++ build E prev (v :: v' :: rest)).length =
          prev.toList.length + ((eraseOpt (subset E v) prev).erase s).length + 1 +
            (build E (some s) (v' :: rest)).length := by
        rw [hsplit]; simp only [List.length_append, List.length_singleton]; omega
      simp only [List.length_append, List.length_singleton] at hl
      simp only [Option.toList_some, List.length_append, List.length_singleton,
        List.map_cons, List.sum_cons] at ih₂
      simp only [hwl, List.length_cons, List.map_cons, List.sum_cons]
      omega
    · intro x hx
      rw [hbuild, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact ⟨v, List.mem_cons_self .., subset_eraseOpt (List.erase_subset hx)⟩
      · exact ⟨v, List.mem_cons_self .., hs₁⟩
      · obtain ⟨u, hu, hxu⟩ := ih₃ x hx
        exact ⟨u, List.mem_cons_of_mem _ hu, hxu⟩

-- A Hamiltonian path gives a string of length `2 m + 1` containing every subset as a block,
-- over the symbols of the subsets.
private theorem string_of_path (hw : WFG n E)
    (hf : HamiltonianPathUndirectedFeasible ((n, E) : HamiltonianPathUndirectedInstance)) :
    ∃ w : List ℕ, w.length = 2 * E.length + 1 ∧
      (∀ v < n, ∃ b, b <:+: w ∧ b.Perm (subset E v)) ∧
      ∀ x ∈ w, ∃ u < n, x ∈ subset E u := by
  obtain ⟨path, hnd, hlen, hall, hadj⟩ := hf
  change List (Fin n) at path
  set Q := path.map Fin.val with hQ
  have hQnd : Q.Nodup := hnd.map Fin.val_injective
  have hperm : Q.Perm (List.range n) := by
    rw [← List.map_coe_finRange_eq_range, hQ]
    refine List.Perm.map _ ?_
    exact (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).2
      fun a => ⟨fun _ => List.mem_finRange a, fun _ => hall a⟩
  have hchain : Q.IsChain (AdjN E) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [hQ, List.length_map] at hi
    have h := hadj i hi
    rw [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at h
    simp only [hQ, List.getElem_map]
    exact ⟨fun he => h.1 (Fin.ext he), h.2⟩
  have hn : 0 < n := hw.1
  obtain ⟨v, rest, hvr⟩ : ∃ v rest, Q = v :: rest := by
    cases hq : Q with
    | nil => have := hperm.length_eq; simp [hq] at this; omega
    | cons v rest => exact ⟨v, rest, rfl⟩
  rw [hvr] at hQnd hchain hperm
  obtain ⟨h₁, h₂, h₃⟩ := build_spec rest v none hQnd hchain (Or.inl rfl)
  have hsum : ((v :: rest).map fun u => (subset E u).length).sum = n + 2 * E.length := by
    rw [(hperm.map _).sum_eq]
    exact sum_length_subset hw
  have hrest : rest.length + 1 = n := by
    have := hperm.length_eq
    simp at this
    omega
  refine ⟨build E none (v :: rest), ?_, ?_, ?_⟩
  · simp only [Option.toList_none, List.nil_append] at h₂
    omega
  · intro u hu
    simpa using h₁ u (hperm.mem_iff.2 (List.mem_range.2 hu))
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := h₃ x hx
    exact ⟨u, List.mem_range.1 (hperm.mem_iff.1 hu), hxu⟩

-- A graph with a Hamiltonian path has at most `2 m + 1` vertices: the vertex symbols are
-- distinct and all lie in the string of the path.
private theorem le_of_path (hw : WFG n E)
    (hf : HamiltonianPathUndirectedFeasible ((n, E) : HamiltonianPathUndirectedInstance)) :
    n ≤ 2 * E.length + 1 := by
  obtain ⟨w, hlen, hblk, -⟩ := string_of_path hw hf
  have hsub : (List.range n).map (2 * ·) ⊆ w := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, hbp⟩ := hblk v (List.mem_range.1 hv)
    exact hb.subset (hbp.mem_iff.2 (List.mem_cons_self ..))
  have hnd : ((List.range n).map (2 * ·)).Nodup :=
    List.nodup_range.map fun a b (h : 2 * a = 2 * b) => by omega
  have := (hnd.subperm hsub).length_le
  simp at this
  omega

end Forward

/-! ### From a string to a Hamiltonian path -/

section Backward

variable {n : ℕ} {E : List (ℕ × ℕ)} {w : List ℕ}

-- `S` occupies the block of `w` of length `|S|` starting at position `a`.
private def Blk (w : List ℕ) (a : ℕ) (S : List ℕ) : Prop :=
  a + S.length ≤ w.length ∧ ((w.drop a).take S.length).Perm S

private theorem blk_of_infix {b S : List ℕ} (hb : b <:+: w) (hp : b.Perm S) :
    ∃ a, Blk w a S := by
  obtain ⟨s, t, rfl⟩ := hb
  refine ⟨s.length, ?_, ?_⟩
  · rw [← hp.length_eq]; simp
  · rw [← hp.length_eq]; simpa using hp

private theorem blk_get {a p : ℕ} {S : List ℕ} (h : Blk w a S) (hap : a ≤ p)
    (hp : p < a + S.length) : ∃ x ∈ S, w[p]? = some x := by
  have hi : p - a < ((w.drop a).take S.length).length := by
    simp only [List.length_take, List.length_drop]; have := h.1; omega
  refine ⟨_, h.2.subset (List.getElem_mem hi), ?_⟩
  rw [← List.getElem?_eq_getElem hi, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
    Nat.add_sub_cancel' hap]

-- Two positions of one block hold different symbols.
private theorem blk_ne {a p p' x x' : ℕ} {S : List ℕ} (hS : S.Nodup) (h : Blk w a S)
    (hap : a ≤ p) (hpp : p < p') (hp' : p' < a + S.length) (hx : w[p]? = some x)
    (hx' : w[p']? = some x') : x ≠ x' := by
  rintro rfl
  have hnd := (h.2.nodup_iff.2 hS)
  have hlen : p' - a < ((w.drop a).take S.length).length := by
    simp only [List.length_take, List.length_drop]; have := h.1; omega
  refine List.nodup_iff_getElem?_ne_getElem?.1 hnd (p - a) (p' - a) (by omega) hlen ?_
  rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' hap,
    List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
    Nat.add_sub_cancel' (by omega : a ≤ p'), hx, hx']

-- If the block of `u` starts no later than that of `v ≠ u`, it ends at most one position after
-- the start of `v`: two shared positions would hold two different symbols common to `S_u` and
-- `S_v`, and a block of length one holds only the vertex symbol `2 v`.
private theorem end_le (hw : WFG n E) {a : ℕ → ℕ} {u v : ℕ}
    (hbu : Blk w (a u) (subset E u)) (hbv : Blk w (a v) (subset E v)) (huv : u ≠ v)
    (hle : a u ≤ a v) : a u + (subset E u).length ≤ a v + 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hxu, hx⟩ := blk_get hbu hle (by omega)
  obtain ⟨x', hxu', hx'⟩ := blk_get hbu (by omega : a u ≤ a v + 1) (by omega)
  have hne := blk_ne (subset_nodup u) hbu hle (Nat.lt_succ_self _) (by omega) hx hx'
  have hv1 : 1 ≤ (subset E v).length := by simp [subset]
  obtain ⟨y, hyv, hy⟩ := blk_get hbv le_rfl (by omega)
  rw [hx] at hy
  cases hy
  by_cases h2 : 2 ≤ (subset E v).length
  · obtain ⟨y', hyv', hy'⟩ := blk_get hbv (by omega : a v ≤ a v + 1) (by omega)
    rw [hx'] at hy'
    cases hy'
    exact hne (common_eq hw huv hxu hyv hxu' hyv')
  · have hnil : edgesAt E v = [] := by
      rw [← List.length_eq_zero_iff]; rw [length_subset] at h2; omega
    have : x = 2 * v := by simpa [subset, hnil] using hyv
    subst this
    exact huv (vertex_mem_subset.1 hxu)

open Classical in
-- Along blocks of distinct vertices sorted by start, the subsets have total size at most the
-- length of `w` minus the start of the first block plus one per consecutive pair, with one less
-- unless every consecutive pair of blocks overlaps.
private theorem chain_bound (hw : WFG n E) {a : ℕ → ℕ}
    (hb : ∀ v : Fin n, Blk w (a v) (subset E v)) : ∀ (rest : List (Fin n)) (x : Fin n),
      (x :: rest).Nodup → (x :: rest).IsChain (fun u v : Fin n => a u ≤ a v) →
        ((x :: rest).map fun u : Fin n => (subset E u).length).sum +
          (if (x :: rest).IsChain (fun u v : Fin n => a v < a u + (subset E u).length) then 0
            else 1) + a x ≤ w.length + rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro x _ _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.isChain_singleton,
      ↓reduceIte, List.length_nil]
    have := (hb x).1
    omega
  | cons y rest ih =>
    intro x hnd hch
    rw [List.isChain_cons_cons] at hch
    have hxy : (x : ℕ) ≠ y := fun h => (List.nodup_cons.1 hnd).1 (by
      rw [Fin.ext h]; exact List.mem_cons_self ..)
    have hih := ih y hnd.of_cons hch.2
    have hend := end_le hw (hb x) (hb y) hxy hch.1
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.isChain_cons_cons] at hih ⊢
    split_ifs at hih ⊢ <;> simp_all <;> omega

-- A string meeting the bound `2 m + 1` with every subset as a block gives a Hamiltonian path:
-- the vertices in the order of the starts of their blocks.
private theorem path_of_string (hw : WFG n E) (hf : ConsecutiveSetsFeasible (inst n E)) :
    HamiltonianPathUndirectedFeasible ((n, E) : HamiltonianPathUndirectedInstance) := by
  classical
  obtain ⟨w, hlen, -, hS⟩ := hf
  change w.length ≤ 2 * E.length + 1 at hlen
  have hex : ∀ v : Fin n, ∃ a, Blk w a (subset E v) := fun v => by
    obtain ⟨b, hb, hbp⟩ := hS (subset E v) (List.mem_map.2 ⟨v, List.mem_range.2 v.2, rfl⟩)
    exact blk_of_infix hb hbp
  choose a' ha' using hex
  let a : ℕ → ℕ := fun v => if h : v < n then a' ⟨v, h⟩ else 0
  have hb : ∀ v : Fin n, Blk w (a v) (subset E v) := fun v => by
    simpa [a, v.2] using ha' v
  let Q := (List.finRange n).mergeSort fun u v => decide (a u ≤ a v)
  have hQp : Q.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hQnd : Q.Nodup := hQp.nodup_iff.2 (List.nodup_finRange n)
  have hQs : Q.IsChain fun u v : Fin n => a u ≤ a v := by
    have := (List.pairwise_mergeSort (le := fun u v : Fin n => decide (a u ≤ a v))
      (fun _ _ _ h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega)
      (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (List.finRange n)).isChain
    exact this.imp fun _ _ h => by simpa using h
  have hsum : (Q.map fun u : Fin n => (subset E u).length).sum = n + 2 * E.length := by
    rw [(hQp.map _).sum_eq, ← sum_length_subset hw, ← List.map_coe_finRange_eq_range,
      List.map_map]
    rfl
  have hQlen : Q.length = n := by rw [hQp.length_eq, List.length_finRange]
  have hn : 0 < n := hw.1
  have hov : Q.IsChain fun u v : Fin n => a v < a u + (subset E u).length := by
    obtain ⟨x, rest, hxr⟩ : ∃ x rest, Q = x :: rest := by
      cases hq : Q with
      | nil => rw [hq] at hQlen; simp at hQlen; omega
      | cons x rest => exact ⟨x, rest, rfl⟩
    have := chain_bound hw hb rest x (hxr ▸ hQnd) (hxr ▸ hQs)
    rw [← hxr, hsum] at this
    have hr : rest.length + 1 = n := by
      have := congrArg List.length hxr; simp only [List.length_cons] at this; omega
    by_contra hc
    rw [ite_eq_right hc] at this
    omega
  refine ⟨Q, hQnd, hQlen, fun v => hQp.mem_iff.2 (List.mem_finRange v), fun j hj => ?_⟩
  have h₁ := List.isChain_iff_getElem.1 hQs j hj
  have h₂ := List.isChain_iff_getElem.1 hov j hj
  have hne : Q[j] ≠ Q[j + 1] := fun h => by
    have := (hQnd.getElem_inj_iff).1 h
    omega
  have hne' : (Q[j] : ℕ) ≠ Q[j + 1] := fun h => hne (Fin.ext h)
  have hv1 : 1 ≤ (subset E Q[j + 1]).length := by simp [subset]
  obtain ⟨z, hz, hzw⟩ := blk_get (hb Q[j]) h₁ h₂
  obtain ⟨z', hz', hzw'⟩ := blk_get (hb Q[j + 1]) le_rfl (by omega)
  rw [hzw] at hzw'
  cases hzw'
  exact adj_of_common hw hne hz hz'

end Backward

/-! ### Correctness of the instance -/

section Correct

variable {n : ℕ} {E : List (ℕ × ℕ)}

private theorem wellFormed_inst (hn : n ≤ 2 * E.length + 1) : WellFormed (inst n E) := by
  refine ⟨fun S hS => ?_, by simp [inst]⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hS
  refine ⟨subset_nodup v, fun x hx => ?_⟩
  change x < 4 * E.length + 3
  have := List.mem_range.1 hv
  rcases mem_subset.1 hx with rfl | ⟨j, hj, -, rfl⟩ <;> omega

private theorem feasible_iff (hw : WFG n E) (hn : n ≤ 2 * E.length + 1) :
    HamiltonianPathUndirectedFeasible ((n, E) : HamiltonianPathUndirectedInstance) ↔
      ConsecutiveSetsFeasible (inst n E) := by
  refine ⟨fun hf => ?_, path_of_string hw⟩
  obtain ⟨w, hlen, hblk, hsym⟩ := string_of_path hw hf
  refine ⟨w, by simp [inst, hlen], fun x hx => ?_, fun S hS => ?_⟩
  · obtain ⟨u, hu, hxu⟩ := hsym x hx
    change x < 4 * E.length + 3
    rcases mem_subset.1 hxu with rfl | ⟨j, hj, -, rfl⟩ <;> omega
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hS
    exact hblk v (List.mem_range.1 hv)

end Correct

/-! ### The machine -/

section Writing

open Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- The input is the encoding of `(n, E)`: a frame holding the bits of `n`, then one frame per
-- edge holding the encoding of a pair. Every test below reads values through `decodeNat`, so it
-- only depends on the decoded instance.
private def nBits (y : List Bool) : List Bool := firstFrame y
private def eBits (y : List Bool) : List Bool := afterFrame y
private def edge (y : List Bool) (j : ℕ) : List Bool := frameAt (encodeNat j) (eBits y)
private def isEdge (y : List Bool) (j : ℕ) : Bool := frameLt (encodeNat j) (eBits y)

-- Whether the pair in `p` has an end of value `decodeNat c`.
private def touchesB (p c : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat c) || decide (decodeNat (afterFrame p) = decodeNat c)

-- Whether two pairs are equal or reversed.
private def clashB (p q : List Bool) : Bool :=
  (decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
      decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) ||
    (decide (decodeNat (firstFrame p) = decodeNat (afterFrame q)) &&
      decide (decodeNat (afterFrame p) = decodeNat (firstFrame q)))

-- Whether a pair has an end of value at least `decodeNat c`, or is a loop.
private def badB (p c : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame p) < decodeNat c) &&
    decide (decodeNat (afterFrame p) < decodeNat c) &&
    !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p)))

-- One `true` per violation of well-formedness among the edges.
private def clashOut (y : List Bool) (j j' : ℕ) : List Bool :=
  if isEdge y j' && !decide (j = j') && clashB (edge y j) (edge y j') then [true] else []

private def violAt (y : List Bool) (j : ℕ) : List Bool :=
  if isEdge y j then
    (if badB (edge y j) (nBits y) then [true] else []) ++
      (List.range (eBits y).length).flatMap (clashOut y j)
  else []

private def viol (y : List Bool) : List Bool := (List.range (eBits y).length).flatMap (violAt y)

-- The number `m` of edges in unary and in binary.
private def mU (y : List Bool) : List Bool :=
  (List.range (eBits y).length).flatMap fun j => if isEdge y j then [false] else []

private def mBits (y : List Bool) : List Bool := encodeNat (mU y).length

-- The input is accepted when it decodes, `0 < n`, `n ≤ 2 m + 1` and no edge violates
-- well-formedness.
private def check (y : List Bool) : Bool :=
  (bitDecode (α := HamiltonianPathUndirectedInstance) y).isSome &&
    decide (decodeNat [] < decodeNat (nBits y)) &&
    !decide (decodeNat (true :: mBits y) < decodeNat (nBits y)) && (viol y).isEmpty

-- The bits of `2 v` from those of `v`.
private def vsym (p : List Bool) : List Bool := if p.isEmpty then [] else false :: p

private def edgeSyms (y : List Bool) (v : ℕ) : List Bool :=
  (List.range (eBits y).length).flatMap fun j =>
    if isEdge y j && touchesB (edge y j) (encodeNat v) then delimit (true :: encodeNat j) else []

private def subsetOut (y : List Bool) (v : ℕ) : List Bool :=
  if decide (decodeNat (encodeNat v) < decodeNat (nBits y)) then
    delimit (delimit (vsym (encodeNat v)) ++ edgeSyms y v) else []

private def subsetsBits (y : List Bool) : List Bool :=
  (List.range (mU y ++ mU y ++ [false]).length).flatMap (subsetOut y)

private def writer (y : List Bool) : List Bool :=
  delimit (true :: true :: mBits y) ++ (delimit (subsetsBits y) ++ (true :: mBits y))

private def noInst : ConsecutiveSetsInstance := (0, [], 0)

private def reduce (y : List Bool) : List Bool :=
  if check y then writer y else bitEncode noInst

/-! #### Polynomial time -/

private theorem polyIdx : IsPolyTime fun s : List Bool => encodeNat (firstFrame s).length := by
  simpa using (PolyCount.length polyFirstFrame).binary

private theorem polyTouchesB {p c : List Bool → List Bool} (hp : IsPolyTime p)
    (hc : IsPolyTime c) : IsPolyTime fun s => touchesB (p s) (c s) :=
  IsPolyTime.combine Bool.or (polyNatEq (hp.comp polyFirstFrame) hc)
    (polyNatEq (hp.comp polyAfterFrame) hc)

private theorem polyClashB {p q : List Bool → List Bool} (hp : IsPolyTime p)
    (hq : IsPolyTime q) : IsPolyTime fun s => clashB (p s) (q s) :=
  IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyNatEq (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
      (polyNatEq (hp.comp polyAfterFrame) (hq.comp polyAfterFrame)))
    (IsPolyTime.combine Bool.and (polyNatEq (hp.comp polyFirstFrame) (hq.comp polyAfterFrame))
      (polyNatEq (hp.comp polyAfterFrame) (hq.comp polyFirstFrame)))

private theorem polyBadB {p c : List Bool → List Bool} (hp : IsPolyTime p)
    (hc : IsPolyTime c) : IsPolyTime fun s => badB (p s) (c s) :=
  polyNotB (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyNatLt (hp.comp polyFirstFrame) hc)
      (polyNatLt (hp.comp polyAfterFrame) hc))
    (polyNotB (polyNatEq (hp.comp polyFirstFrame) (hp.comp polyAfterFrame))))

-- `y` and an index `j` read from a loop input `s = δ(0^j) y`.
private theorem polyEdgeAt {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => edge (g (afterFrame s)) (firstFrame s).length :=
  polyFrameAt polyIdx (polyAfterFrame.comp (hg.comp polyAfterFrame))

private theorem polyIsEdgeAt {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => isEdge (g (afterFrame s)) (firstFrame s).length :=
  polyFrameLt polyIdx (polyAfterFrame.comp (hg.comp polyAfterFrame))

private theorem polyEBitsLen {g : List Bool → List Bool} (hg : IsPolyTime g) :
    PolyCount fun s => (eBits (g s)).length :=
  PolyCount.length (hg.comp polyAfterFrame)

private theorem polyMU : IsPolyTime mU := by
  have h := polyIte (polyIsEdgeAt polyId) (polyConst [false]) (polyConst [])
  exact polyFlatMapRange (polyEBitsLen polyId) (by simpa [isEdge] using h)

private theorem polyMBits : IsPolyTime mBits := by
  unfold mBits; simpa using (PolyCount.length polyMU).binary

private theorem polyViol : IsPolyTime viol := by
  -- the inner loop, on `s' = δ(0^j') δ(0^j) y`
  have hclash : IsPolyTime fun s : List Bool =>
      clashOut (afterFrame (afterFrame s)) (firstFrame (afterFrame s)).length
        (firstFrame s).length := by
    have hj := polyAfterFrame.comp polyIdx
    have hc := IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (polyIsEdgeAt polyAfterFrame)
        (polyNotB (polyNatEq hj polyIdx)))
      (polyClashB (polyAfterFrame.comp (polyEdgeAt polyId)) (polyEdgeAt polyAfterFrame))
    have h := polyIte hc (polyConst [true]) (polyConst [])
    simpa [clashOut, Function.comp_def, decode_encodeNat] using h
  have hinner : IsPolyTime fun s : List Bool =>
      (List.range (eBits (afterFrame s)).length).flatMap
        (clashOut (afterFrame s) (firstFrame s).length) :=
    polyFlatMapRange (polyEBitsLen polyAfterFrame) hclash
  have hbad := polyBadB (polyEdgeAt polyId) (polyAfterFrame.comp polyFirstFrame)
  have hbody := polyIte (polyIsEdgeAt polyId)
    (polyAppend (polyIte hbad (polyConst [true]) (polyConst [])) hinner) (polyConst [])
  exact polyFlatMapRange (polyEBitsLen polyId) (by unfold violAt nBits; convert hbody using 1; rfl)

private theorem polyCheck : IsPolyTime check := by
  have hdec := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _
    polyId
  have h := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and hdec (polyNatLt (polyConst []) polyFirstFrame))
      (polyNotB (polyNatLt (polyAppend (polyConst [true]) polyMBits) polyFirstFrame)))
    (polyViol.comp polyIsEmpty)
  unfold check nBits
  convert h using 1
  rfl

private theorem polyVsym {p : List Bool → List Bool} (hp : IsPolyTime p) :
    IsPolyTime fun s => vsym (p s) := by
  have h := polyIte (hp.comp polyIsEmpty) (polyConst []) (polyAppend (polyConst [false]) hp)
  simpa [vsym, Function.comp_def] using h

private theorem polyWriter : IsPolyTime writer := by
  have hsym : IsPolyTime fun s : List Bool =>
      (if isEdge (afterFrame (afterFrame s)) (firstFrame s).length &&
          touchesB (edge (afterFrame (afterFrame s)) (firstFrame s).length)
            (encodeNat (firstFrame (afterFrame s)).length) then
        delimit (true :: encodeNat (firstFrame s).length) else []) := by
    have hc := IsPolyTime.combine Bool.and (polyIsEdgeAt polyAfterFrame)
      (polyTouchesB (polyEdgeAt polyAfterFrame) (polyAfterFrame.comp polyIdx))
    have h := polyIte hc ((polyAppend (polyConst [true]) polyIdx).comp polyDelimit)
      (polyConst [])
    simpa [Function.comp_def] using h
  have hedges : IsPolyTime fun s : List Bool =>
      edgeSyms (afterFrame s) (firstFrame s).length :=
    polyFlatMapRange (polyEBitsLen polyAfterFrame) hsym
  have hsub : IsPolyTime fun s : List Bool => subsetOut (afterFrame s) (firstFrame s).length := by
    have h := polyIte (polyNatLt polyIdx (polyAfterFrame.comp polyFirstFrame))
      ((polyPack (polyVsym polyIdx) hedges).comp polyDelimit) (polyConst [])
    simpa [subsetOut, nBits, Function.comp_def] using h
  have hsubs : IsPolyTime subsetsBits :=
    polyFlatMapRange (PolyCount.length (polyAppend (polyAppend polyMU polyMU)
      (polyConst [false]))) hsub
  have hK : IsPolyTime fun y => true :: mBits y := by
    simpa using polyAppend (polyConst [true]) polyMBits
  have hS : IsPolyTime fun y => true :: true :: mBits y := by
    simpa using polyAppend (polyConst [true]) hK
  exact polyPack hS (polyPack hsubs hK)

private theorem polyReduce : IsPolyTime reduce :=
  polyIte polyCheck polyWriter (polyConst _)

end Writing

/-! #### What the machine computes -/

section Spec

open Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

variable {y : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}

private theorem flatMap_range_lt {β : Type} (K m : ℕ) (hm : m ≤ K) (F : ℕ → List β) :
    ((List.range K).flatMap fun j => if j < m then F j else []) = (List.range m).flatMap F := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [List.range_add, List.flatMap_append]
  have htail : ((List.range r).map (m + ·)).flatMap (fun j => if j < m then F j else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hj
    simp
  rw [htail, List.append_nil]
  exact List.flatMap_congr fun j hj => by simp [List.mem_range.mp hj]

private theorem flatMap_filter {β : Type} (l : List ℕ) (p : ℕ → Bool) (F : ℕ → List β) :
    (l.filter p).flatMap F = l.flatMap fun j => if p j then F j else [] := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

private theorem fields (hdec : bitDecode (α := HamiltonianPathUndirectedInstance) y = some (n, E)) :
    decodeNat (nBits y) = n ∧ bitDecode (α := List (ℕ × ℕ)) (eBits y) = some E := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hdec
  exact ⟨Option.some.inj (h₁ : some (decodeNat (firstFrame y)) = some n), h₂⟩

private theorem isEdge_eq (hE : bitDecode (α := List (ℕ × ℕ)) (eBits y) = some E) (j : ℕ) :
    isEdge y j = decide (j < E.length) := by
  rw [isEdge, frameLt_decode hE, decode_encodeNat]

private theorem edge_fields (hE : bitDecode (α := List (ℕ × ℕ)) (eBits y) = some E) {j : ℕ}
    (hj : j < E.length) :
    decodeNat (firstFrame (edge y j)) = (E.getD j (0, 0)).1 ∧
      decodeNat (afterFrame (edge y j)) = (E.getD j (0, 0)).2 := by
  have h := frameAt_decode hE (j := encodeNat j) (by rwa [decode_encodeNat])
  have h' : bitDecode (α := ℕ × ℕ) (edge y j) = some (E.getD j (0, 0)) := by
    rw [edge, List.getD_eq_getElem _ _ hj]
    simpa only [decode_encodeNat] using h
  generalize E.getD j (0, 0) = e at h' ⊢
  obtain ⟨a, b⟩ := e
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h'
  exact ⟨Option.some.inj (h₁ : some (decodeNat _) = some a),
    Option.some.inj (h₂ : some (decodeNat _) = some b)⟩

private theorem length_mU (hE : bitDecode (α := List (ℕ × ℕ)) (eBits y) = some E) :
    (mU y).length = E.length := by
  unfold mU
  simp only [isEdge_eq hE, decide_eq_true_eq]
  rw [flatMap_range_lt _ _ (decoded_list_length_le hE)]
  simp

private theorem decode_true_mBits (hE : bitDecode (α := List (ℕ × ℕ)) (eBits y) = some E) :
    decodeNat (true :: mBits y) = 2 * E.length + 1 := by
  rw [mBits, length_mU hE, ← Cslib.Complexity.Karp.Emit3.encodeNat_bit1, decode_encodeNat]

-- Well-formedness of the edges, read through their indices.
private theorem edges_wf_iff : (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ↔
    (∀ j < E.length, (E.getD j (0, 0)).1 < n ∧ (E.getD j (0, 0)).2 < n ∧
        (E.getD j (0, 0)).1 ≠ (E.getD j (0, 0)).2) ∧
      ∀ j < E.length, ∀ j' < E.length, j ≠ j' →
        ¬(((E.getD j (0, 0)).1 = (E.getD j' (0, 0)).1 ∧
            (E.getD j (0, 0)).2 = (E.getD j' (0, 0)).2) ∨
          ((E.getD j (0, 0)).1 = (E.getD j' (0, 0)).2 ∧
            (E.getD j (0, 0)).2 = (E.getD j' (0, 0)).1)) := by
  constructor
  · rintro ⟨hnd, hall⟩
    refine ⟨fun j hj => ?_, fun j hj j' hj' hne h => ?_⟩
    · rw [List.getD_eq_getElem _ _ hj]
      exact (hall _ (List.getElem_mem hj)).2.2.1 |> fun h => ⟨(hall _ (List.getElem_mem hj)).1,
        (hall _ (List.getElem_mem hj)).2.1, h⟩
    · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hne ((hnd.getElem_inj_iff).1 (Prod.ext h₁ h₂))
      · refine (hall _ (List.getElem_mem hj')).2.2.2 ?_
        have : (E[j'].2, E[j'].1) = E[j] := Prod.ext h₁.symm h₂.symm
        rw [this]
        exact List.getElem_mem hj
  · rintro ⟨hb, hc⟩
    refine ⟨List.nodup_iff_injective_get.2 fun i k hik => ?_, fun e he => ?_⟩
    · by_contra hne
      have hne' : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
      refine hc i i.2 k k.2 hne' (Or.inl ?_)
      rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ k.2]
      have : E[(i : ℕ)] = E[(k : ℕ)] := hik
      rw [this]
      exact ⟨rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hbj := hb j hj
      rw [List.getD_eq_getElem _ _ hj] at hbj
      refine ⟨hbj.1, hbj.2.1, hbj.2.2, fun hsw => ?_⟩
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hsw
      by_cases hjk : j = k
      · subst hjk
        exact hbj.2.2 (congrArg Prod.fst hke)
      · refine hc j hj k hk hjk (Or.inr ?_)
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk, hke]
        exact ⟨rfl, rfl⟩

private theorem viol_eq_nil_iff
    (hdec : bitDecode (α := HamiltonianPathUndirectedInstance) y = some (n, E)) :
    viol y = [] ↔
      (∀ j < E.length, (E.getD j (0, 0)).1 < n ∧ (E.getD j (0, 0)).2 < n ∧
          (E.getD j (0, 0)).1 ≠ (E.getD j (0, 0)).2) ∧
        ∀ j < E.length, ∀ j' < E.length, j ≠ j' →
          ¬(((E.getD j (0, 0)).1 = (E.getD j' (0, 0)).1 ∧
              (E.getD j (0, 0)).2 = (E.getD j' (0, 0)).2) ∨
            ((E.getD j (0, 0)).1 = (E.getD j' (0, 0)).2 ∧
              (E.getD j (0, 0)).2 = (E.getD j' (0, 0)).1)) := by
  obtain ⟨hn, hE⟩ := fields hdec
  have hle := decoded_list_length_le hE
  have hclash (j j' : ℕ) (hj : j < E.length) : clashOut y j j' = [] ↔
      (j' < E.length → j ≠ j' →
        ¬(((E.getD j (0, 0)).1 = (E.getD j' (0, 0)).1 ∧
            (E.getD j (0, 0)).2 = (E.getD j' (0, 0)).2) ∨
          ((E.getD j (0, 0)).1 = (E.getD j' (0, 0)).2 ∧
            (E.getD j (0, 0)).2 = (E.getD j' (0, 0)).1))) := by
    by_cases hj' : j' < E.length
    · obtain ⟨a₁, a₂⟩ := edge_fields hE hj
      obtain ⟨b₁, b₂⟩ := edge_fields hE hj'
      simp [clashOut, isEdge_eq hE, hj', clashB, a₁, a₂, b₁, b₂]
    · simp [clashOut, isEdge_eq hE, hj']
  have hat (j : ℕ) : violAt y j = [] ↔ (j < E.length →
      ((E.getD j (0, 0)).1 < n ∧ (E.getD j (0, 0)).2 < n ∧
        (E.getD j (0, 0)).1 ≠ (E.getD j (0, 0)).2) ∧
      ∀ j' < E.length, j ≠ j' →
        ¬(((E.getD j (0, 0)).1 = (E.getD j' (0, 0)).1 ∧
            (E.getD j (0, 0)).2 = (E.getD j' (0, 0)).2) ∨
          ((E.getD j (0, 0)).1 = (E.getD j' (0, 0)).2 ∧
            (E.getD j (0, 0)).2 = (E.getD j' (0, 0)).1))) := by
    by_cases hj : j < E.length
    · obtain ⟨a₁, a₂⟩ := edge_fields hE hj
      simp only [violAt, isEdge_eq hE, hj, decide_true, ↓reduceIte, List.append_eq_nil_iff,
        List.flatMap_eq_nil_iff, List.mem_range, hclash j _ hj, forall_const]
      have hb : badB (edge y j) (nBits y) = !(decide ((E.getD j (0, 0)).1 < n) &&
          decide ((E.getD j (0, 0)).2 < n) &&
            !decide ((E.getD j (0, 0)).1 = (E.getD j (0, 0)).2)) := by
        simp only [badB, a₁, a₂, hn]
      rw [hb]
      constructor
      · rintro ⟨h₁, h₂⟩
        refine ⟨by simpa [and_assoc] using h₁, fun j' hj' => h₂ j' (by omega) hj'⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨by simpa [and_assoc] using h₁, fun j' _ hj' => h₂ j' hj'⟩
    · simp [violAt, isEdge_eq hE, hj]
  unfold viol
  rw [List.flatMap_eq_nil_iff]
  simp only [List.mem_range, hat]
  constructor
  · intro h
    exact ⟨fun j hj => (h j (by omega) hj).1, fun j hj => (h j (by omega) hj).2⟩
  · rintro ⟨h₁, h₂⟩ j _ hj
    exact ⟨h₁ j hj, h₂ j hj⟩

private theorem check_iff
    (hdec : bitDecode (α := HamiltonianPathUndirectedInstance) y = some (n, E)) :
    check y = true ↔ WFG n E ∧ n ≤ 2 * E.length + 1 := by
  obtain ⟨hn, hE⟩ := fields hdec
  have h0 : decodeNat [] = 0 := rfl
  simp only [check, hdec, Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, List.isEmpty_iff, h0, hn, decode_true_mBits hE,
    viol_eq_nil_iff hdec, WFG, HamiltonianPathUndirected.WellFormed]
  rw [← edges_wf_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨h₁, h₃⟩, by omega⟩
  · rintro ⟨⟨h₁, h₃⟩, h₂⟩
    exact ⟨⟨h₁, by omega⟩, h₃⟩

private theorem vsym_eq (v : ℕ) : vsym (encodeNat v) = encodeNat (2 * v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rfl
  · have hne : encodeNat v ≠ [] := fun h => by
      have := decode_encodeNat v
      rw [h] at this
      exact absurd this.symm (by change v ≠ 0; omega)
    rw [vsym, ite_eq_right (by simpa using hne), Cslib.Complexity.Karp.Emit3.encodeNat_bit0 v hv]

private theorem writer_spec
    (hdec : bitDecode (α := HamiltonianPathUndirectedInstance) y = some (n, E))
    (hn2 : n ≤ 2 * E.length + 1) : writer y = bitEncode (inst n E) := by
  obtain ⟨hn, hE⟩ := fields hdec
  have hle := decoded_list_length_le hE
  have hm : mBits y = encodeNat E.length := by rw [mBits, length_mU hE]
  have hedges (v : ℕ) : edgeSyms y v =
      (edgesAt E v).flatMap fun j => delimit (encodeNat (2 * j + 1)) := by
    unfold edgeSyms
    have hf : (fun j => if (isEdge y j && touchesB (edge y j) (encodeNat v)) = true then
        delimit (true :: encodeNat j) else []) = fun j => if j < E.length then
          (if touches (E.getD j (0, 0)) v then delimit (encodeNat (2 * j + 1)) else [])
          else [] := by
      funext j
      by_cases hj : j < E.length
      · obtain ⟨a₁, a₂⟩ := edge_fields hE hj
        simp [isEdge_eq hE, hj, touchesB, touches, a₁, a₂, decode_encodeNat,
          Cslib.Complexity.Karp.Emit3.encodeNat_bit1]
      · simp [isEdge_eq hE, hj]
    rw [hf, flatMap_range_lt _ _ hle, edgesAt, flatMap_filter]
  have hsub : subsetsBits y = bitEncode ((List.range n).map (subset E)) := by
    unfold subsetsBits
    have hf : subsetOut y = fun v => if v < n then delimit (bitEncode (subset E v)) else [] := by
      funext v
      simp only [subsetOut, decode_encodeNat, hn, decide_eq_true_eq]
      split_ifs
      · rw [hedges, vsym_eq, subset, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_map]
        rfl
      · rfl
    rw [hf, bitEncode_eq_flatMap, List.flatMap_map]
    simp only [List.length_append, length_mU hE, List.length_singleton]
    rw [show E.length + E.length + 1 = 2 * E.length + 1 by omega, flatMap_range_lt _ _ hn2]
  have hS : true :: true :: mBits y = encodeNat (4 * E.length + 3) := by
    rw [hm, show 4 * E.length + 3 = 2 * (2 * E.length + 1) + 1 by omega,
      Cslib.Complexity.Karp.Emit3.encodeNat_bit1, Cslib.Complexity.Karp.Emit3.encodeNat_bit1]
  have hK : true :: mBits y = encodeNat (2 * E.length + 1) := by
    rw [hm, Cslib.Complexity.Karp.Emit3.encodeNat_bit1]
  rw [writer, hS, hsub, hK]
  rfl

end Spec

/-! ### The reduction -/

private theorem reduce_correct (y : List Bool) :
    hamiltonianPathUndirectedDec y = consecutiveSetsDec (reduce y) := by
  have hno : consecutiveSetsDec (bitEncode noInst) = false := by
    simp [consecutiveSetsDec, bitDecode_bitEncode, WellFormed, noInst]
  cases hdec : bitDecode (α := HamiltonianPathUndirectedInstance) y with
  | none =>
    have hc : check y = false := by simp [check, hdec]
    simp only [hamiltonianPathUndirectedDec, hdec, reduce, hc, hno, Bool.false_eq_true,
      ↓reduceIte]
  | some i =>
    obtain ⟨n, E⟩ := i
    by_cases hc : check y = true
    · obtain ⟨hw, hn2⟩ := (check_iff hdec).1 hc
      simp only [reduce, hc, ↓reduceIte, writer_spec hdec hn2]
      simp only [hamiltonianPathUndirectedDec, hdec, consecutiveSetsDec, bitDecode_bitEncode]
      exact decide_eq_decide.2 ⟨fun h => ⟨wellFormed_inst hn2, (feasible_iff hw hn2).1 h.2⟩,
        fun h => ⟨hw, (feasible_iff hw hn2).2 h.2⟩⟩
    · simp only [reduce, hc, Bool.false_eq_true, ↓reduceIte, hno]
      simp only [hamiltonianPathUndirectedDec, hdec, decide_eq_false_iff_not]
      rintro ⟨hw, hf⟩
      exact hc ((check_iff hdec).2 ⟨hw, le_of_path hw hf⟩)

/-- **SAT reduces to CONSECUTIVE SETS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Kou (1977) (abstract), where the problem is minimizing the
duplication of records so that the records relevant to every query are stored consecutively; reading
it as CONSECUTIVE SETS is this page's identification. -/
public theorem satDec_polyManyOneRed_consecutiveSets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveSetsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets
