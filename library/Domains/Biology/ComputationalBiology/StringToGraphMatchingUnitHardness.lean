/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.StringToGraphMatching
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# Hardness of finding a restricted matching with labels of length one

A polynomial-time matcher that is correct on the compatible instances with labels of length one
decides SAT in polynomial time. The matcher is run on the digraph that the reduction from SAT to
HAMPATH builds, with the label `0` at every vertex and the query `0 1 ⋯ (n - 1)`, where `n` is the
number of vertices. The vertices it returns are written in unary and checked by the HAMPATH
verifier, so nothing is assumed about its answers on incompatible instances.
-/

namespace WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyDecode)
open MetaMathlibExt.Complexity.NPComplete.BinaryCsp (BinaryCspInstance)
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.CookLevin Cslib.Logic.LegacyPL

/-! ### Paths through all vertices as compatible paths -/

/-- The digraph on `0, …, n - 1` with the arcs `es`, every vertex labeled `0`, and the query
`0 1 ⋯ (n - 1)`. -/
private def unitInstance (n : ℕ) (es : List (ℕ × ℕ)) : CompatibilityInstance ℕ :=
  (n, es, List.replicate n [0], List.range n)

private theorem hasUnitLabels_unitInstance (n : ℕ) (es : List (ℕ × ℕ)) :
    HasUnitLabels (unitInstance n es) := fun _ hl => by
  rw [List.eq_of_mem_replicate hl, List.length_singleton]

private theorem length_unitLabel {n : ℕ} {es : List (ℕ × ℕ)} (v : Fin n) :
    (instanceLabel (unitInstance n es) v).length = 1 := by
  simp [instanceLabel, unitInstance, v.isLt]

private theorem isCompatibleInstance_of_isHamPath {n s t : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hp : IsHamPath n es s t p) :
    IsCompatibleInstance (unitInstance n es) := by
  obtain ⟨hnd, hlen, hlt, -, -, hc⟩ := hp
  lift p to List (Fin n) using hlt
  refine ⟨⟨List.length_replicate, hes⟩,
    (hasCompatiblePath_iff_exists_nodup_of_length_one length_unitLabel List.nodup_range).2
      ⟨p, ((List.isChain_map _).1 hc).imp fun _ _ h => h.1, .of_map _ hnd, ?_⟩⟩
  exact (List.length_map _).symm.trans (hlen.trans List.length_range.symm)

/-- With labels of length one, every path compatible with `0 1 ⋯ (n - 1)` has `n` distinct
vertices. The model's `hasCompatiblePath_iff_exists_nodup_of_length_one` only provides some path
with this property. -/
private theorem nodup_of_isCompatible {V : Type*} {G : Digraph V} {σ : V → List ℕ}
    (hσ : ∀ v, (σ v).length = 1) {n : ℕ} {q : List V} (hq : IsCompatible G σ (List.range n) q) :
    q.Nodup ∧ q.length = n := by
  obtain ⟨-, τ, hτ, hs⟩ := hq
  choose c hτc using fun v => List.length_eq_one_iff.1 ((hτ v).trans (hσ v))
  have hmap : q.map c = List.range n := by
    rw [← hs, spell, funext hτc, ← List.flatMap_def, List.map_eq_flatMap]
  exact ⟨.of_map c (hmap ▸ List.nodup_range), by simpa using congrArg List.length hmap⟩

/-- In the digraph of a formula no arc enters the top of the first diamond and none leaves the last
vertex, so a path through all vertices runs from the one to the other. -/
private theorem isHamPath_of_isCompatible {φ : CNF} {n : ℕ}
    (hn : n = hpT φ.length (hamVars φ).length + 1) {q : List (Fin n)}
    (hq : IsCompatible (instanceGraph (unitInstance n (hamEdges φ)))
      (instanceLabel (unitInstance n (hamEdges φ))) (List.range n) q) :
    IsHamPath n (hamEdges φ) (hpT φ.length 0) (hpT φ.length (hamVars φ).length)
      (q.map Fin.val) := by
  obtain ⟨hnd, hlen⟩ := nodup_of_isCompatible (V := Fin n) length_unitLabel hq
  have hc : (q.map Fin.val).IsChain (Path.arc n (hamEdges φ)) :=
    (List.isChain_map _).2 (hq.1.imp fun u v h => ⟨h, u.isLt, v.isLt⟩)
  have huniv : q.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin])
  have hmem {v : ℕ} (hv : v < n) : v ∈ q.map Fin.val :=
    List.mem_map.2 ⟨⟨v, hv⟩, List.mem_toFinset.1 (huniv ▸ Finset.mem_univ _), rfl⟩
  refine ⟨hnd.map Fin.val_injective, by simpa using hlen, List.forall_mem_map.2 fun u _ => u.isLt,
    ?_, ?_, hc⟩
  · by_contra h
    obtain ⟨u, hu⟩ := exists_pair_infix_right (p := (q.map Fin.val).reverse)
      (List.mem_reverse.2 (hmem (by rw [hn]; exact Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)))))
      (by rwa [List.getLast?_reverse])
    rw [← List.reverse_infix, List.reverse_reverse] at hu
    obtain ⟨i, -, hi⟩ := hamEdges_cases (List.isChain_pair.1 (hc.infix hu)).1
    have := le_hpT φ.length i
    simp only [hpT_zero, hpT_succ, hpR] at hi
    rcases hi with hi | hi | ⟨l, -, hi⟩ | ⟨j, hj, hi⟩ <;> omega
  · by_contra h
    obtain ⟨u, hu⟩ := exists_pair_infix_right (hmem (hn ▸ Nat.lt_succ_self _)) h
    have harc := (List.isChain_pair.1 (hc.infix hu)).1
    have := (EmitHam.hamEdges_bound φ _ harc).2
    rcases hpT_arc harc with h | h <;> simp only [hpR] at h <;> omega

/-! ### Reading the instance from an encoded HAMPATH instance -/

/-- The state counts the `false` bits read so far, up to two. Bits after the second are copied. -/
private def endStep (k : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if k = 2 then (2, [b]) else (if b then k else k + 1, [])

/-- Remove the unary source and target in front of the encoded digraph. -/
private def dropEnds : List Bool → List Bool := scan endStep (fun _ => []) 0

private theorem dropEnds_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    dropEnds (Path.encodeP s t n es) = encodeE n es := by
  have skip {k : Fin 3} (hk : k ≠ 2) (m : ℕ) (r : List Bool) :
      scan endStep (fun _ => []) k (List.replicate m true ++ false :: r) =
        scan endStep (fun _ => []) (k + 1) r := by
    induction m with
    | zero => simp [scan, endStep, hk]
    | succ m ih => simpa [List.replicate_succ, scan, endStep, hk] using ih
  have copy (r : List Bool) : scan endStep (fun _ => []) 2 r = r := by
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan, endStep] using ih
  rw [dropEnds, Path.encodeP, skip (by decide), skip (by decide)]
  exact copy _

/-- The instance of the digraph in an encoded HAMPATH instance, and an instance with one vertex
for bit strings that encode no digraph. -/
private def readInstance (y : List Bool) : CompatibilityInstance ℕ :=
  (decodeE (dropEnds y)).elim (unitInstance 1 []) fun g => unitInstance g.1 g.2

private theorem readInstance_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    readInstance (Path.encodeP s t n es) = unitInstance n es := by
  rw [readInstance, dropEnds_encodeP, decodeE_encodeE, Option.elim_some]

/-- The emitter for binary constraint satisfaction already lists one domain for each vertex and
one constraint for each arc, with both ends in binary. -/
private theorem isPolyTime_readInstance : IsPolyTime readInstance := by
  have hcsp : IsPolyTime fun y =>
      (decodeE (dropEnds y)).elim noCsp fun g => cspOfGraph g.1 g.2 := by
    refine polyDecode ?_
    convert (polyScan endStep _ 0).comp isPolyTime_reduceCsp using 2 with y
    change _ = reduceCsp (dropEnds y)
    rw [reduceCsp]
    cases decodeE (dropEnds y) <;> rfl
  have hconv : PolyRaw fun c : BinaryCspInstance => ((c.1.length, c.2.map fun e => (e.1, e.2.1),
      c.1.map fun _ => [0], List.range c.1.length) : CompatibilityInstance ℕ) :=
    (PolyRaw.fst.comp .length).pair <|
      (PolyRaw.listMap (f := fun _ (e : ℕ × ℕ × List (ℕ × ℕ)) => (e.1, e.2.1)) .snd
        ((PolyRaw.snd.comp .fst).pair ((PolyRaw.snd.comp .snd).comp .fst))).pair <|
      (PolyRaw.listMap (f := fun _ _ => [0]) .fst (.const [0])).pair (PolyRaw.fst.comp .rangeLength)
  convert ((PolyRaw.of_bits hcsp).comp hconv).isPolyTime using 2 with y
  rw [readInstance]
  cases decodeE (dropEnds y) <;> simp [unitInstance, cspOfGraph, noCsp, Function.comp_def]

/-! ### Writing the returned path in unary -/

/-- The vertices `q.2` in unary, each followed by `false`, with at most `|q.1|` ones for a
vertex. The bound matters only for answers of the matcher that are not paths. -/
private def unaryPath (q : List Bool × List ℕ) : List Bool :=
  q.2.flatMap fun v =>
    ((List.range q.1.length).flatMap fun j => if j < v then [true] else []) ++ [false]

private theorem polyRaw_unaryPath : PolyRaw unaryPath := by
  have hone : PolyRaw fun r : ((List Bool × List ℕ) × ℕ) × ℕ =>
      if decide (r.2 < r.1.2) then [true] else [] :=
    .ite ((PolyRaw.snd.pair (PolyRaw.fst.comp .snd)).comp .natLt) (.const [true]) .nil
  exact PolyRaw.listFlatMap (f := fun (q : List Bool × List ℕ) v =>
    ((List.range q.1.length).flatMap fun j => if j < v then [true] else []) ++ [false]) .snd
    (.append (.listFlatMap (h := fun r : (List Bool × List ℕ) × ℕ => List.range r.1.1.length)
      (f := fun r j => if j < r.2 then [true] else [])
      ((PolyRaw.fst.comp .fst).comp .rangeLength) (hone.congr fun r => by simp)) (.const [false]))

private theorem unaryPath_eq {y : List Bool} {p : List ℕ} (hp : ∀ v ∈ p, v ≤ y.length) :
    unaryPath (y, p) = HamVerify.encW p := by
  refine List.flatMap_congr fun v hv => ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hp v hv)
  have hone : ((List.range v).flatMap fun j => if j < v then [true] else []) =
      (List.range v).flatMap fun _ => [true] :=
    List.flatMap_congr fun j hj => by simp [List.mem_range.1 hj]
  rw [hd, List.range_add, List.flatMap_append, List.flatMap_map, hone, ← List.map_eq_flatMap]
  simp

/-- **Restricted matching is not approximable with labels of length one unless P = NP** (Theorem 3).
Let `A` be a polynomial-time computable map (`IsPolyTime`) from encoded instances over `ℕ` to lists
of numbers such that, on every compatible encoded instance `i` with labels of length one, `A i`
lists the vertices of a restricted approximate matching of the query of `i`, requiring some number
of edit operations. Then `Cslib.Complexity.NP ⊆ Cslib.Complexity.P`. An approximation algorithm for
String to Graph Restricted Approximate Matching with any factor returns such a matching whenever one
exists.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2, Theorem 3. -/
public theorem np_subset_p_of_unitRestrictedMatchingAlgorithm
    (A : CompatibilityInstance ℕ → List ℕ) (hA : IsPolyTime A)
    (hfeas : ∀ i : CompatibilityInstance ℕ, HasUnitLabels i → IsCompatibleInstance i →
      ∃ p : List (Fin i.1), A i = p.map Fin.val ∧
        ∃ k, IsRestrictedApproxMatching (instanceGraph i) (instanceLabel i) i.2.2.2 p k) :
    Cslib.Complexity.NP ⊆ Cslib.Complexity.P := by
  let check (y : List Bool) := HamVerify.hamCheck y (unaryPath (y, A (readInstance y)))
  have hcheck : IsPolyTime check :=
    (polyPair polyId ((PolyRaw.id.pair (.of_bits (isPolyTime_readInstance.comp hA))).comp
      polyRaw_unaryPath).isPolyTime).comp isPolyTime_hamCheck
  have hsat : satDec = check ∘ reduceHam := by
    funext x
    rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, Bool.eq_iff_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases hx : decodeCNF x with
      | none => simp [reduceHam, hx, hamPathDec_noHam] at h
      | some φ =>
        simp only [reduceHam, hx, toHam, hamPathDec_encodeP] at h ⊢
        obtain ⟨p, hp⟩ := h
        obtain ⟨q, hq, hk⟩ := hfeas _ (hasUnitLabels_unitInstance _ _)
          (isCompatibleInstance_of_isHamPath (fun e he =>
            (EmitHam.hamEdges_bound φ e he).imp Nat.lt_succ_of_le Nat.lt_succ_of_le) hp)
        simp only [check, readInstance_encodeP, hq]
        rw [unaryPath_eq, HamVerify.hamCheck_encode, HamVerify.hamOk_iff]
        · exact isHamPath_of_isCompatible rfl
            (isCompatible_iff_exists_isRestrictedApproxMatching.2 hk)
        · refine List.forall_mem_map.2 fun u _ => u.isLt.le.trans ?_
          rw [unitInstance, HamVerify.length_encodeP]
          omega
    · obtain ⟨s, t, n, es, p, hy, -, hp⟩ := (HamVerify.hamCheck_iff _ _).1 h
      exact hy ▸ (hamPathDec_encodeP s t n es).2 ⟨p, hp⟩
  refine NPHard.NP_subset_P (L := satDec) CookLevin.Hardness.satDec_npHard ?_
  exact hsat ▸ isPolyTime_reduceHam.comp hcheck

end WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
