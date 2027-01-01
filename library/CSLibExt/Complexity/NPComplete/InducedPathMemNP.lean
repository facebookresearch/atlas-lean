/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Complexity.NPComplete.InducedPathDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INDUCED PATH belongs to NP

A certificate lists the vertices `p₀, …, p_{m-1}` of an induced path. The verifier `check` works on
the decoded instance `(n, E, K)` and the decoded list, and asks that

* the instance is well formed: `E` has no repeated pair, no loop, no pair listed in both
  orientations and no endpoint outside `{0, …, n - 1}`, and `0 < K ≤ n`;
* `K ≤ m`, and the `pᵢ` are distinct and below `n`;
* for all positions `i` and `j`, a listed edge joins `pᵢ` and `pⱼ` exactly when `i` and `j` are
  consecutive.

Then `i ↦ pᵢ` embeds the path graph on `m` vertices in the instance graph as an induced subgraph
(`check_sound`). Conversely, an induced path on `m ≥ K` vertices of a well-formed instance gives a
list that passes `check`, of `m ≤ 2 |E| + 1` vertices below `n` (`check_complete`). So a
yes-instance has an accepted certificate of encoded length at most `s²`, where `s` is the length of
the canonical encoding of the instance. Since `n` is written in binary, vertex numbers are only
compared, never enumerated. Membership then follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

The first section has checks and lemmas on edge lists that other membership proofs use.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InducedPath

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification (ok gcCheck)

/-! ### Checks on edge lists

The raw instance `(n, E, n)` in `selfColoring_iff` and the definition `joinsRaw` match the private
`reduce` and `joinedRaw` of `MaximumWeightConnectedSubgraphMemNP.lean`, which checks its edge list
with the same GRAPH COLORING glue and compares edges with pairs of vertices in the same way. -/

/-- The edge `e` joins the vertices `a` and `b`, in one of its two orientations.

Source: derived here. -/
def joins (e : ℕ × ℕ) (a b : ℕ) : Bool :=
  (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

-- With each edge colored by its own endpoints, GRAPH COLORING's check of `(n, E, n)` passes on a
-- well-formed edge list.
theorem ok_self {n K : ℕ} {E : List (ℕ × ℕ)} (hw : GraphColoring.WellFormed (n, E, K)) :
    ok n n E E = true :=
  GraphColoring.Verification.ok_identity_of_wellFormed hw

/-- On `delimit a ++ b`, the raw edge `e` joins the raw vertices `a` and `b`. Adapted from the
private `joinedRaw` of `MaximumWeightConnectedSubgraphMemNP.lean`.

Source: derived here. -/
def joinsRaw (ab e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame ab)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame ab))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame ab)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame ab)))

/-- Some raw edge of the list `E` joins the raw vertices `a` and `b`.

Source: derived here. -/
def stepRaw (E a b : List Bool) : Bool := anyF joinsRaw (delimit a ++ b) E

private theorem joinsRaw_eq (a b e : List Bool) {p : ℕ × ℕ} (he : bitDecode e = some p) :
    joinsRaw (delimit a ++ b) e = joins p (decodeNat a) (decodeNat b) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) he
  simp only [joinsRaw, joins, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
    Option.some.inj h₂]

theorem stepRaw_eq {Ew : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Ew = some E)
    (a b : List Bool) :
    stepRaw Ew a b = E.any fun e => joins e (decodeNat a) (decodeNat b) :=
  anyF_decode hE fun e _ he => joinsRaw_eq a b e he

/-- On a decoded instance `(n, E, K)`, the GRAPH COLORING check with `n` colours and
`E` as its own list of colour pairs accepts exactly the well-formed edge lists. -/
theorem selfColoring_iff {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) :
    gcCheck (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) = true ↔ GraphColoring.WellFormed (n, E, K) := by
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  simp only [gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hN, hE, Option.map_some]
  exact ⟨fun h => (GraphColoring.Verification.sound h).1, ok_self⟩

theorem polyJoinsRaw {X Y : List Bool → List Bool} (hX : IsPolyTime X)
    (hY : IsPolyTime Y) : IsPolyTime fun s => joinsRaw (X s) (Y s) :=
  combine Bool.or
    (combine Bool.and (polyNatEq (hY.comp polyFirstFrame) (hX.comp polyFirstFrame))
      (polyNatEq (hY.comp polyAfterFrame) (hX.comp polyAfterFrame)))
    (combine Bool.and (polyNatEq (hY.comp polyFirstFrame) (hX.comp polyAfterFrame))
      (polyNatEq (hY.comp polyAfterFrame) (hX.comp polyFirstFrame)))

/-! ### The verifier -/

/-- The check of a list `P` of vertices against an instance `(n, E, K)`: the instance is well
formed, `K ≤ |P|`, the entries of `P` are distinct and below `n`, and `E` joins the entries at two
positions of `P` exactly when the positions are consecutive. -/
private def check (z : InducedPathInstance × List ℕ) : Bool :=
  decide (z.1.2.1.dedup = z.1.2.1) &&
    z.1.2.1.all (fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ z.1.2.1)) &&
    decide (0 < z.1.2.2) && !decide (z.1.1 < z.1.2.2) && !decide (z.2.length < z.1.2.2) &&
    decide (z.2.dedup = z.2) && z.2.all (fun v => decide (v < z.1.1)) &&
    z.2.zipIdx.all fun a => z.2.zipIdx.all fun b =>
      decide ((decide ((a.1, b.1) ∈ z.1.2.1) || decide ((b.1, a.1) ∈ z.1.2.1)) =
        (decide (a.2 + 1 = b.2) || decide (b.2 + 1 = a.2)))

-- `check` is computed on encodings by a polynomial-time map of bit strings.
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

-- What `check` asks, as a proposition.
private theorem check_iff {n K : ℕ} {E : List (ℕ × ℕ)} {P : List ℕ} :
    check ((n, E, K), P) = true ↔ WellFormed (n, E, K) ∧ K ≤ P.length ∧ P.Nodup ∧
      (∀ v ∈ P, v < n) ∧ ∀ i j : Fin P.length, ((P[i], P[j]) ∈ E ∨ (P[j], P[i]) ∈ E ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, not_lt, Prod.forall,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, ← Bool.decide_or, decide_eq_decide,
    forall_exists_index, Fin.forall_iff, Fin.getElem_fin, and_assoc, ne_eq]
  iterate 7 refine and_congr_right fun _ => ?_
  exact ⟨fun H i hi j hj => H _ i hi rfl _ j hj rfl,
    fun H _ i hi ha _ j hj hb => ha ▸ hb ▸ H i hi j hj⟩

-- An edge of the instance graph comes from a listed pair, in one of its two orientations.
private theorem graph_adj {n K : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  SimpleGraph.fromRel_adj _ _ _

/-- **Soundness.** If a list of vertices passes `check` against an instance, then the instance is
well formed and its graph has an induced path on at least `K` vertices. -/
private theorem check_sound {i : InducedPathInstance} {P : List ℕ} (h : check (i, P) = true) :
    WellFormed i ∧ InducedPathFeasible i := by
  obtain ⟨hw, hK, hP, hlt, hadj⟩ := check_iff.1 h
  refine ⟨hw, P.length, hK, ⟨{
    toFun := fun j => ⟨P[j], hlt _ (List.getElem_mem _)⟩
    inj' := fun a b hab => Fin.ext ((hP.getElem_inj_iff).1 (congrArg Fin.val hab))
    map_rel_iff' := fun {a b} => ?_ }⟩⟩
  refine graph_adj.trans ((and_iff_right_of_imp fun he hab => ?_).trans
    ((hadj a b).trans SimpleGraph.pathGraph_adj.symm))
  have := (hP.getElem_inj_iff).1 (congrArg Fin.val hab)
  have := (hadj a b).1 he
  omega

/-- **Completeness.** If the instance `(n, E, K)` is well formed and its graph has an induced path
on `m ≥ K` vertices, then some list of at most `2 |E| + 1` vertices below `n` passes `check`. -/
private theorem check_complete {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K)) {m : ℕ}
    (hm : K ≤ m) (f : SimpleGraph.pathGraph m ↪g Graph (n, E, K)) :
    ∃ P : List ℕ, check ((n, E, K), P) = true ∧ P.length ≤ 2 * E.length + 1 ∧ ∀ v ∈ P, v < n := by
  have hadj (a b : Fin m) : ((f a).val, (f b).val) ∈ E ∨ ((f b).val, (f a).val) ∈ E ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val := by
    rw [← SimpleGraph.pathGraph_adj, ← f.map_rel_iff, graph_adj]
    refine (and_iff_right_of_imp fun h hab => ?_).symm
    rcases h with h | h <;> exact (hw.1.2 _ h).2.2.1 (by rw [hab])
  have hlt : ∀ v ∈ List.ofFn fun j => (f j).val, v < n := by simp [List.mem_ofFn]
  have hnd : (List.ofFn fun j => (f j).val).Nodup :=
    List.nodup_ofFn.2 fun a b h => f.injective (Fin.ext h)
  refine ⟨_, check_iff.2 ⟨hw, by simpa using hm, hnd, hlt, fun i j => ?_⟩, ?_, hlt⟩
  · simpa using hadj ⟨i, by simpa using i.2⟩ ⟨j, by simpa using j.2⟩
  -- Every vertex of the path but the last one is an end of a listed edge.
  have h0 : 0 < m := hw.2.1.trans_le hm
  have hsub : (List.ofFn fun j => (f j).val) ⊆
      (f ⟨m - 1, by omega⟩).val :: (E.map Prod.fst ++ E.map Prod.snd) := by
    intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
    by_cases hj : j.val + 1 < m
    · rcases (hadj j ⟨j.val + 1, hj⟩).2 (.inl rfl) with h | h
      · exact .tail _ (List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩))
      · exact .tail _ (List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩))
    · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by simp only; omega)]
      exact .head _
  have := hnd.length_le_of_subset hsub
  simp only [List.length_cons, List.length_append, List.length_map] at this
  omega

/-! ### INDUCED PATH belongs to NP -/

/-- **INDUCED PATH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem inducedPath_mem_NP :
    inducedPathDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ InducedPathFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (Polynomial.X ^ 2) ?_
  · unfold inducedPathDec
    cases bitDecode (α := InducedPathInstance) x <;> simp
  · rintro ⟨n, E, K⟩ ⟨hw, m, hm, ⟨f⟩⟩
    obtain ⟨P, hP, hlen, hlt⟩ := check_complete hw hm f
    refine ⟨P, hP, ?_⟩
    have h₁ := PolyRaw.length_encode_list_le P _ fun v hv =>
      PolyRaw.length_encode_nat_mono (hlt v hv).le
    have h₂ := Nat.mul_le_mul_right (2 * (bitEncode n).length + 1)
      (hlen.trans (by grw [PolyRaw.length_le_encode_list E]))
    refine (h₁.trans h₂).trans ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, pow_two]
    simp only [PolyRaw.length_encode_prod]
    exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.InducedPath
