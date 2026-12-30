/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OrientedRadiusDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# ORIENTED RADIUS belongs to NP

A certificate of an instance `(n, E, K)` is a quadruple `(A, c, P, R)`: a list `A` of pairs, a
centre `c`, and for each vertex `v` the lists `P[v]` and `R[v]` of the `K + 1` vertices of a walk
from the centre to `v` and of a walk from `v` to the centre. The edges of `E` that belong to `A`
keep the direction in which `E` lists them and the other edges of `E` are reversed, so for a
well-formed instance every list `A` gives an orientation. Each step of a walk stays put or follows
an arc of this orientation.

* `verify`: the check, on decoded values, that the instance is well formed, that `c < n`, that `P`
  has `n` entries, and that `P[v]` and `R[v]` are such walks for every vertex `v`. It is raw
  polynomial-time (`polyVerify`).
* `sound`, `complete`: a passing certificate gives a well-formed feasible instance, and a
  well-formed feasible instance `i` has a passing certificate whose encoding has length at most
  `140 (|e(i)| + 1)³`, where `e(i)` is the encoding of `i`. In a feasible instance every vertex
  other than the centre is an endpoint of an edge, so `n ≤ 2 |E| + 1` (`le_of_reach`).
* `orientedRadius_mem_NP`: ORIENTED RADIUS belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientedRadius

open MetaMathlibExt BitstringEncoding
open OrientedDiameter (OrientedDiameterInstance WellFormed ReachWithin)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)

/-! ### The verifier -/

/-- The certificate `(A, c, P, R)`: a list `A` of pairs, a centre `c`, the list `P` of walks from
the centre to each vertex and the list `R` of walks from each vertex to the centre. -/
private abbrev Certificate := List (ℕ × ℕ) × ℕ × List (List ℕ) × List (List ℕ)

/-- Whether `(a, b)` is an arc: an edge of `E` that belongs to `A`, or the reversal of an edge of
`E` that does not belong to `A`. -/
private def arc (E A : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  (decide ((a, b) ∈ E) && decide ((a, b) ∈ A)) || (decide ((b, a) ∈ E) && !decide ((b, a) ∈ A))

/-- Whether `W` lists the `K + 1` vertices, all below `n`, of a walk from `s` to `t` in which each
step stays put or follows an arc of `arc E A`. -/
private def walk (E A : List (ℕ × ℕ)) (n K s t : ℕ) (W : List ℕ) : Bool :=
  decide (W.length = K + 1) && decide (W.getD 0 0 = s) && decide (W.getD K 0 = t) &&
    (List.range W.length).all fun k => decide (W.getD k 0 < n) && (decide (k = K) ||
      (decide (W.getD k 0 = W.getD (k + 1) 0) || arc E A (W.getD k 0) (W.getD (k + 1) 0)))

/-- The conditions of `WellFormed`. -/
private def wellFormed (i : OrientedDiameterInstance) : Bool :=
  decide (i.2.1.dedup = i.2.1) && (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ i.2.1)) && decide (0 < i.2.2) &&
    !decide (i.1 < i.2.2)

/-- The check of a certificate against an instance. -/
private def verify (z : OrientedDiameterInstance × Certificate) : Bool :=
  wellFormed z.1 && decide (z.2.2.1 < z.1.1) && decide (z.2.2.2.1.length = z.1.1) &&
    (List.range z.2.2.2.1.length).all fun v =>
      walk z.1.2.1 z.2.1 z.1.1 z.1.2.2 z.2.2.1 v (z.2.2.2.1.getD v []) &&
        walk z.1.2.1 z.2.1 z.1.1 z.1.2.2 v z.2.2.1 (z.2.2.2.2.getD v [])

private theorem polyVerify : PolyRaw verify := by
  unfold verify wellFormed walk arc
  fun_prop

/-! ### What the verifier accepts -/

/-- The test `wellFormed` decides `WellFormed`. -/
private theorem wellFormed_iff (i : OrientedDiameterInstance) :
    wellFormed i = true ↔ WellFormed i := by
  simp [wellFormed, WellFormed, List.dedup_eq_self, and_assoc]

/-- The digraph on `Fin n` with the arcs of `arc E A`. -/
private def digraph (E A : List (ℕ × ℕ)) (n : ℕ) : Digraph (Fin n) :=
  ⟨fun u v => arc E A u v = true⟩

/-- For `s` and `t` in `Fin n`, some list passes the check `walk E A n K` from `s` to `t` exactly
when `t` is reachable from `s` along at most `K` arcs of `digraph E A n`. -/
private theorem exists_walk_iff {E A : List (ℕ × ℕ)} {n K : ℕ} {s t : Fin n} :
    (∃ W, walk E A n K s t W = true) ↔ ReachWithin (digraph E A n) K s t := by
  simp only [walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨W, ⟨⟨hl, hs⟩, ht⟩, h⟩
    refine ⟨fun j => ⟨W.getD j 0, (h j (by omega)).1⟩, Fin.ext hs, Fin.ext ht, fun j => ?_⟩
    exact ((h j (by omega)).2.resolve_left j.isLt.ne).imp_left Fin.ext
  · rintro ⟨p, rfl, rfl, h⟩
    have hp (k : ℕ) (hk : k < K + 1) : (List.ofFn fun j => (p j).val).getD k 0 = p ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
    refine ⟨List.ofFn fun j => (p j).val, ⟨⟨by simp, hp 0 (by omega)⟩, hp K (by omega)⟩, ?_⟩
    intro k hk
    rw [List.length_ofFn] at hk
    rw [hp k hk]
    refine ⟨Fin.isLt _, (eq_or_ne k K).imp_right fun hk' => ?_⟩
    rw [hp (k + 1) (by omega)]
    exact (h ⟨k, by omega⟩).imp_left (congrArg Fin.val)

/-- A certificate `(A, c, P, R)` passes the check for an instance `i = (n, E, K)` exactly when `i`
is well formed, `c < n`, `P` has `n` entries, and for every `v < n` the entries of `P` and `R` at
position `v`, or `[]` where there is none, pass `walk E A n K` from `c` to `v` and from `v` to
`c`. -/
private theorem verify_iff {i : OrientedDiameterInstance} {A : List (ℕ × ℕ)} {c : ℕ}
    {P R : List (List ℕ)} : verify (i, A, c, P, R) = true ↔ WellFormed i ∧ c < i.1 ∧
      P.length = i.1 ∧ ∀ v < i.1, walk i.2.1 A i.1 i.2.2 c v (P.getD v []) = true ∧
        walk i.2.1 A i.1 i.2.2 v c (R.getD v []) = true := by
  simp only [verify, Bool.and_eq_true, wellFormed_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  rw [h]

/-- **Soundness.** If some certificate of an instance passes the check, then the instance is well
formed and feasible. -/
private theorem sound {i : OrientedDiameterInstance} {c : Certificate}
    (h : verify (i, c) = true) : WellFormed i ∧ OrientedRadiusFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨A, c, P, R⟩ := c
  obtain ⟨hw, hc, -, h⟩ := verify_iff.1 h
  refine ⟨hw, digraph E A n, ⟨fun u v huv => ?_, fun u v huv => ?_⟩, ⟨c, hc⟩, fun v =>
    ⟨exists_walk_iff.1 ⟨_, (h v v.isLt).1⟩, exists_walk_iff.1 ⟨_, (h v v.isLt).2⟩⟩⟩
  · simp only [digraph, arc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
    refine ⟨?_, huv.imp And.left And.left⟩
    rintro rfl
    exact huv.elim (fun h => (hw.1.2 _ h.1).2.2.1 rfl) fun h => (hw.1.2 _ h.1).2.2.1 rfl
  · have h₁ := hw.1.2 (u.val, v.val)
    have h₂ := hw.1.2 (v.val, u.val)
    have h₃ : ((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E := huv.2
    simp only [digraph, arc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not]
    dsimp only at h₁ h₂
    tauto

/-! ### Completeness -/

/-- If a vertex `c` reaches every vertex along at most `K` arcs of an orientation of the graph on
`n` vertices with edge list `E`, then `n ≤ 2 |E| + 1`. -/
private theorem le_of_reach {n K : ℕ} {E : List (ℕ × ℕ)} {D : Digraph (Fin n)}
    (hD : (Cslib.Complexity.Karp.edgeGraph n E).IsOrientation D.Adj) (c : Fin n)
    (h : ∀ v, ReachWithin D K c v) : n ≤ 2 * E.length + 1 := by
  -- Every vertex other than `c` is an endpoint of an edge.
  have hv : List.range n ⊆ c.val :: (E.map Prod.fst ++ E.map Prod.snd) := by
    intro v hv
    obtain ⟨p, h₀, hK, hp⟩ := h ⟨v, List.mem_range.1 hv⟩
    have key (j : Fin (K + 1)) : (p j).val ∈ c.val :: (E.map Prod.fst ++ E.map Prod.snd) := by
      induction j using Fin.induction with
      | zero => simp [h₀]
      | succ j ih =>
        rcases hp j with he | ha
        · rwa [← he]
        · rcases (hD.1 _ _ ha).2 with he | he
          · simp [List.mem_map_of_mem (f := Prod.snd) he]
          · simp [List.mem_map_of_mem (f := Prod.fst) he]
    simpa [hK] using key (Fin.last K)
  have := (List.nodup_range.subperm hv).length_le
  simp only [List.length_range, List.length_cons, List.length_append, List.length_map] at this
  omega

/-- If for each of the `n` vertices `v` the list `Q v` passes the check `walk E A n K` from `s v` to
`t v`, and `n ≤ N` and `K < N`, then the list of the `n` lists `Q v` has an encoding of length at
most `N (2 N (2 N + 1) + 1)`. -/
private theorem length_encode_walks_le {E A : List (ℕ × ℕ)} {n K N : ℕ} {s t : Fin n → ℕ}
    {Q : Fin n → List ℕ} (hQ : ∀ v, walk E A n K (s v) (t v) (Q v) = true) (hn : n ≤ N)
    (hK : K < N) : (bitEncode (List.ofFn Q)).length ≤ N * (2 * (N * (2 * N + 1)) + 1) := by
  refine (PolyRaw.length_encode_list_le _ (N * (2 * N + 1)) fun W hW => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hn))
  obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hW
  have hv := hQ v
  simp only [walk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv
  refine (PolyRaw.length_encode_list_le _ N fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have := (hv.2 k hk).1
  rw [List.getD_eq_getElem _ _ hk] at this
  rw [BinaryNatEncoding.length_bitEncode]
  exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)

/-- **Completeness.** A well-formed feasible instance `i` has an accepted certificate whose encoding
has length at most `140 (|e(i)| + 1)³`, where `e(i)` is the encoding of `i`. -/
private theorem complete {i : OrientedDiameterInstance} (hw : WellFormed i)
    (hf : OrientedRadiusFeasible i) : ∃ c : Certificate, verify (i, c) = true ∧
      (bitEncode c).length ≤ 140 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨D, hD, c, h⟩ := hf
  have hn : n ≤ 2 * E.length + 1 := le_of_reach hD c fun v => (h v).1
  have hK : K ≤ n := hw.2.2
  let A := E.filter fun e => ∃ (h₁ : e.1 < n) (h₂ : e.2 < n), D.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩
  have hA {s t : Fin n} (h : ReachWithin D K s t) : ReachWithin (digraph E A n) K s t := by
    obtain ⟨p, h₀, h₁, h₂⟩ := h
    refine ⟨p, h₀, h₁, fun j => (h₂ j).imp_right fun ha => ?_⟩
    have h₃ := hD.2 _ _ (hD.1 _ _ ha)
    have h₄ := (hD.1 _ _ ha).2
    simp only [digraph, arc, A, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, List.mem_filter, Fin.is_lt, Fin.eta,
      exists_true_left]
    tauto
  choose P hP using fun v => exists_walk_iff.2 (hA (h v).1)
  choose R hR using fun v => exists_walk_iff.2 (hA (h v).2)
  refine ⟨(A, c, List.ofFn P, List.ofFn R), verify_iff.2 ⟨hw, c.isLt, by simp, fun v hv => ?_⟩, ?_⟩
  · have hv' (P : Fin n → List ℕ) : (List.ofFn P).getD v [] = P ⟨v, hv⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_ofFn]
    rw [hv', hv']
    exact ⟨hP ⟨v, hv⟩, hR ⟨v, hv⟩⟩
  · obtain ⟨L, hL⟩ : ∃ L, L = (bitEncode ((n, E, K) : OrientedDiameterInstance)).length := ⟨_, rfl⟩
    rw [← hL]
    simp only [PolyRaw.length_encode_prod] at hL ⊢
    have hE := PolyRaw.length_le_encode_list E
    have hAL : (bitEncode A).length ≤ L * (2 * L + 1) :=
      (PolyRaw.length_encode_list_le A L fun e he =>
        (PolyRaw.length_encode_mem_le (List.mem_of_mem_filter he)).trans (by omega)).trans
        (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by omega)))
    have hc : (bitEncode c.val).length ≤ 2 * L + 2 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)
    have h₁ := length_encode_walks_le hP (N := 2 * L + 2) (by omega) (by omega)
    have h₂ := length_encode_walks_le hR (N := 2 * L + 2) (by omega) (by omega)
    nlinarith

/-! ### Membership -/

/-- **ORIENTED RADIUS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem orientedRadius_mem_NP :
    orientedRadiusDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := OrientedDiameterInstance) (β := Certificate)
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) hn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) (polyCanonical_prod hn
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list hn))
        (polyCanonical_list (polyCanonical_list hn)))))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_prod dn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn))
        (polyDecodable_list (polyDecodable_list dn)))))
    (P := fun i => WellFormed i ∧ OrientedRadiusFeasible i) (fun x => ?_) polyVerify
    (fun _ _ => sound) (140 * (Polynomial.X + 1) ^ 3) fun i h => by simpa using complete h.1 h.2
  cases h : bitDecode (α := OrientedDiameterInstance) x <;> simp [orientedRadiusDec, h]

end MetaMathlibExt.Complexity.NPComplete.OrientedRadius
