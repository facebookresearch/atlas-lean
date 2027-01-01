/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# DEGREE-CONSTRAINED SPANNING TREE belongs to NP

A certificate of an instance `(n, E, K)` is a pair `(T, D)`: a list `T` of edges and a list `D` of
numbers, read as the stages of the vertices `0, 1, …`. The entries of `E` that belong to `T` are the
tree edges (`treeOf E T`). The check asks that `E` has no repeated entry, that every edge of `E` has
distinct endpoints below `n` and a reversal outside `E`, that `n` is one more than the number of
tree edges and equal to the number of stages, that every vertex `v < n` is an endpoint of at most
`K` tree edges, and that every such `v` other than `0` has a tree edge to a vertex of smaller stage.

* `check_iff`: the check in terms of these conditions.
* `check_sound`: a passing certificate gives a well-formed feasible instance. The tree edges connect
  the vertices, since following edges to smaller stages leads from any vertex to `0`.
* `check_complete`: a well-formed feasible instance `i` has an accepted certificate whose encoding
  has at most `N²` bits, for `N` the length of the canonical encoding of `i`. The proof takes a
  spanning tree and the distances to `0` in it.
* `polyCheck`: the check is raw polynomial-time (`Cslib.Complexity.PolynomialEncoding.PolyRaw`).
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles the decoding of the instance and
  of the certificate.
* `degreeConstrainedSpanningTree_mem_NP`: DEGREE-CONSTRAINED SPANNING TREE belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree

open BitstringEncoding Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check -/

/-- A certificate: a list of edges and a list of numbers, read as the stages of the vertices
`0, 1, …`. -/
private abbrev Certificate := List (ℕ × ℕ) × List ℕ

/-- The entries of `E` that belong to `T`, in the order of `E`. -/
private def treeOf (E T : List (ℕ × ℕ)) : List (ℕ × ℕ) := E.filter fun e => decide (e ∈ T)

/-- The entries of `T` with `v` as an endpoint. -/
private def edgesAt (T : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ) :=
  T.filter fun e => decide (e.1 = v) || decide (e.2 = v)

/-- An entry of `T` joins `v` to a vertex of smaller stage in `D`, where a missing stage counts as
`0`. -/
private def descends (T : List (ℕ × ℕ)) (D : List ℕ) (v : ℕ) : Bool :=
  T.any fun e => (decide (e.1 = v) && decide (D.getD e.2 0 < D.getD v 0)) ||
    (decide (e.2 = v) && decide (D.getD e.1 0 < D.getD v 0))

/-- The check of a certificate against an instance. -/
private def check (i : DegreeConstrainedSpanningTreeInstance) (c : Certificate) : Bool :=
  decide (i.2.1.dedup = i.2.1) &&
    i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2.1)) &&
    decide ((treeOf i.2.1 c.1).length + 1 = i.1) && decide (c.2.length = i.1) &&
    (List.range c.2.length).all fun v =>
      decide ((edgesAt (treeOf i.2.1 c.1) v).length < i.2.2 + 1) &&
        (decide (v = 0) || descends (treeOf i.2.1 c.1) c.2 v)

private theorem polyCheck :
    PolyRaw fun z : DegreeConstrainedSpanningTreeInstance × Certificate => check z.1 z.2 := by
  unfold check treeOf edgesAt descends
  fun_prop

/-- The check of `(T, D)` against `(n, E, K)` passes exactly when `E` has no repeated entry, every
edge of `E` has distinct endpoints below `n` and a reversal outside `E`, `n` is one more than the
number of tree edges and equal to the number of stages, and every vertex `v < n` is an endpoint of
at most `K` tree edges and, unless `v = 0`, has a tree edge to a vertex of smaller stage. -/
private theorem check_iff {n K : ℕ} {E T : List (ℕ × ℕ)} {D : List ℕ} :
    check (n, E, K) (T, D) = true ↔
      (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧
        (treeOf E T).length + 1 = n ∧ D.length = n ∧
        ∀ v < n, (edgesAt (treeOf E T) v).length < K + 1 ∧
          (v = 0 ∨ ∃ w, ((v, w) ∈ treeOf E T ∨ (w, v) ∈ treeOf E T) ∧
            D.getD w 0 < D.getD v 0) := by
  have h (v : ℕ) : descends (treeOf E T) D v = true ↔
      ∃ w, ((v, w) ∈ treeOf E T ∨ (w, v) ∈ treeOf E T) ∧ D.getD w 0 < D.getD v 0 := by
    simp only [descends, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Prod.exists]
    constructor
    · rintro ⟨a, b, hab, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
      exacts [⟨b, .inl hab, h⟩, ⟨a, .inr hab, h⟩]
    · rintro ⟨w, hw | hw, h⟩
      exacts [⟨v, w, hw, .inl ⟨rfl, h⟩⟩, ⟨w, v, hw, .inr ⟨rfl, h⟩⟩]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range, Bool.or_eq_true, h, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hD => ?_
  rw [hD]

private theorem graph_adj_iff {n : ℕ} {T : List (ℕ × ℕ)} (a b : Fin n) :
    (edgeGraph n T).Adj a b ↔ a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ T ∨ ((b : ℕ), (a : ℕ)) ∈ T) := by
  simp [edgeGraph, SimpleGraph.fromRel_adj]

/-- A list `T` has a sublist of `m` entries that all have `v` as an endpoint exactly when at least
`m` entries of `T` have `v` as an endpoint. -/
private theorem exists_sublist_iff (T : List (ℕ × ℕ)) (v m : ℕ) :
    (∃ S : List (ℕ × ℕ), S.Sublist T ∧ S.length = m ∧ ∀ e ∈ S, e.1 = v ∨ e.2 = v) ↔
      m ≤ (edgesAt T v).length := by
  constructor
  · rintro ⟨S, hS, rfl, hv⟩
    have h := (hS.filter fun e => decide (e.1 = v) || decide (e.2 = v)).length_le
    rwa [List.filter_eq_self.2 fun e he => by simpa using hv e he] at h
  · refine fun h => ⟨(edgesAt T v).take m, (List.take_sublist _ _).trans List.filter_sublist,
      by simpa using h, fun e he => ?_⟩
    simpa using (List.mem_filter.1 (List.mem_of_mem_take he)).2

/-! ### Soundness and completeness -/

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound (i : DegreeConstrainedSpanningTreeInstance) (c : Certificate)
    (h : check i c = true) : WellFormed i ∧ DegreeConstrainedSpanningTreeFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨T, D⟩ := c
  obtain ⟨hE, hT, -, hv⟩ := check_iff.1 h
  have hn : 0 < n := by omega
  refine ⟨⟨hn, hE⟩, treeOf E T, List.filter_sublist, hE.1.filter _, by dsimp only; omega, ?_,
    fun v hvn hS => (hv v hvn).1.not_ge ((exists_sublist_iff _ _ _).1 hS)⟩
  -- Every vertex reaches `0`, by strong induction on its stage.
  have key (x : Fin n) : (edgeGraph n (treeOf E T)).Reachable x ⟨0, hn⟩ := by
    induction hx : D.getD x 0 using Nat.strong_induction_on generalizing x with
    | _ t ih =>
      subst hx
      obtain h0 | ⟨w, hw, hlt⟩ := (hv x x.isLt).2
      · rw [show x = ⟨0, hn⟩ from Fin.ext h0]
      · have hwE : w < n ∧ (x : ℕ) ≠ w := by
          obtain h | h := hw <;> have := hE.2 _ (List.mem_of_mem_filter h)
          exacts [⟨this.2.1, this.2.2.1⟩, ⟨this.1, this.2.2.1.symm⟩]
        exact ((graph_adj_iff x ⟨w, hwE.1⟩).2
          ⟨fun h => hwE.2 (congrArg Fin.val h), hw⟩).reachable.trans (ih _ hlt ⟨w, hwE.1⟩ rfl)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- **Completeness.** A well-formed feasible instance has an accepted certificate whose encoding has
at most `N²` bits, for `N` the length of the canonical encoding of the instance. The proof takes a
spanning tree and the distances to `0` in it. -/
private theorem check_complete (i : DegreeConstrainedSpanningTreeInstance)
    (h : WellFormed i ∧ DegreeConstrainedSpanningTreeFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨hn, hE⟩, T, hTE, -, hTlen, hconn, hdeg⟩ := h
  dsimp only at hn hE hTE hTlen hconn hdeg
  have hT : treeOf E T = T := by
    have h := hTE.filter fun e => decide (e ∈ T)
    rw [List.filter_eq_self.2 fun e he => by simpa using he] at h
    exact (h.eq_of_length_le
      ((hE.1.filter _).subperm fun e he => by simpa using (List.mem_filter.1 he).2).length_le).symm
  let D : List ℕ := List.ofFn fun x : Fin n => (edgeGraph n T).dist ⟨0, hn⟩ x
  have hD (x : Fin n) : D.getD x 0 = (edgeGraph n T).dist ⟨0, hn⟩ x := by simp [D]
  refine ⟨(T, D), check_iff.2 ⟨hE, by rw [hT]; omega, by simp [D], fun v hv => ?_⟩, ?_⟩
  · rw [hT]
    refine ⟨not_le.1 fun h => hdeg v hv ((exists_sublist_iff _ _ _).2 h), or_iff_not_imp_left.2
      fun h0 => ?_⟩
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hconn
      (s := ⟨0, hn⟩) (v := ⟨v, hv⟩) fun h => h0 (congrArg Fin.val h)
    exact ⟨p, ((graph_adj_iff _ _).1 hp).2, by rw [hD p, hD ⟨v, hv⟩]; exact Nat.lt_of_succ_le hd.le⟩
  · have h₁ := length_bitEncode_sublist hTE
    have h₂ : n ≤ (bitEncode E).length + 1 := by
      have := hTE.length_le.trans (length_le_length_bitEncode E)
      omega
    have h₃ : (bitEncode D).length ≤ D.length * (2 * (bitEncode n).length + 1) :=
      length_bitEncode_list_le fun d hd => by
        obtain ⟨x, rfl⟩ := (List.mem_ofFn' _ _).1 hd
        obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist ⟨0, hn⟩ x
        have h := hp.length_lt
        rw [hlen, Fintype.card_fin] at h
        simpa only [BinaryNatEncoding.length_bitEncode] using Nat.size_le_size h.le
    rw [List.length_ofFn] at h₃
    have h₄ := h₃.trans (Nat.mul_le_mul_right _ h₂)
    simp only [length_bitEncode_prod]
    generalize (bitEncode n).length = a, (bitEncode E).length = e, (bitEncode K).length = k at *
    nlinarith [Nat.zero_le (a * e), Nat.zero_le ((a + e + 1) * k)]

/-! ### Membership in NP -/

/-- **DEGREE-CONSTRAINED SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem degreeConstrainedSpanningTree_mem_NP :
    degreeConstrainedSpanningTreeDec ∈ Cslib.Complexity.NP := by
  have he := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have he' := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat (polyCanonical_prod he
    polyCanonical_nat)) (polyDecodable_prod polyDecodable_nat (polyDecodable_prod he'
    polyDecodable_nat)) (polyCanonical_prod he (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod he' (polyDecodable_list polyDecodable_nat)) (fun x => ?_) polyCheck
    check_sound (Polynomial.X ^ 2) fun i h => by
      simpa using check_complete i h
  cases h : bitDecode (α := DegreeConstrainedSpanningTreeInstance) x <;>
    simp [degreeConstrainedSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree
