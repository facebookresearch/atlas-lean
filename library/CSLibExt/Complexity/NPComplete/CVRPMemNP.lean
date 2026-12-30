/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CVRPDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CAPACITATED VEHICLE ROUTING belongs to NP

For an instance `(n, d, D, m, C, K)` the certificate is just a list of routes. The verifier checks
that `d` lists `n` demands, that `D` is an `(n + 1)` by `(n + 1)` distance matrix, and that at most
`m` routes together list `n` distinct customers below `n`. It computes the demand of each route
from `d` and its length from `D` to check capacity `C` per route and total length at most `K`.

* `check_sound`: the distinct customers exhaust the range below `n`, and the routes of a passing
  certificate witness feasibility of a well-formed instance.
* `check_complete`: for a well-formed feasible instance with canonical encoding of length `X`,
  keeping each nonempty route of a solution once gives an accepted witness of encoded length at
  most `2 * (X * (2 * X + 1)) + X`.
* `cvrp_mem_NP` applies `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` to this check.

Credits for the original bit-string verifier, now replaced by `mem_NP_of_polyRaw` and the
`PolyRaw` list operations: the decoding and zip proofs followed the private
`decodeNat_eq_of_decode`, `size_decodeNat_le`, `map_eq_of_zip` and `mem_zip_map_self` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` (the first two also in
`CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP`). The frame and multiplicity
proofs followed `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`'s
`unframeBits_frames`, `natStep`, `natFinish`, `scan_nat_aux`, `scan_nat`, `polyMap2` and
`countCheck_frames` (the two steps of the scan are also the private `normStep` and `normFinish` of
`CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsMemNP`); the original sum test followed
its SUBSET-SUM guard `guard`. The original encoding bounds followed the private `list_encode_le` of
`CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`, the
private `length_encode_pair` of `CSLibExt.Computability.Complexity.OracleNPCoNPSeparation` and
`csp_s2_gen_pair` of `CSLibExt.Computability.Complexity.Karp.BinaryCspCorrect`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CVRP

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- Check that `d` has length `n`, `D` has `n + 1` rows of length `n + 1`, and at most `m` routes
list `n` distinct customers below `n`, with demand at most `C` per route and total length at most
`K`. -/
private def check (i : CVRPInstance) (R : List (List ℕ)) : Bool :=
  decide (i.2.1.length = i.1) && decide (i.2.2.1.length = i.1 + 1) &&
    i.2.2.1.all (fun row => decide (row.length = i.1 + 1)) &&
    decide (R.length ≤ i.2.2.2.1) && decide (R.flatten.dedup = R.flatten) &&
    decide (R.flatten.length = i.1) && R.flatten.all (fun v => decide (v < i.1)) &&
    R.all (fun r => decide ((r.map fun v => i.2.1.getD v 0).sum ≤ i.2.2.2.2.1)) &&
    decide ((R.map fun r => RouteLength i.2.2.1 i.1 r).sum ≤ i.2.2.2.2.2)

-- The consecutive pairs of a nonempty list followed by one more entry.
private theorem zip_tail_append {α : Type} :
    ∀ (l : List α) (x : α), l ≠ [] →
      l.zip (l.tail ++ [x]) = l.zip l.tail ++ [(l.getLast?.getD x, x)]
  | [], _, h => absurd rfl h
  | [a], x, _ => rfl
  | a :: b :: t, x, _ => by
    have ih := zip_tail_append (b :: t) x (by simp)
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons] at ih ⊢
    rw [ih]
    simp [List.getLast?_cons_cons]

/-- The empty route has length zero. For a nonempty route, sum the distances of the steps from
`o` through the route back to `o`, reading missing entries of `D` as zero. -/
private theorem routeLength_eq (D : List (List ℕ)) (o : ℕ) (route : List ℕ) :
    RouteLength D o route = if route = [] then 0 else
      (((o :: route).zip (route ++ [o])).map fun p => (D.getD p.1 []).getD p.2 0).sum := by
  cases route with
  | nil => rfl
  | cons first rest =>
    have hz := zip_tail_append (first :: rest) o (by simp)
    simp only [List.tail_cons] at hz
    rw [RouteLength, ite_eq_right (by simp), List.cons_append, List.zip_cons_cons, hz]
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
      List.sum_nil, List.tail_cons]
    ring

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyCheck : PolyRaw (fun z : CVRPInstance × List (List ℕ) => check z.1 z.2) := by
  simp only [check, routeLength_eq]
  fun_prop

/-- **Soundness.** A passing certificate gives a well-formed instance whose customers are served by
its routes. -/
private theorem check_sound {i : CVRPInstance} {R : List (List ℕ)} (h : check i R = true) :
    WellFormed i ∧ CVRPFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self,
    and_assoc] at h
  obtain ⟨hd, hD, hrows, hm, hnd, hlen, hlt, hdem, hsum⟩ := h
  obtain ⟨hnodup, hdisj⟩ := List.nodup_flatten.1 hnd
  refine ⟨⟨hd, hD, hrows⟩, R, hm, fun r hr => ⟨hnodup r hr, fun v hv =>
    hlt v (List.mem_flatten.2 ⟨r, hr, hv⟩)⟩, ?_, hdem, hsum⟩
  intro v hv
  have hmem := FrameRows.mem_of_nodup_of_lt_of_length_le hnd hlt hlen.ge hv
  obtain ⟨r, hr, hvr⟩ := List.mem_flatten.1 hmem
  refine ⟨r, hr, hvr, fun r' hr' hvr' => ?_⟩
  by_contra hne
  exact hdisj.forall hr' hr hne hvr' hvr

/-- **Completeness.** For a well-formed feasible instance whose canonical encoding has length `X`,
there are routes passing the check with encoded length at most `2 * (X * (2 * X + 1)) + X`. -/
private theorem check_complete {i : CVRPInstance} (hw : WellFormed i) (hf : CVRPFeasible i) :
    ∃ R : List (List ℕ), check i R = true ∧
      (bitEncode R).length ≤ 2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) +
        (bitEncode i).length := by
  obtain ⟨routes, hlen, hroutes, hcov, hdem, hsum⟩ := hf
  set R := (routes.filter fun r => decide (r ≠ [])).dedup with hR
  have hsub : R.Sublist routes := (List.dedup_sublist _).trans List.filter_sublist
  have hmemR (r : List ℕ) : r ∈ R ↔ r ∈ routes ∧ r ≠ [] := by
    simp [hR, List.mem_dedup, List.mem_filter]
  have hlt : ∀ v ∈ R.flatten, v < i.1 := by
    intro v hv
    obtain ⟨r, hr, hvr⟩ := List.mem_flatten.1 hv
    exact (hroutes r ((hmemR r).1 hr).1).2 v hvr
  have hnd : R.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun r hr => (hroutes r ((hmemR r).1 hr).1).1,
      (List.nodup_dedup _).pairwise_of_forall_ne fun a ha b hb hne => ?_⟩
    intro v hva hvb
    have hv : v < i.1 := (hroutes a ((hmemR a).1 ha).1).2 v hva
    obtain ⟨r, -, -, huniq⟩ := hcov v hv
    exact hne ((huniq a ((hmemR a).1 ha).1 hva).trans (huniq b ((hmemR b).1 hb).1 hvb).symm)
  have hflen : R.flatten.length = i.1 := by
    have hperm : List.Perm R.flatten (List.range i.1) := by
      rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
      intro v
      rw [List.mem_range]
      refine ⟨hlt v, fun hv => ?_⟩
      obtain ⟨r, hr, hvr, -⟩ := hcov v hv
      exact List.mem_flatten.2 ⟨r, (hmemR r).2 ⟨hr, List.ne_nil_of_mem hvr⟩, hvr⟩
    rw [hperm.length_eq, List.length_range]
  refine ⟨R, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self,
      and_assoc]
    exact ⟨hw.1, hw.2.1, hw.2.2, hsub.length_le.trans hlen, hnd, hflen, hlt,
      fun r hr => hdem r (hsub.subset hr),
      ((hsub.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hsum⟩
  · -- Framing doubles the bits and adds one bit per route, at most one per customer here.
    have henc (S : List (List ℕ)) (hne : ∀ r ∈ S, r ≠ []) :
        (bitEncode S).length ≤ 2 * (bitEncode S.flatten).length + S.flatten.length := by
      induction S with
      | nil => simp [PolyRaw.encode_nil]
      | cons r rs ih =>
        have hr := List.length_pos_of_ne_nil (hne r (by simp))
        have ht := ih fun s hs => hne s (List.mem_cons_of_mem _ hs)
        rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.flatten_cons,
          PolyRaw.encode_append, List.length_append, List.length_append]
        omega
    have hn : i.1 ≤ (bitEncode i).length := by
      rw [← hw.1]
      exact (PolyRaw.length_le_encode_list _).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have hlen' := hflen.le.trans hn
    have hbits := bounded_nat_list_encode_length_le R.flatten _ hlen' fun v hv =>
      (hlt v hv).trans_le hn
    exact (henc R fun r hr => ((hmemR r).1 hr).2).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ hbits) hlen')

/-- **CAPACITATED VEHICLE ROUTING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cvrp_mem_NP :
    cvrpDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have hcI : PolyCanonical CVRPInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc
      (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
  have hdI : PolyDecodable CVRPInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd
      (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CVRPFeasible i) hcI hdI
    (polyCanonical_list hc) (polyDecodable_list hd) (fun x => ?_) polyCheck
    (fun _ _ h => check_sound h) (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + Polynomial.X) ?_
  · cases hx : bitDecode (α := CVRPInstance) x <;> simp [cvrpDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.CVRP
