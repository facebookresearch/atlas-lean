/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Two parallel machines with a single server, equal setups, makespan, belongs to NP

This module proves `singleServerTwoMachinesEqualSetupMakespan_mem_NP`. Two intervals `[a, b)` and
`[c, d)` of natural numbers are disjoint exactly when `min b d ≤ max a c` (`sepOk_iff`). This
comparison allows empty intervals and intervals that meet end to start.

A certificate for an instance `(s, P, K)` lists, for each job `j`, a row and a tag:

* the row is the machine of `j` (`true` for the machine `1`), the start `t` of its setup, the end
  `e` of its setup and its completion time `C`;
* the tags are lists of Booleans. The verifier requires distinct tags so that it can skip
  comparing a job with itself.

On the decoded instance and certificate, `check` requires `e = t + s`, `C = e + p_j` and `C ≤ K`
for every job. Jobs with different tags must have disjoint setups and, if they use the same
machine, disjoint intervals `[t, C)`. A passing certificate gives a schedule (`check_sound`).

Given a single-server schedule on two machines that finishes every job by `K`, `certOf` builds
a passing certificate (`check_complete`). Each time in a row needs at most as many bits as `K`,
and the tag of job `j` consists of `j` copies of `true`. This gives a quadratic bound on the
encoded length of this witness in terms of the canonical instance length. The shared theorem
`mem_NP_of_polyRaw` handles decoding and gives a polynomial bound in the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Disjoint intervals -/

-- `[a, b)` and `[c, d)` are disjoint: one of them is empty or one ends before the other starts.
private def sepOk (a b c d : ℕ) : Bool :=
  decide (b ≤ a) || decide (b ≤ c) || decide (d ≤ a) || decide (d ≤ c)

private theorem sepOk_iff (a b c d : ℕ) :
    sepOk a b c d = true ↔ Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico, min_le_iff,
    le_max_iff, le_max_iff]
  simp only [sepOk, Bool.or_eq_true, decide_eq_true_eq]
  tauto

/-! ### The certificate -/

-- The row of a job: its machine (`true` for the machine `1`), the start `t` of its setup, the end
-- `e` of its setup and its completion time `C`.
private abbrev Row := Bool × ℕ × ℕ × ℕ

/-! ### The check on decoded instances -/

-- The row `r` of a job with processing time `p`: its setup ends `s` after it starts, the job
-- completes `p` after its setup ends, and by `K`.
private def jobOk (s K : ℕ) (r : Row) (p : ℕ) : Bool :=
  decide (r.2.1 + s = r.2.2.1) && decide (r.2.2.1 + p = r.2.2.2) && decide (r.2.2.2 ≤ K)

-- The rows of two different jobs: their setups are disjoint, and on the same machine so are the
-- intervals from the start of the setup to the completion.
private def pairOk (r r' : Row) : Bool :=
  sepOk r.2.1 r.2.2.1 r'.2.1 r'.2.2.1 && (r.1 != r'.1 || sepOk r.2.1 r.2.2.2 r'.2.1 r'.2.2.2)

-- The check of a certificate `(R, U)`, a row and a tag for each job, against a decoded instance
-- `(s, P, K)`.
private def check (i : SingleServerTwoMachinesEqualSetupMakespanInstance)
    (T : List Row × List (List Bool)) : Bool :=
  (decide (T.1.length = i.2.1.length) && (T.1.zip i.2.1).all fun q => jobOk i.1 i.2.2 q.1 q.2) &&
    (decide (T.1.length = T.2.length) && (T.1.zip T.2).all fun q =>
      (T.1.zip T.2).all fun q' => q.2 == q'.2 || pairOk q.1 q'.1) &&
    decide T.2.Nodup

/-! ### Soundness -/

/-- **Soundness.** A passing certificate gives a single-server schedule on two machines that
completes every job by `K`. -/
private theorem check_sound {i : SingleServerTwoMachinesEqualSetupMakespanInstance}
    {T : List Row × List (List Bool)} (h : check i T = true) :
    SingleServerTwoMachinesEqualSetupMakespanFeasible i := by
  obtain ⟨s, P, K⟩ := i
  obtain ⟨R, U⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hRP, hjobs⟩, hRU, hpairs⟩, hU⟩ := h
  have hmem : ∀ {α β : Type} {l : List α} {l' : List β} (j : ℕ) (hj : j < l.length)
      (hj' : j < l'.length), (l[j], l'[j]) ∈ l.zip l' :=
    fun j hj hj' => List.mem_iff_getElem.2 ⟨j, by simp [hj, hj'], by simp⟩
  have hR : ∀ j : Fin P.length, (j : ℕ) < R.length := fun j => by rw [hRP]; exact j.2
  have hUl : ∀ j : Fin P.length, (j : ℕ) < U.length := fun j => by rw [← hRU]; exact hR j
  have hjob : ∀ j : Fin P.length, jobOk s K (R[(j : ℕ)]'(hR j)) P[(j : ℕ)] = true := fun j =>
    hjobs _ (hmem j (hR j) j.2)
  have hpair : ∀ j k : Fin P.length, j ≠ k →
      pairOk (R[(j : ℕ)]'(hR j)) (R[(k : ℕ)]'(hR k)) = true := by
    intro j k hjk
    have h₁ := hpairs _ (hmem j (hR j) (hUl j)) _ (hmem k (hR k) (hUl k))
    have hne : (U[(j : ℕ)]'(hUl j) == U[(k : ℕ)]'(hUl k)) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun he => hjk (Fin.ext ((List.Nodup.getElem_inj_iff hU).1 he))
    simpa [hne] using h₁
  have hjob' : ∀ j : Fin P.length, (R[(j : ℕ)]'(hR j)).2.2.1 = (R[(j : ℕ)]'(hR j)).2.1 + s ∧
      (R[(j : ℕ)]'(hR j)).2.2.2 = (R[(j : ℕ)]'(hR j)).2.1 + s + P.get j ∧
      (R[(j : ℕ)]'(hR j)).2.2.2 ≤ K := by
    intro j
    have := hjob j
    simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1.1.symm, ?_, this.2⟩
    rw [← this.1.2, ← this.1.1, List.get_eq_getElem]
  refine ⟨fun j => if (R[(j : ℕ)]'(hR j)).1 then 1 else 0, fun j => (R[(j : ℕ)]'(hR j)).2.1,
    ⟨fun j k hjk => ?_, fun j k hjk hμ => ?_⟩, fun j => ?_⟩
  · have hp := hpair j k hjk
    simp only [pairOk, Bool.and_eq_true] at hp
    rw [← (hjob' j).1, ← (hjob' k).1]
    exact (sepOk_iff _ _ _ _).1 hp.1
  · have hp := hpair j k hjk
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hp
    have hb : (R[(j : ℕ)]'(hR j)).1 = (R[(k : ℕ)]'(hR k)).1 := by
      dsimp only at hμ
      cases hj : (R[(j : ℕ)]'(hR j)).1 <;> cases hk : (R[(k : ℕ)]'(hR k)).1 <;>
        simp_all
    rw [← (hjob' j).2.1, ← (hjob' k).2.1]
    exact (sepOk_iff _ _ _ _).1 (hp.2.resolve_left (not_not.2 hb))
  · rw [← (hjob' j).2.1]
    exact (hjob' j).2.2

/-! ### Completeness -/

-- The certificate of a schedule `(μ, t)` with setup time `s` and processing times `p`: the tag of
-- the job `j` is `j` copies of `true`.
private def certOf {n : ℕ} (s : ℕ) (p : Fin n → ℕ) (μ : Fin n → Fin 2) (t : Fin n → ℕ) :
    List Row × List (List Bool) :=
  (List.ofFn fun j => (decide (μ j = 1), t j, t j + s, t j + s + p j),
    List.ofFn fun j : Fin n => List.replicate j true)

/-- **Completeness.** The certificate of a single-server schedule on two machines that completes
every job by `K` passes. -/
private theorem check_complete {s K : ℕ} {P : List ℕ} {μ : Fin P.length → Fin 2}
    {t : Fin P.length → ℕ} (hs : IsSingleServerSchedule (fun _ => s) P.get μ t)
    (hK : ∀ j, t j + s + P.get j ≤ K) : check (s, P, K) (certOf s P.get μ t) = true := by
  obtain ⟨hserver, hmachine⟩ := hs
  have hjobs : ((certOf s P.get μ t).1.zip P).all (fun q => jobOk s K q.1 q.2) = true := by
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hq
    simp only [certOf, List.length_zip, List.length_ofFn, min_self] at hm
    have := hK ⟨m, hm⟩
    simp only [certOf, List.getElem_zip, List.getElem_ofFn, List.get_eq_getElem] at this ⊢
    simp [jobOk, this]
  have hpairs : ((certOf s P.get μ t).1.zip (certOf s P.get μ t).2).all (fun q =>
      ((certOf s P.get μ t).1.zip (certOf s P.get μ t).2).all fun q' =>
        q.2 == q'.2 || pairOk q.1 q'.1) = true := by
    rw [List.all_eq_true]
    intro q hq
    rw [List.all_eq_true]
    intro q' hq'
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hq
    obtain ⟨m', hm', rfl⟩ := List.mem_iff_getElem.1 hq'
    simp only [certOf, List.length_zip, List.length_ofFn, min_self] at hm hm'
    simp only [certOf, List.getElem_zip, List.getElem_ofFn]
    by_cases hmm : m = m'
    · subst hmm
      simp
    · have hne : (⟨m, hm⟩ : Fin P.length) ≠ ⟨m', hm'⟩ := fun h => hmm (Fin.mk.inj h)
      have h₁ := (sepOk_iff _ _ _ _).2 (hserver _ _ hne)
      have h₂ : (decide (μ ⟨m, hm⟩ = 1) != decide (μ ⟨m', hm'⟩ = 1) ||
          sepOk (t ⟨m, hm⟩) (t ⟨m, hm⟩ + s + P.get ⟨m, hm⟩) (t ⟨m', hm'⟩)
            (t ⟨m', hm'⟩ + s + P.get ⟨m', hm'⟩)) = true := by
        by_cases hμ : μ ⟨m, hm⟩ = μ ⟨m', hm'⟩
        · rw [(sepOk_iff _ _ _ _).2 (hmachine _ _ hne hμ), Bool.or_true]
        · have hb : decide (μ ⟨m, hm⟩ = 1) ≠ decide (μ ⟨m', hm'⟩ = 1) := by
            intro hb
            apply hμ
            have h0 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
            rcases h0 (μ ⟨m, hm⟩) with ha | ha <;> rcases h0 (μ ⟨m', hm'⟩) with hc | hc <;>
              simp_all
          simp [hb]
      simp only [pairOk, h₁, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
      right
      simpa [List.get_eq_getElem] using h₂
  have hnodup : (certOf s P.get μ t).2.Nodup := by
    simp only [certOf]
    refine List.nodup_ofFn.2 fun a b hab => Fin.ext ?_
    simpa using congrArg List.length hab
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨by simp [certOf], hjobs⟩, by simp [certOf], hpairs⟩, hnodup⟩

/-! ### Encoding length of the constructed witness -/

/-- If every job completes by `K`, the certificate built by `certOf` has at most
`26 (n + 1)²` bits, where `n` is the canonical encoding length of `(s, P, K)`. -/
private theorem length_certOf_le {s K : ℕ} {P : List ℕ} (μ : Fin P.length → Fin 2)
    (t : Fin P.length → ℕ) (hK : ∀ j, t j + s + P.get j ≤ K) :
    (bitEncode (certOf s P.get μ t)).length ≤ 26 * ((bitEncode (s, P, K)).length + 1) ^ 2 := by
  let n := (bitEncode (s, P, K)).length
  have ⟨hn, hm⟩ : P.length ≤ n ∧ K.size ≤ n := by
    have := PolyRaw.length_le_encode_list P
    simp only [n, PolyTimeKit.length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hrow : ∀ r ∈ (certOf s P.get μ t).1, (bitEncode r).length ≤ 5 * n + 5 := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr
    have hj := hK j
    have ht := Nat.size_le_size (show t j ≤ K by omega)
    have he := Nat.size_le_size (show t j + s ≤ K by omega)
    have hc := Nat.size_le_size hj
    simp only [PolyTimeKit.length_bitEncode_prod, PolyTimeKit.length_bitEncode_bool,
      BinaryNatEncoding.length_bitEncode]
    omega
  have htag : ∀ u ∈ (certOf s P.get μ t).2, (bitEncode u).length ≤ 3 * n := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    rw [length_bitEncode_bits, List.length_replicate]
    exact Nat.mul_le_mul_left _ (j.isLt.le.trans hn)
  have hR := PolyTimeKit.length_bitEncode_list_le hrow
  have hU := PolyTimeKit.length_bitEncode_list_le htag
  rw [PolyTimeKit.length_bitEncode_prod]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hR) 1) hU).trans ?_
  simp only [certOf, List.length_ofFn]
  nlinarith [Nat.mul_le_mul_right n hn]

/-! ### The typed verifier -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private theorem polyCheck : PolyRaw (fun z : SingleServerTwoMachinesEqualSetupMakespanInstance ×
    (List Row × List (List Bool)) => check z.1 z.2) := by
  simp only [check, jobOk, pairOk, sepOk, bne, beq_eq_decide, ← List.dedup_eq_self]
  fun_prop

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, makespan (`P2;S1|s_i=s|Cmax`)
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem singleServerTwoMachinesEqualSetupMakespan_mem_NP :
    singleServerTwoMachinesEqualSetupMakespanDec ∈ Cslib.Complexity.NP := by
  have cr : PolyCanonical Row := polyCanonical_prod polyCanonical_bool
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have dr : PolyDecodable Row := polyDecodable_prod polyDecodable_bool
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine mem_NP_of_polyRaw (P := SingleServerTwoMachinesEqualSetupMakespanFeasible)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list cr)
      (polyCanonical_list (polyCanonical_list polyCanonical_bool)))
    (polyDecodable_prod (polyDecodable_list dr)
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)))
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.C 26 * (Polynomial.X + 1) ^ 2) ?_
  · classical
    intro x
    cases hx : bitDecode (α := SingleServerTwoMachinesEqualSetupMakespanInstance) x <;>
      simp [singleServerTwoMachinesEqualSetupMakespanDec, hx, WellFormed]
  · rintro ⟨s, P, K⟩ ⟨μ, t, hs, hK⟩
    exact ⟨certOf s P.get μ t, check_complete hs hK, by simpa using length_certOf_le μ t hK⟩

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
