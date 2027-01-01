/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# OPEN SHOP `O3|p_ij=1;chains|ΣU_i` belongs to NP

This module proves `o3UnitChainsLateJobs_mem_NP`: the decision problem `o3UnitChainsLateJobsDec`
(defined in `CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsDefs`) belongs to
`Cslib.Complexity.NP`.

* **Schedule compression.** Given any feasible three-machine unit-time open-shop schedule on `n`
  jobs, replacing each start time `t` by the number of distinct occupied start times strictly below
  `t` preserves strict order among start times, never increases any start time, keeps every
  schedule constraint, does not increase the number of late jobs, and places all `3n` start times
  strictly below `3n`.
* **Certificate and check.** A certificate lists the start times of the jobs on each machine. The
  check on the decoded instance and certificate tests that the chain arcs name jobs and have
  pairwise different first and pairwise different second jobs, that the start times form a schedule,
  and that at most `K` jobs are late. Acyclicity of the arcs follows from the precedence
  inequalities on machine `0`. A yes-instance with an encoding of length `n` has an accepted
  certificate of encoded length at most `36 n² + 6 n + 3`, given by a compressed schedule.
* **Bit-string verifier.** `o3UnitChainsLateJobsVerify` checks a different certificate directly on
  bit strings: beside the start times it holds inverse tables for the machines, the arcs and the
  late jobs. The proof of membership does not use it.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsLateJobs

open MetaMathlibExt BitstringEncoding Computability
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Schedule compression -/

private theorem completionTime_eq_max {n : ℕ} (σ : Fin 3 → Fin n → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) (fun j k => σ k j) j =
      max (σ 0 j + 1) (max (σ 1 j + 1) (σ 2 j + 1)) := by
  unfold completionTime
  have h : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]

private theorem lt_completionTime_iff {n : ℕ} (σ : Fin 3 → Fin n → ℕ) (j : Fin n) (dj : ℕ) :
    dj < completionTime (fun _ _ => 1) (fun j k => σ k j) j ↔
      ¬ (σ 0 j < dj ∧ σ 1 j < dj ∧ σ 2 j < dj) := by
  rw [completionTime_eq_max]
  omega

/-- Compressing occupied time slots keeps feasibility, does not increase the number of late jobs,
and places every start time strictly below `3n`. -/
private theorem exists_bounded_schedule (i : F3UnitChainsLateJobsInstance)
    (h : O3UnitChainsLateJobsFeasible i) :
    ∃ σ : Fin 3 → Fin i.1.length → ℕ,
      IsUnitOpenShopSchedule 3 i.1.length i.2.1 σ ∧
      (∀ k j, σ k j < 3 * i.1.length) ∧
      (Finset.univ.filter fun j : Fin i.1.length =>
        i.1.get j < completionTime (fun _ _ => 1) (fun j k => σ k j) j).card ≤ i.2.2 := by
  classical
  obtain ⟨σ, hS, hcard⟩ := h
  let n := i.1.length
  let T : Finset ℕ := Finset.univ.image fun p : Fin 3 × Fin n => σ p.1 p.2
  let f : ℕ → ℕ := fun t => (T.filter (· < t)).card
  have hTcard : T.card ≤ 3 * n := by
    calc T.card ≤ (Finset.univ : Finset (Fin 3 × Fin n)).card := Finset.card_image_le
      _ = 3 * n := by simp
  have hmem : ∀ k j, σ k j ∈ T := fun k j =>
    Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩
  have hf_lt : ∀ {a b}, a ∈ T → a < b → f a < f b := by
    intro a b ha hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hab⟩
    · intro heq
      have hmem_b : a ∈ T.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← heq] at hmem_b
      exact lt_irrefl a (Finset.mem_filter.mp hmem_b).2
  have hf_le : ∀ t, f t ≤ t := by
    intro t
    calc (T.filter (· < t)).card ≤ (Finset.range t).card := by
          refine Finset.card_le_card fun x hx => ?_
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      _ = t := Finset.card_range t
  have hf_bound : ∀ {a}, a ∈ T → f a < 3 * n := by
    intro a ha
    have hlt : (T.filter (· < a)).card < T.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hmem_a : a ∈ T.filter (· < a) := heq.symm ▸ ha
      exact lt_irrefl a (Finset.mem_filter.mp hmem_a).2
    exact hlt.trans_le hTcard
  have hf_inj : ∀ {a b}, a ∈ T → b ∈ T → f a = f b → a = b := by
    intro a b ha hb heq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd heq (hf_lt ha hlt).ne
    · rfl
    · exact absurd heq.symm (hf_lt hb hgt).ne
  let σ' : Fin 3 → Fin n → ℕ := fun k j => f (σ k j)
  refine ⟨σ', ⟨?_, ?_, ?_⟩, fun k j => hf_bound (hmem k j), ?_⟩
  · intro k j₁ j₂ heq
    exact hS.1 k (hf_inj (hmem k j₁) (hmem k j₂) heq)
  · intro j k₁ k₂ heq
    exact hS.2.1 j (hf_inj (hmem k₁ j) (hmem k₂ j) heq)
  · intro a b hab k k'
    have hlt : σ k a < σ k' b := by have := hS.2.2 a b hab k k'; omega
    change f (σ k a) + 1 ≤ f (σ k' b)
    have := hf_lt (hmem k a) hlt
    omega
  · refine (Finset.card_le_card fun j hj => ?_).trans hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_completionTime_iff] at hj ⊢
    intro ⟨h0, h1, h2⟩
    exact hj ⟨(hf_le _).trans_lt h0, (hf_le _).trans_lt h1, (hf_le _).trans_lt h2⟩

/-! ### The certificate and decoded check -/

/-- The start time of job `j` on machine `k` in the certificate `c`, whose entry `k` lists the start
times on machine `k`. A missing entry is read as `0`. -/
private def start (c : List (List ℕ)) (k j : ℕ) : ℕ := (c.getD k []).getD j 0

/-- The check of a certificate `c` for the instance `(d, chains, K)`: the arcs have pairwise
different first jobs and pairwise different second jobs, both entries of every arc name jobs and
every operation of its first job starts before every operation of its second job, two operations
with the same start time have the same job exactly when they have the same machine, and at most `K`
jobs have an operation that starts at or after their due date. -/
private def check : F3UnitChainsLateJobsInstance × List (List ℕ) → Bool
  | ((d, chains, K), c) =>
    decide ((chains.map fun a => a.1).dedup = chains.map fun a => a.1) &&
    decide ((chains.map fun a => a.2).dedup = chains.map fun a => a.2) &&
    (chains.all fun a => decide (a.1 < d.length) && decide (a.2 < d.length) &&
      (List.range 3).all fun k => (List.range 3).all fun l =>
        decide (start c k a.1 < start c l a.2)) &&
    ((List.range d.length).all fun i => (List.range d.length).all fun j =>
      (List.range 3).all fun k => (List.range 3).all fun l =>
        !decide (start c k i = start c l j) || decide (decide (i = j) = decide (k = l))) &&
    decide (((List.range d.length).map fun j =>
      if (List.range 3).any fun k => decide (d.getD j 0 ≤ start c k j) then 1 else 0).sum ≤ K)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
/-- The check is a raw polynomial-time map on instances paired with certificates. -/
private theorem polyRaw_check : PolyRaw check := by
  unfold check start
  fun_prop

/-- The certificate `c` passes the check exactly when the instance `(d, chains, K)` is well formed
and the start times in `c` form a schedule with at most `K` late jobs. -/
private theorem check_iff {d : List ℕ} {chains : List (ℕ × ℕ)} {K : ℕ} {c : List (List ℕ)} :
    check ((d, chains, K), c) = true ↔ WellFormed (d, chains, K) ∧
      IsUnitOpenShopSchedule 3 d.length chains (fun k j => start c k j) ∧
      (Finset.univ.filter fun j : Fin d.length =>
        d.get j < completionTime (fun _ _ => 1) (fun j (k : Fin 3) => start c k j) j).card ≤ K := by
  have hcard : (Finset.univ.filter fun j : Fin d.length =>
      d.get j < completionTime (fun _ _ => 1) (fun j (k : Fin 3) => start c k j) j).card =
      ((List.range d.length).map fun j =>
        if (List.range 3).any fun k => decide (d.getD j 0 ≤ start c k j) then 1 else 0).sum := by
    rw [Finset.card_filter]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_range _).symm
    rw [List.getD_eq_getElem _ _ j.2]
    simp [completionTime, Finset.lt_sup_iff, Fin.exists_iff, Nat.lt_succ_iff]
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, List.mem_range,
    List.dedup_eq_self, ← hcard, ← imp_iff_not_or]
  constructor
  · rintro ⟨⟨⟨⟨h₁, h₂⟩, ha⟩, hs⟩, hK⟩
    refine ⟨⟨h₁.of_map _, fun a h => (ha a h).1, fun a h b h' => List.inj_on_of_nodup_map h₁ h h',
      fun a h b h' => List.inj_on_of_nodup_map h₂ h h', fun i hi => ?_⟩,
      ⟨fun k i j h => Fin.ext ((hs i i.2 j j.2 k k.2 k k.2 h).2 rfl),
        fun j k l h => Fin.ext ((hs j j.2 j j.2 k k.2 l l.2 h).1 rfl),
        fun i j h k l => (ha _ h).2 k k.2 l l.2⟩, hK⟩
    have hlt {a b : ℕ} (p : Relation.TransGen (fun i j => (i, j) ∈ chains) a b) :
        start c 0 a < start c 0 b := by
      induction p with
      | single e => exact (ha _ e).2 0 (by decide) 0 (by decide)
      | tail _ e ih => exact ih.trans ((ha _ e).2 0 (by decide) 0 (by decide))
    exact lt_irrefl _ (hlt hi)
  · rintro ⟨⟨hd, hn, h₁, h₂, -⟩, ⟨hm, hj, ha⟩, hK⟩
    refine ⟨⟨⟨⟨hd.map_on fun a h b h' => h₁ a h b h', hd.map_on fun a h b h' => h₂ a h b h'⟩,
      fun a h => ⟨hn a h, fun k hk l hl => ha ⟨_, (hn a h).1⟩ ⟨_, (hn a h).2⟩ h ⟨k, hk⟩ ⟨l, hl⟩⟩⟩,
      fun i hi j hj' k hk l hl h => ⟨?_, ?_⟩⟩, hK⟩
    · rintro rfl
      exact congrArg Fin.val (@hj ⟨i, hi⟩ ⟨k, hk⟩ ⟨l, hl⟩ h)
    · rintro rfl
      exact congrArg Fin.val (@hm ⟨k, hk⟩ ⟨i, hi⟩ ⟨j, hj'⟩ h)

/-- A well-formed feasible instance whose encoding has length `n` has a certificate that passes the
check and whose encoding has length at most `3 (2 n (6 n + 1) + 1) = 36 n² + 6 n + 3`. -/
private theorem exists_cert (i : F3UnitChainsLateJobsInstance)
    (h : WellFormed i ∧ O3UnitChainsLateJobsFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (3 * (2 * (Polynomial.X * (6 * Polynomial.X + 1)) + 1) : Polynomial ℕ).eval
        (bitEncode i).length := by
  obtain ⟨σ, hs, hlt, hK⟩ := exists_bounded_schedule i h.2
  have hc (k : Fin 3) (j : Fin i.1.length) :
      start (List.ofFn fun k => List.ofFn (σ k)) k j = σ k j := by
    simp [start, -List.ofFn_succ]
  refine ⟨List.ofFn fun k => List.ofFn (σ k), check_iff.mpr ⟨h.1, ?_, ?_⟩, ?_⟩
  · simpa only [hc] using hs
  · simpa only [hc] using hK
  · have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    refine (PolyRaw.length_encode_list_le _ _ fun r hr => ?_).trans_eq
      (congrArg (· * _) List.length_ofFn)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    refine (PolyRaw.length_encode_list_le _ (3 * i.1.length) fun t ht => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hlt k j).le
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul hn (by omega)

/-! ### The raw bitstring verifier -/

/-- **Certificate verifier for `O3|p_ij=1;chains|ΣU_i`.** Given a pair `(x, w)` of bit strings,
`o3UnitChainsLateJobsVerify (x, w)` returns `true` if and only if `x` is decodable under the
repository encoding as an instance `(d, chains, K)` of type `List ℕ × List (ℕ × ℕ) × ℕ`, `w` is
decodable under the repository encoding as a certificate
`((jobs, jobIds, mInv0, mInv1, mInv2), (arcIds, cInv1, cInv2), (lateInv, L, top))` of type
`(List ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × List ℕ × List ℕ × List ℕ × List ℕ) ×`
`(List ℕ × List ℕ × List ℕ) × (List ℕ × ℕ × ℕ)`
(with natural-number payloads decoded by `Computability.decodeNat`, so noncanonical binary natural
payloads are accepted), and the decoded fields satisfy:
- `jobIds` and `arcIds` are strictly increasing with all entries strictly below `top`;
- `jobs` has the length of `d` and of `jobIds`, with each entry `((s0, s1, s2), (jid, lidx))`
  at position `j` having `jid = jobIds[j]` and distinct start times `s0, s1, s2`, satisfying
  `mInv0.getD s0 0 = jid`, `mInv1.getD s1 0 = jid`, `mInv2.getD s2 0 = jid`, and either
  `s0 < d_j ∧ s1 < d_j ∧ s2 < d_j` or `lidx < lateInv.length ∧ lateInv.getD lidx 0 = jid`;
- `chains` has the length of `arcIds`, with each arc `(u, v)` matching `arcIds` via
  `cInv1.getD u 0 = aid` and `cInv2.getD v 0 = aid`, satisfying `u < d.length`, `v < d.length`,
  `u < jobs.length`, `v < jobs.length`, and `s_k(u) < s_{k'}(v)` for all `k, k' ∈ {0, 1, 2}`;
- `lateInv.length = L` and `L ≤ K`.

Source: derived here. -/
public def o3UnitChainsLateJobsVerify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  let d := firstFrame x
  let chains := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let g1 := firstFrame w
  let jobs := firstFrame g1
  let jobIds := firstFrame (afterFrame g1)
  let m0 := firstFrame (afterFrame (afterFrame g1))
  let m1 := firstFrame (afterFrame (afterFrame (afterFrame g1)))
  let m2 := afterFrame (afterFrame (afterFrame (afterFrame g1)))
  let g2 := firstFrame (afterFrame w)
  let arcIds := firstFrame g2
  let c1 := firstFrame (afterFrame g2)
  let c2 := afterFrame (afterFrame g2)
  let g3 := afterFrame (afterFrame w)
  let linv := firstFrame g3
  let L := firstFrame (afterFrame g3)
  let top := afterFrame (afterFrame g3)
  (bitDecode (α := F3UnitChainsLateJobsInstance) x).isSome &&
    (bitDecode (α :=
      (List ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × List ℕ × List ℕ × List ℕ × List ℕ) ×
      (List ℕ × List ℕ × List ℕ) × (List ℕ × ℕ × ℕ)) w).isSome &&
    (jobIds.isEmpty ||
      all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] jobIds
        (afterFrame jobIds ++ delimit top)) &&
    all2 (fun _ e jid => decide (decodeNat (firstFrame (afterFrame e)) = decodeNat jid)) []
      jobs jobIds &&
    all2 (fun ctx dj je =>
      let rm0 := firstFrame ctx
      let rm1 := firstFrame (afterFrame ctx)
      let rm2 := firstFrame (afterFrame (afterFrame ctx))
      let rlinv := afterFrame (afterFrame (afterFrame ctx))
      let st := firstFrame je
      let s0 := firstFrame st
      let s1 := firstFrame (afterFrame st)
      let s2 := afterFrame (afterFrame st)
      let jid := firstFrame (afterFrame je)
      let lidx := afterFrame (afterFrame je)
      !decide (decodeNat s0 = decodeNat s1) &&
        !decide (decodeNat s0 = decodeNat s2) &&
        !decide (decodeNat s1 = decodeNat s2) &&
        decide (decodeNat (frameAt s0 rm0) = decodeNat jid) &&
        decide (decodeNat (frameAt s1 rm1) = decodeNat jid) &&
        decide (decodeNat (frameAt s2 rm2) = decodeNat jid) &&
        ((decide (decodeNat s0 < decodeNat dj) &&
            decide (decodeNat s1 < decodeNat dj) &&
            decide (decodeNat s2 < decodeNat dj)) ||
          (frameLt lidx rlinv && decide (decodeNat (frameAt lidx rlinv) = decodeNat jid))))
      (delimit m0 ++ (delimit m1 ++ (delimit m2 ++ linv))) d jobs &&
    (arcIds.isEmpty ||
      all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] arcIds
        (afterFrame arcIds ++ delimit top)) &&
    all2 (fun ctx arc aid =>
      decide (decodeNat (frameAt (firstFrame arc) (firstFrame ctx)) = decodeNat aid) &&
        decide (decodeNat (frameAt (afterFrame arc) (afterFrame ctx)) = decodeNat aid))
      (delimit c1 ++ c2) chains arcIds &&
    allF (fun ctx arc =>
      let rd := firstFrame ctx
      let rjobs := afterFrame ctx
      let u := firstFrame arc
      let v := afterFrame arc
      let us := firstFrame (frameAt u rjobs)
      let vs := firstFrame (frameAt v rjobs)
      let u0 := firstFrame us
      let u1 := firstFrame (afterFrame us)
      let u2 := afterFrame (afterFrame us)
      let v0 := firstFrame vs
      let v1 := firstFrame (afterFrame vs)
      let v2 := afterFrame (afterFrame vs)
      frameLt u rd && frameLt v rd && frameLt u rjobs && frameLt v rjobs &&
        decide (decodeNat u0 < decodeNat v0) &&
        decide (decodeNat u0 < decodeNat v1) &&
        decide (decodeNat u0 < decodeNat v2) &&
        decide (decodeNat u1 < decodeNat v0) &&
        decide (decodeNat u1 < decodeNat v1) &&
        decide (decodeNat u1 < decodeNat v2) &&
        decide (decodeNat u2 < decodeNat v0) &&
        decide (decodeNat u2 < decodeNat v1) &&
        decide (decodeNat u2 < decodeNat v2))
      (delimit d ++ jobs) chains &&
    frameCountEq L linv &&
    !decide (decodeNat K < decodeNat L)

/-! ### Membership in NP -/

/-- **OPEN SHOP `O3|p_ij=1;chains|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem o3UnitChainsLateJobs_mem_NP :
    o3UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ O3UnitChainsLateJobsFeasible i)
    (polyCanonical_prod (polyCanonical_list hc)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) hc))
    (polyDecodable_prod (polyDecodable_list hd)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) hd))
    (polyCanonical_list (polyCanonical_list hc)) (polyDecodable_list (polyDecodable_list hd))
    (fun x => ?_) polyRaw_check (fun i c h => ?_) _ exists_cert
  · unfold o3UnitChainsLateJobsDec
    cases bitDecode (α := F3UnitChainsLateJobsInstance) x <;> simp
  · obtain ⟨hw, hs, hK⟩ := check_iff.mp h
    exact ⟨hw, _, hs, hK⟩

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsLateJobs
