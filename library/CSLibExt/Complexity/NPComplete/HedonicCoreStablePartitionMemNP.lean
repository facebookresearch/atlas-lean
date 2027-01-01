/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HedonicCoreStablePartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CORE STABLE PARTITION EXISTENCE in hedonic games belongs to NP

For an instance with players `0, …, n - 1`, a certificate `T` is a list that gives each player `p`
an entry `T[p] = (S, r)` of its own listing: the coalition `S` is the part `Π(p)` of `p` in a
partition `Π` of the players, and `r` is its rank. The check `check (i, T)` asks that:

* there are `n` listings and the instance is well formed (`WellFormed`), where two lists of players
  count as the same coalition when each includes the other (`sameSet`);
* `T[p]` is an entry of the listing of `p`, and every player `q` in the coalition of `T[p]` has the
  same coalition in `T[q]`, so that these coalitions are the parts of a partition;
* every coalition `S` listed by some player has a member `q` that ranks every entry of its own
  listing that lists `S` no better than `T[q]`.

A coalition that blocks `Π` is listed by each of its members, so the last item rules out every
blocking coalition. Conversely, in a core stable partition of a well-formed game every player `p`
lists its own part, since otherwise `{p}` blocks the partition.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with the
  core stable partition `Π`, and a well-formed instance with a core stable partition has a passing
  certificate with `n` entries, each taken from the instance.
* `polyCheck`: the check is raw polynomial-time.
* `hedonicCoreStablePartition_mem_NP`: CORE STABLE PARTITION EXISTENCE belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HedonicCoreStablePartition

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)

/-! ### The check -/

-- The certificate `T`: for each player `p`, the entry of its listing that lists its part.
private abbrev Certificate := List (List ℕ × ℕ)

-- The lists `S` and `S'` have the same members.
private def sameSet (S S' : List ℕ) : Bool :=
  (S.all fun a => decide (a ∈ S')) && S'.all fun a => decide (a ∈ S)

private theorem sameSet_iff {S S' : List ℕ} : sameSet S S' = true ↔ S.toFinset = S'.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Finset.ext_iff,
    List.mem_toFinset]
  exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩

-- The entry that the certificate `T` gives to player `p`.
private def own (T : Certificate) (p : ℕ) : List ℕ × ℕ := T.getD p ([], 0)

-- The listing of player `p` is well formed in a game with `n` players.
private def listingOk (n p : ℕ) (ℓ : List (List ℕ × ℕ)) : Bool :=
  (ℓ.all fun c => decide (p ∈ c.1) && c.1.all fun q => decide (q < n)) &&
    decide (ℓ.Pairwise fun c d => (!sameSet c.1 d.1) = true) &&
    ℓ.any fun c => sameSet c.1 [p] && ℓ.all fun d => decide (d.2 ≤ c.2)

-- Some member of the coalition `S` ranks no entry listing it better than its own part.
private def unblocked (L : List (List (List ℕ × ℕ))) (T : Certificate) (S : List ℕ) : Bool :=
  S.any fun q => (L.getD q []).all fun d => !sameSet d.1 S || decide ((own T q).2 ≤ d.2)

-- The check of a certificate against an instance.
private def check (z : HedonicCoreStablePartitionInstance × Certificate) : Bool :=
  decide (z.1.2.length = z.1.1) && (List.range z.1.2.length).all fun p =>
    listingOk z.1.1 p (z.1.2.getD p []) && decide (own z.2 p ∈ z.1.2.getD p []) &&
      ((own z.2 p).1.all fun q => sameSet (own z.2 q).1 (own z.2 p).1) &&
      (z.1.2.getD p []).all fun c => unblocked z.1.2 z.2 c.1

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem polyCheck : PolyRaw check := by
  unfold check listingOk unblocked own sameSet
  fun_prop

private theorem check_iff {i : HedonicCoreStablePartitionInstance} {T : Certificate} :
    check (i, T) = true ↔ WellFormed i ∧ ∀ p < i.1, own T p ∈ listing i p ∧
      (∀ q ∈ (own T p).1, (own T q).1.toFinset = (own T p).1.toFinset) ∧
      ∀ c ∈ listing i p, ∃ q ∈ c.1, ∀ d ∈ listing i q, d.1.toFinset = c.1.toFinset →
        (own T q).2 ≤ d.2 := by
  have hs {S S' : List ℕ} : sameSet S S' = false ↔ S.toFinset ≠ S'.toFinset := by
    rw [ne_eq, ← sameSet_iff, Bool.not_eq_true]
  simp only [check, listingOk, unblocked, WellFormed, listing, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_range,
    sameSet_iff, hs, List.Nodup, List.pairwise_map, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq, ne_eq, ← imp_iff_not_or, and_assoc]
  refine and_congr_right fun hn => ?_
  simp only [hn, ← forall₂_and, and_assoc]

/-! ### The check decides the problem -/

-- Soundness: a passing certificate gives a well-formed instance with a core stable partition.
private theorem check_sound {i : HedonicCoreStablePartitionInstance} {T : Certificate}
    (h : check (i, T) = true) : WellFormed i ∧ HedonicCoreStablePartitionFeasible i := by
  classical
  obtain ⟨hwf, hT⟩ := check_iff.mp h
  -- The partition of the players by their coalitions.
  let s : Setoid (Fin i.1) := Setoid.ker fun a => (own T a).1.toFinset
  refine ⟨hwf, Finpartition.ofSetoid s, fun S ⟨p, hpS⟩ => ?_⟩
  -- The entry of `q` lists the part of `q`.
  have hpart (q : Fin i.1) :
      (own T q).1.toFinset = ((Finpartition.ofSetoid s).part q).image Fin.val := by
    obtain ⟨hq, hin, -⟩ := hT q q.isLt
    ext x
    simp only [Finset.mem_image, List.mem_toFinset, Finpartition.mem_part_ofSetoid_iff_rel]
    constructor
    · intro hx
      exact ⟨⟨x, ((hwf.2 q q.isLt).1 _ hq).2 x hx⟩, Setoid.ker_def.mpr (hin x hx).symm, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' := ((hwf.2 b b.isLt).1 _ (hT b b.isLt).1).1
      rwa [← List.mem_toFinset, ← Setoid.ker_def.mp hb, List.mem_toFinset] at hb'
  by_cases hlist : ∃ c ∈ listing i p, c.1.toFinset = S.image Fin.val
  · obtain ⟨c, hc, hcS⟩ := hlist
    obtain ⟨q, hq, hqd⟩ := (hT p p.isLt).2.2 c hc
    obtain ⟨q', hq'S, rfl⟩ := Finset.mem_image.mp (hcS ▸ List.mem_toFinset.mpr hq)
    refine ⟨q', hq'S, fun ⟨d, hd, hdS, hlt⟩ => ?_⟩
    exact (hqd d hd (hdS.trans hcS.symm)).not_gt (hlt _ (hT q' q'.isLt).1 (hpart q'))
  · exact ⟨p, hpS, fun ⟨c, hc, hcS, _⟩ => hlist ⟨c, hc, hcS⟩⟩

-- In a core stable partition of a well-formed game, every player lists its own part: otherwise
-- the player's singleton blocks the partition.
private theorem exists_part_entry {i : HedonicCoreStablePartitionInstance} (hwf : WellFormed i)
    {P : Finpartition (Finset.univ : Finset (Fin i.1))} (hP : IsCoreStable i P) (q : Fin i.1) :
    ∃ c ∈ listing i q, c.1.toFinset = (P.part q).image Fin.val := by
  obtain ⟨p, hp, hnp⟩ := hP {q} (Finset.singleton_nonempty q)
  obtain rfl := Finset.mem_singleton.mp hp
  obtain ⟨c₀, hc₀, hc₀s, -⟩ := (hwf.2 p p.isLt).2.2
  by_contra hno
  exact hnp ⟨c₀, hc₀, by rw [hc₀s, Finset.image_singleton],
    fun c' hc' hc'T => absurd ⟨c', hc', hc'T⟩ hno⟩

-- Completeness: a well-formed instance with a core stable partition has a passing certificate
-- that lists one entry of the instance for each player.
private theorem check_complete {i : HedonicCoreStablePartitionInstance} (hwf : WellFormed i)
    (h : HedonicCoreStablePartitionFeasible i) : ∃ T : Certificate, check (i, T) = true ∧
      T.length = i.1 ∧ ∀ c ∈ T, ∃ ℓ ∈ i.2, c ∈ ℓ := by
  classical
  obtain ⟨P, hP⟩ := h
  choose t ht htP using exists_part_entry hwf hP
  have hown (q : Fin i.1) : own (List.ofFn t) q = t q := by simp [own, List.getD_eq_getElem?_getD]
  refine ⟨List.ofFn t, check_iff.mpr ⟨hwf, fun p hp => ?_⟩, List.length_ofFn, fun c hc => ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ q : Fin i.1, q.val = p := ⟨⟨p, hp⟩, rfl⟩
    rw [hown]
    refine ⟨ht p, fun q hq => ?_, fun c hc => ?_⟩
    · obtain ⟨q, hqp, rfl⟩ := Finset.mem_image.mp (htP p ▸ List.mem_toFinset.mpr hq)
      rw [hown, htP, htP,
        (P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).mp hqp]
    · obtain ⟨hpc, hcn⟩ := (hwf.2 p p.isLt).1 c hc
      -- The coalition of `c`, as a set of players.
      let S : Finset (Fin i.1) := Finset.univ.filter fun a => a.val ∈ c.1
      have hS : S.image Fin.val = c.1.toFinset := by
        ext x
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset]
        exact ⟨fun ⟨a, ha, hx⟩ => hx ▸ ha, fun hx => ⟨⟨x, hcn x hx⟩, hx, rfl⟩⟩
      obtain ⟨q, hqS, hnq⟩ := hP S ⟨p, by simp [S, hpc]⟩
      refine ⟨q, (Finset.mem_filter.mp hqS).2, fun d hd hdS => ?_⟩
      rw [hown]
      by_contra hlt
      refine hnq ⟨d, hd, hdS.trans hS.symm, fun d' hd' hd'T => ?_⟩
      rw [List.inj_on_of_nodup_map (hwf.2 q q.isLt).2.1 hd' (ht q) (hd'T.trans (htP q).symm)]
      exact not_le.mp hlt
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
    have hp : p.val < i.2.length := p.isLt.trans_eq hwf.1.symm
    refine ⟨_, List.getElem_mem hp, ?_⟩
    rw [← List.getD_eq_getElem _ [] hp]
    exact ht p

/-- **CORE STABLE PARTITION EXISTENCE in hedonic games (individually rational encoding) belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hedonicCoreStablePartition_mem_NP :
    hedonicCoreStablePartitionDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hc : PolyCanonical Certificate := polyCanonical_list (polyCanonical_prod
    (polyCanonical_list hn) hn)
  have dc : PolyDecodable Certificate := polyDecodable_list (polyDecodable_prod
    (polyDecodable_list dn) dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod hn (polyCanonical_list hc))
    (polyDecodable_prod dn (polyDecodable_list dc)) hc dc
    (P := fun i => WellFormed i ∧ HedonicCoreStablePartitionFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := HedonicCoreStablePartitionInstance) x <;>
      simp [hedonicCoreStablePartitionDec, h]
  · obtain ⟨T, hT, hlen, hmem⟩ := check_complete h.1 h.2
    have hL := PolyRaw.length_encode_snd_le i
    refine ⟨T, hT, (PolyRaw.length_encode_list_le T (bitEncode i).length fun c hc => ?_).trans ?_⟩
    · obtain ⟨ℓ, hℓ, hcℓ⟩ := hmem c hc
      exact ((PolyRaw.length_encode_mem_le hcℓ).trans (PolyRaw.length_encode_mem_le hℓ)).trans hL
    · simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat] using Nat.mul_le_mul_right _
        ((hlen.trans h.1.1.symm).le.trans ((PolyRaw.length_le_encode_list i.2).trans hL))

end MetaMathlibExt.Complexity.NPComplete.HedonicCoreStablePartition
