/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RomanDominationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# ROMAN DOMINATION belongs to NP

A certificate for an instance `(n, E, K)` is a list `Z` of pairs `(v, u)`: the vertex `v` has label
`0` and its neighbor `u` has label `2`. Every vertex that no pair names has label `1`. The test
`check (n, E, K) Z` asks that

* `(n, E, K)` is well formed;
* the first entries of the pairs are distinct, and none of them is the second entry of a pair;
* every pair of `Z` is an edge of `E`, in one of its two orders;
* `n + |W| ≤ K + |Z|`, where `W` is the set of the second entries of the pairs.

The labels then sum to `n + |W| - |Z|`.

* `check_sound`: if `check (n, E, K) Z` is true, then `(n, E, K)` is well formed and has a Roman
  dominating function of weight at most `K`.
* `check_complete`: a well-formed instance with a Roman dominating function of weight at most `K`
  has a list `Z` that passes `check` and has encoded length at most `3 N (N + 1)`, where `N` is the
  encoded length of the instance. The list pairs every vertex of label `0` with a neighbor of
  label `2`.
* `romanDomination_mem_NP`: ROMAN DOMINATION belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RomanDomination

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check -/

/-- The test of a list `Z` of pairs `(v, u)`, a vertex `v` of label `0` with a neighbor `u` of
label `2`, for the instance `(n, E, K)`: the instance is well formed, the first entries of the
pairs are distinct and are not second entries, every pair is an edge of `E` in one of its two
orders, and `n + |W| ≤ K + |Z|` for the set `W` of the second entries. -/
private def check (i : RomanDominationInstance) (Z : List (ℕ × ℕ)) : Bool :=
  decide (i.2.1.dedup = i.2.1) &&
  (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ i.2.1)) &&
  decide ((Z.map (·.1)).dedup = Z.map (·.1)) &&
  (Z.all fun p => !decide (p.2 ∈ Z.map (·.1)) &&
    (decide ((p.1, p.2) ∈ i.2.1) || decide ((p.2, p.1) ∈ i.2.1))) &&
  !decide (i.2.2 + Z.length < i.1 + (Z.map (·.2)).dedup.length)

private theorem polyRaw_check :
    PolyRaw fun q : RomanDominationInstance × List (ℕ × ℕ) => check q.1 q.2 := by
  unfold check
  fun_prop

private theorem check_iff {n K : ℕ} {E Z : List (ℕ × ℕ)} : check (n, E, K) Z = true ↔
    WellFormed (n, E, K) ∧ (Z.map (·.1)).Nodup ∧
      (∀ p ∈ Z, p.2 ∉ Z.map (·.1) ∧ ((p.1, p.2) ∈ E ∨ (p.2, p.1) ∈ E)) ∧
      n + (Z.map (·.2)).dedup.length ≤ K + Z.length := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.dedup_eq_self, not_lt,
    and_assoc, ne_eq]

/-! ### Soundness and completeness -/

/-- If the entries of `l` are distinct and below `n`, then the number of vertices `v < n` in `l`,
written as a sum over the vertices, is the length of `l`. -/
private theorem sum_mem {n : ℕ} {l : List ℕ} (hd : l.Nodup) (hl : ∀ v ∈ l, v < n) :
    (∑ v : Fin n, if v.val ∈ l then 1 else 0) = l.length := by
  rw [Fin.sum_univ_eq_sum_range (fun v => if v ∈ l then 1 else 0) n, Finset.sum_boole,
    ← List.toFinset_card_of_nodup hd]
  simp only [Nat.cast_id]
  congr 1
  ext v
  simpa using hl v

/-- If the test passes, then the instance is well formed and has a Roman dominating function of
weight at most its bound: the label is `2` on the second entries of the pairs, `0` on the first
entries, and `1` elsewhere. -/
private theorem check_sound {i : RomanDominationInstance} {Z : List (ℕ × ℕ)}
    (h : check i Z = true) : WellFormed i ∧ RomanDominationFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hd, hZ, hK⟩ := check_iff.1 h
  have hlt : ∀ p ∈ Z, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := fun p hp => by
    rcases (hZ p hp).2 with he | he
    · exact ⟨(hw.2 _ he).1, (hw.2 _ he).2.1, (hw.2 _ he).2.2.1⟩
    · exact ⟨(hw.2 _ he).2.1, (hw.2 _ he).1, (hw.2 _ he).2.2.1.symm⟩
  refine ⟨hw, fun v => if v.val ∈ (Z.map (·.2)).dedup then 2 else
    if v.val ∈ Z.map (·.1) then 0 else 1, fun v => by dsimp only; split_ifs <;> omega,
    fun v hv => ?_, ?_⟩
  · have hv1 : v.val ∈ Z.map (·.1) := by
      by_contra hn
      simp only [hn, ite_false] at hv
      split_ifs at hv
    obtain ⟨p, hp, hpv⟩ := List.mem_map.1 hv1
    refine ⟨⟨p.2, (hlt p hp).2.1⟩, ⟨fun hu => (hlt p hp).2.2 (hpv.trans ?_), ?_⟩, ?_⟩
    · exact (congrArg Fin.val hu).symm
    · simpa only [← hpv] using (hZ p hp).2.symm
    · exact ite_eq_left (List.mem_dedup.2 (List.mem_map_of_mem hp))
  · have h₁ := sum_mem hd (n := n) fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      exact (hlt p hp).1
    have h₂ := sum_mem (Z.map (·.2)).nodup_dedup (n := n) fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hv)
      exact (hlt p hp).2.1
    have hs : (∑ v : Fin n, if v.val ∈ (Z.map (·.2)).dedup then 2 else
        if v.val ∈ Z.map (·.1) then 0 else 1) + (∑ v : Fin n, if v.val ∈ Z.map (·.1) then 1 else 0)
          = ∑ v : Fin n, (1 + if v.val ∈ (Z.map (·.2)).dedup then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h2 : v.val ∈ (Z.map (·.2)).dedup
      · obtain ⟨p, hp, hpv⟩ := List.mem_map.1 (List.mem_dedup.1 h2)
        rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (hpv ▸ (hZ p hp).1)]
      · rw [ite_eq_right h2, ite_eq_right h2]
        split_ifs <;> rfl
    rw [Finset.sum_add_distrib, h₁, h₂, List.length_map] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    dsimp only
    omega

/-- A well-formed instance with a Roman dominating function of weight at most its bound has a list
that passes the test and has encoded length at most `3 N (N + 1)`, where `N` is the encoded length
of the instance: the vertices of label `0`, each with a neighbor of label `2`. -/
private theorem check_complete {i : RomanDominationInstance} (hw : WellFormed i)
    (hf : RomanDominationFeasible i) : ∃ Z : List (ℕ × ℕ), check i Z = true ∧
      (bitEncode Z).length ≤ 3 * (bitEncode i).length * ((bitEncode i).length + 1) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨g, -, hg0, hgK⟩ := hf
  have hex : ∀ v : Fin n, ∃ u : Fin n, g v = 0 → (Graph (n, E, K)).Adj u v ∧ g u = 2 := fun v => by
    by_cases h : g v = 0
    · exact (hg0 v h).imp fun u hu _ => hu
    · exact ⟨v, fun h' => absurd h' h⟩
  choose w hw' using hex
  set Z : List (ℕ × ℕ) :=
    ((List.finRange n).filter fun v => g v = 0).map fun v => (v.val, (w v).val) with hZdef
  have hZ : ∀ p ∈ Z, ∃ v : Fin n, g v = 0 ∧ p = (v.val, (w v).val) := fun p hp => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    exact ⟨v, by simpa using hv, rfl⟩
  have h1 : ∀ v : Fin n, v.val ∈ Z.map (·.1) ↔ g v = 0 := fun v => by
    simp [hZdef, Fin.val_inj]
  have h2 : ∀ v : Fin n, v.val ∈ (Z.map (·.2)).dedup → g v = 2 := fun v hv => by
    obtain ⟨p, hp, hpv⟩ := List.mem_map.1 (List.mem_dedup.1 hv)
    obtain ⟨u, hu, rfl⟩ := hZ p hp
    exact Fin.ext hpv ▸ (hw' u hu).2
  have hd : (Z.map (·.1)).Nodup := by
    rw [hZdef, List.map_map]
    exact ((List.nodup_finRange n).filter _).map Fin.val_injective
  have hE : ∀ p ∈ Z, (p.1, p.2) ∈ E ∨ (p.2, p.1) ∈ E := fun p hp => by
    obtain ⟨v, hv, rfl⟩ := hZ p hp
    exact (hw' v hv).1.2.symm
  refine ⟨Z, check_iff.2 ⟨hw, hd, fun p hp => ⟨?_, hE p hp⟩, ?_⟩, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hZ p hp
    rw [h1, (hw' v hv).2]
    decide
  · have h₁ := sum_mem hd (n := n) fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      obtain ⟨u, -, rfl⟩ := hZ p hp
      exact u.isLt
    have h₂ := sum_mem (Z.map (·.2)).nodup_dedup (n := n) fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hv)
      obtain ⟨u, -, rfl⟩ := hZ p hp
      exact (w u).isLt
    have hs : ∑ v : Fin n, (1 + if v.val ∈ (Z.map (·.2)).dedup then 1 else 0) ≤
        ∑ v : Fin n, (g v + if v.val ∈ Z.map (·.1) then 1 else 0) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have := h2 v
      simp only [h1]
      split_ifs with ha hb hb <;> grind
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h₁, h₂, List.length_map] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    change ∑ v : Fin n, g v ≤ K at hgK
    omega
  · -- The first entries are distinct ends of edges, and every number listed is below `n`.
    have hlen : Z.length ≤ 2 * E.length := by
      have h := (List.subperm_of_subset hd (l₂ := E.map (·.1) ++ E.map (·.2)) fun v hv => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
        exact List.mem_append.2 ((hE p hp).imp (List.mem_map_of_mem (f := Prod.fst))
          (List.mem_map_of_mem (f := Prod.snd)))).length_le
      simp only [List.length_map, List.length_append] at h
      omega
    have hB := PolyRaw.length_encode_list_le Z (3 * (bitEncode n).length + 1) fun p hp => by
      obtain ⟨v, -, rfl⟩ := hZ p hp
      have ha := PolyRaw.length_encode_nat_mono v.isLt.le
      have hb := PolyRaw.length_encode_nat_mono (w v).isLt.le
      rw [PolyRaw.length_encode_prod]
      dsimp only
      omega
    have hEl := PolyRaw.length_le_encode_list E
    simp only [PolyRaw.length_encode_prod]
    nlinarith

/-! ### Membership in NP -/

/-- **ROMAN DOMINATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem romanDomination_mem_NP :
    romanDominationDec ∈ Cslib.Complexity.NP := by
  have hE := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dE := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hE
    polyCanonical_nat)) (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dE
    polyDecodable_nat)) hE dE (P := fun i => WellFormed i ∧ RomanDominationFeasible i)
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (3 * Polynomial.X * (Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := RomanDominationInstance) x <;> simp [romanDominationDec, h]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.RomanDomination
