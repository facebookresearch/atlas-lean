/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MAXIMUM EDGE BICLIQUE belongs to NP

A certificate for an instance `(p, q, E, K)` is a list `S` of edges, meant to be the edges of a
biclique. The check `check ((p, q, E, K), S)` verifies that the instance is well formed (`E` has no
duplicate pairs, every edge `(a, b) ∈ E` satisfies `a < p` and `b < q`, and `0 < K`), that `S` has
no duplicate pairs, that `(a, b) ∈ E` for the first entry `a` of any pair in `S` and the second
entry `b` of any pair in `S`, and that `K ≤ S.length`. A yes-instance has an accepted certificate
that is a sublist of `E`, so its encoding is no longer than that of the instance, even when `p`, `q`
and `K` are large in binary.

The check is a program on decoded values, and
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` turns it into a verifier on bit strings.

## References

* [N. Gillis and F. Glineur, *Nonnegative Factorization and The Maximum Edge Biclique Problem*
  (§3.1)][gillis2008nonnegative] (decision problem as stated in
  `CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueDefs`).
* R. Peeters, *The maximum edge biclique problem is NP-complete*, Discrete Applied Mathematics
  131(3) (2003), 651-654, doi:10.1016/S0166-218X(03)00333-0 (not read; unverified).

The polynomial-time verifier and NP membership proof are derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a certificate `S` against an instance `(p, q, E, K)`. -/
private def check (z : MaximumEdgeBicliqueInstance × List (ℕ × ℕ)) : Bool :=
  decide (z.1.2.2.1.dedup = z.1.2.2.1) &&
  z.1.2.2.1.all (fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.2.1)) &&
  decide (0 < z.1.2.2.2) &&
  decide (z.2.dedup = z.2) &&
  z.2.all (fun s => z.2.all fun t => decide ((s.1, t.2) ∈ z.1.2.2.1)) &&
  decide (z.1.2.2.2 < z.2.length + 1)

private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_iff {i : MaximumEdgeBicliqueInstance} {S : List (ℕ × ℕ)} :
    check (i, S) = true ↔ WellFormed i ∧ S.Nodup ∧
      (∀ s ∈ S, ∀ t ∈ S, (s.1, t.2) ∈ i.2.2.1) ∧ i.2.2.2 ≤ S.length := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, Nat.lt_succ_iff, and_assoc]

/-- **Soundness.** An instance with an accepted certificate is well formed and feasible. -/
private theorem check_sound {i : MaximumEdgeBicliqueInstance} {S : List (ℕ × ℕ)}
    (h : check (i, S) = true) : WellFormed i ∧ MaximumEdgeBicliqueFeasible i := by
  classical
  obtain ⟨hw, hnd, hS, hK⟩ := check_iff.mp h
  let A : Finset (Fin i.1) := {a | ∃ s ∈ S, s.1 = a}
  let B : Finset (Fin i.2.1) := {b | ∃ t ∈ S, t.2 = b}
  refine ⟨hw, A, B, fun a ha b hb => ?_, ?_⟩
  · obtain ⟨s, hs, hsa⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨t, ht, htb⟩ := (Finset.mem_filter.mp hb).2
    exact hsa ▸ htb ▸ hS s hs t ht
  · have hsub : S.toFinset ⊆ (A ×ˢ B).image fun ab => ((ab.1 : ℕ), (ab.2 : ℕ)) := fun s hs => by
      have hs' := List.mem_toFinset.mp hs
      have hr := hw.2.1 _ (hS s hs' s hs')
      exact Finset.mem_image.mpr ⟨(⟨s.1, hr.1⟩, ⟨s.2, hr.2⟩),
        by simpa [A, B] using ⟨⟨s.2, hs'⟩, s.1, hs'⟩, rfl⟩
    calc i.2.2.2 ≤ S.length := hK
      _ = S.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (A ×ˢ B).card := (Finset.card_le_card hsub).trans Finset.card_image_le
      _ = A.card * B.card := Finset.card_product A B

/-- **Completeness.** A well-formed feasible instance has an accepted certificate that is a sublist
of its edge list. -/
private theorem exists_check {i : MaximumEdgeBicliqueInstance} (hw : WellFormed i)
    (hf : MaximumEdgeBicliqueFeasible i) : ∃ S, check (i, S) = true ∧ S.Sublist i.2.2.1 := by
  classical
  obtain ⟨A, B, hAB, hK⟩ := hf
  let S := i.2.2.1.filter fun e => (∃ a ∈ A, (a : ℕ) = e.1) ∧ ∃ b ∈ B, (b : ℕ) = e.2
  refine ⟨S, check_iff.mpr ⟨hw, hw.1.filter _, fun s hs t ht => ?_, ?_⟩, List.filter_sublist⟩
  · obtain ⟨⟨a, ha, hsa⟩, -⟩ := of_decide_eq_true (List.mem_filter.mp hs).2
    obtain ⟨-, b, hb, htb⟩ := of_decide_eq_true (List.mem_filter.mp ht).2
    exact hsa ▸ htb ▸ hAB a ha b hb
  · calc i.2.2.2 ≤ (A ×ˢ B).card := hK.trans_eq (Finset.card_product A B).symm
      _ ≤ S.toFinset.card := Finset.card_le_card_of_injOn (fun ab => ((ab.1 : ℕ), (ab.2 : ℕ)))
        (fun ab hab => by
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
          simpa [S] using ⟨hAB _ ha _ hb, ⟨_, ha, rfl⟩, _, hb, rfl⟩)
        fun _ _ _ _ h => by simpa [Prod.ext_iff, Fin.ext_iff] using h
      _ ≤ S.length := List.toFinset_card_le S

/-- **MAXIMUM EDGE BICLIQUE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maximumEdgeBiclique_mem_NP :
    maximumEdgeBicliqueDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod ce cn)))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod de dn))) ce de
    (P := fun i => WellFormed i ∧ MaximumEdgeBicliqueFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) Polynomial.X fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := MaximumEdgeBicliqueInstance) x <;> simp [maximumEdgeBicliqueDec, h]
  · obtain ⟨S, hS, hsub⟩ := exists_check hw hf
    have hlen := Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist hsub
    refine ⟨S, hS, ?_⟩
    simp only [Polynomial.eval_X, Cslib.Complexity.PolyTimeKit.length_bitEncode_prod]
    omega

end MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique
