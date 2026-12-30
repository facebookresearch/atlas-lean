/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedPostCorrespondenceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Forall2

/-!
# Bounded Post correspondence belongs to NP

We prove NP membership using the selected sequence of dominoes as the certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence

open MetaMathlibExt BitstringEncoding
open Cslib.Decidability.Post (Domino IsSolution)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_le_of_mem
  length_bitEncode_prod)
open DecodedInputTests

private abbrev Tiles := List (Domino ℕ)

private def check (i : BoundedPostCorrespondenceInstance) (s : Tiles) : Prop :=
  WellFormed i ∧ IsSolution i.2.1 s ∧ s.length ≤ i.2.2

-- Compare decoded letters, since distinct payloads can denote the same natural number.
private theorem checksWordEq {α : Type} [BitstringEncoding α] {u v : α → List ℕ}
    (hu : Reads u) (hv : Reads v) : Checks (fun x => u x = v x) := by
  simpa only [List.forall₂_eq_eq_eq] using! BusRouting.Reads.zip hu hv (p := fun _ => Eq)
    (Checks.eq Reads.self.snd.fst Reads.self.snd.snd)

private theorem canonicalTiles : PolyCanonical Tiles := by
  have h := polyCanonical_list polyCanonical_nat
  exact polyCanonical_list (polyCanonical_prod h h)

-- Concatenate the selected sides on the canonical encoding of the certificate.
private theorem readsSide {side : Domino ℕ → List ℕ} (h : PolyRaw side) :
    Reads (fun z : BoundedPostCorrespondenceInstance × Tiles => z.2.flatMap side) := by
  have hcat : PolyRaw (fun s : Tiles => s.flatMap side) :=
    PolyRaw.listFlatMap (f := fun _ => side) PolyRaw.id (PolyRaw.snd.comp h)
  obtain ⟨C, hc, ec⟩ := canonicalTiles
  obtain ⟨F, hf, ef⟩ := hcat
  refine ⟨_, (polyAfterFrame.comp hc).comp hf, fun hx => ?_⟩
  simp only [Function.comp_apply, ec _ _ (decode_pair_fields hx).2, ef, bitDecode_bitEncode]

private theorem checkPoly : Checks (fun z : BoundedPostCorrespondenceInstance × Tiles =>
    check z.1 z.2) := by
  have z := Reads.self (α := BoundedPostCorrespondenceInstance × Tiles)
  have n := z.fst.fst
  have D := z.fst.snd.fst
  have k := z.fst.snd.snd
  have s := z.snd
  unfold check WellFormed IsSolution
  refine Checks.and (Checks.and (Checks.all D ?_) ((Checks.lt (Reads.const 0) k).and
    (Decoded.Test.le k (Decoded.Readable.len D)))) ?_
  · exact (Checks.all Reads.self.snd.fst (Checks.lt Reads.self.snd n.lift.lift)).and
      (Checks.all Reads.self.snd.snd (Checks.lt Reads.self.snd n.lift.lift))
  refine Checks.and (Checks.and ?_ (Checks.and (Checks.all s ?_)
    (checksWordEq (readsSide PolyRaw.fst) (readsSide PolyRaw.snd)))) (Checks.lengthLe s k)
  · simpa only [List.length_eq_zero_iff] using (Checks.lengthEq s (Reads.const 0)).not
  · have d := (Reads.self (α := (BoundedPostCorrespondenceInstance × Tiles) × Domino ℕ)).snd
    have h := Checks.any D.lift (p := fun x e => x.2 = e) (by
      simp only [Prod.ext_iff]
      exact (checksWordEq d.lift.fst Reads.self.snd.fst).and
        (checksWordEq d.lift.snd Reads.self.snd.snd))
    simpa using h

/-- **BOUNDED POST CORRESPONDENCE PROBLEM belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem boundedPostCorrespondence_mem_NP :
    boundedPostCorrespondenceDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hw : PolyDecodable Tiles := polyDecodable_list (polyDecodable_prod hl hl)
  have hi : PolyDecodable BoundedPostCorrespondenceInstance :=
    polyDecodable_prod hn (polyDecodable_prod hw hn)
  -- Every selected domino fits in the canonical input, whose length is polynomially bounded.
  obtain ⟨C, hc, ec⟩ := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod canonicalTiles polyCanonical_nat)
  obtain ⟨p, hp⟩ := hc.length_bound
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ BoundedPostCorrespondenceFeasible i)
    (check := check) hi hw (Polynomial.X * (2 * p + 1)) (fun x => ?_) checkPoly
    (fun _ s h => ⟨h.1, s, h.2⟩) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := BoundedPostCorrespondenceInstance) x <;>
      simp [boundedPostCorrespondenceDec, hx]
  · obtain ⟨hwf, s, hs, hk⟩ := h
    refine ⟨s, ⟨hwf, hs, hk⟩, ?_⟩
    have hlen := hk.trans (hwf.2.2.trans (decoded_middle_list_length_le hx))
    have hsize := hp x
    rw [ec _ _ hx, length_bitEncode_prod, length_bitEncode_prod] at hsize
    have htile (d : Domino ℕ) (hd : d ∈ s) : (bitEncode d).length ≤ p.eval x.length := by
      have := length_bitEncode_le_of_mem (hs.2.1 d hd)
      omega
    simpa using (length_bitEncode_list_le htile).trans (Nat.mul_le_mul_right _ hlen)

end MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence
