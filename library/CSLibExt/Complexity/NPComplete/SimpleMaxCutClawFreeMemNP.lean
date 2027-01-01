/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameDistinct
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Perm.Subperm

/-!
# SIMPLE MAX CUT on claw-free graphs is in NP

The binary vertex count may be exponentially large. The certificate lists the active vertices,
those of them on one side of the cut, and exactly `K` crossing edges. Checking that the first
list covers every edge endpoint lets us test for claws using four loops over that list alone.
The last list need not respect the input order: we check distinctness and inclusion, then
recover a sublist by filtering the input.

The verifier works on the actual input bits. `Reads` and `Checks` compose polynomial-time
frame operations while tracking what they mean on successful decodes. A separate syntax check
rejects undecodable inputs and certificates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Karp (edgeGraph)
open DecodedInputTests
open MaxCut (MaxCutInstance MaxCutFeasible)

-- Active vertices, vertices on the chosen side, and crossing edges.
local notation "Cert" => List ℕ × List ℕ × List (ℕ × ℕ)

/-! ### The four-vertex test -/

/-- The graph on all natural numbers, so a test can use labels without bound proofs. -/
private def labelGraph (E : List (ℕ × ℕ)) : SimpleGraph ℕ :=
  SimpleGraph.fromRel (fun u v => (u, v) ∈ E)

private def NoClaw (E : List (ℕ × ℕ)) (A : List ℕ) : Prop :=
  let G := labelGraph E
  ∀ c ∈ A, ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A,
    ¬ (a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ G.Adj c a ∧ G.Adj c b ∧ G.Adj c d ∧
      ¬ G.Adj a b ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d)

private theorem noClaw_iff {n : ℕ} {E : List (ℕ × ℕ)} {A : List ℕ}
    (bound : ∀ v ∈ A, v < n) (cover : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A) :
    NoClaw E A ↔ (edgeGraph n E).IsClawFree := by
  have link_iff {u v : Fin n} : (labelGraph E).Adj u.val v.val ↔ (edgeGraph n E).Adj u v :=
    joins_iff u v
  constructor
  · rintro h ⟨c, a, b, d, -, -, -, hab, had, hbd, ca, cb, cd, ab, ad, bd⟩
    have ends {u v : Fin n} (he : (edgeGraph n E).Adj u v) : u.val ∈ A ∧ v.val ∈ A := by
      rcases (link_iff.mpr he).2 with e | e
      · exact cover _ e
      · exact (cover _ e).symm
    exact h _ (ends ca).1 _ (ends ca).2 _ (ends cb).2 _ (ends cd).2
      ⟨mt Fin.ext hab, mt Fin.ext had, mt Fin.ext hbd, link_iff.mpr ca, link_iff.mpr cb,
       link_iff.mpr cd, mt link_iff.mp ab, mt link_iff.mp ad, mt link_iff.mp bd⟩
  · rintro h c hc a ha b hb d hd ⟨hab, had, hbd, ca, cb, cd, ab, ad, bd⟩
    refine h ⟨⟨c, bound c hc⟩, ⟨a, bound a ha⟩, ⟨b, bound b hb⟩, ⟨d, bound d hd⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, link_iff.mp ca, link_iff.mp cb, link_iff.mp cd,
      mt link_iff.mpr ab, mt link_iff.mpr ad, mt link_iff.mpr bd⟩
    all_goals simp only [ne_eq, Fin.mk.injEq]
    exacts [ca.1, cb.1, cd.1, hab, had, hbd]

private theorem Checks.noClaw {α : Type} [enc : BitstringEncoding α] {f : α → List (ℕ × ℕ)}
    {g : α → List ℕ} (hf : Reads f) (hg : Reads g) : Checks (fun x => NoClaw (f x) (g x)) := by
  unfold NoClaw
  apply Checks.all hg
  apply Checks.all hg.lift
  apply Checks.all hg.lift.lift
  apply Checks.all hg.lift.lift.lift
  have h := Reads.self (α := (((α × ℕ) × ℕ) × ℕ) × ℕ)
  have c := h.fst.fst.fst.snd
  have a := h.fst.fst.snd
  have b := h.fst.snd
  have d := h.snd
  have he := hf.lift (γ := ℕ) |>.lift (γ := ℕ) |>.lift (γ := ℕ) |>.lift (γ := ℕ)
  have leaves := (Checks.joins he a b).not.and
    ((Checks.joins he a d).not.and (Checks.joins he b d).not)
  have spokes := (Checks.joins he c a).and
    ((Checks.joins he c b).and ((Checks.joins he c d).and leaves))
  exact ((Checks.eq a b).not.and ((Checks.eq a d).not.and ((Checks.eq b d).not.and spokes))).not

/-! ### Checking the decoded instance and certificate -/

private def Pass (q : MaxCutInstance × Cert) : Prop :=
  let i := q.1
  let A := q.2.1
  let S := q.2.2.1
  let C := q.2.2.2
  MaxCut.WellFormed i ∧ 0 < i.2.2 ∧
    (∀ v ∈ A, v < i.1) ∧ (∀ e ∈ i.2.1, e.1 ∈ A ∧ e.2 ∈ A) ∧ NoClaw i.2.1 A ∧
    (∀ v ∈ S, v < i.1) ∧ C.Nodup ∧ C.length = i.2.2 ∧
    ∀ e ∈ C, e ∈ i.2.1 ∧ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))

-- Canonicalize before comparing frames: different bit strings can represent the same edge.
private theorem Checks.nodup {α : Type} [enc : BitstringEncoding α] {f : α → List (ℕ × ℕ)}
    (hf : Reads f) : Checks (fun a => (f a).Nodup) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨c, hc, ec⟩ := Decodable.canon (α := List (ℕ × ℕ))
  refine ⟨_, polyDistinctFrames (hr.comp hc), fun h => ?_⟩
  simp only [Function.comp_apply, ec _ _ (er h), distinctFrames, FrameRows.countCheck_bitEncode,
    decide_eq_true_eq]

private theorem checksPass : Checks Pass := by
  have h := Reads.self (α := MaxCutInstance × Cert)
  have hn := h.fst.fst
  have he := h.fst.snd.fst
  have hk := h.fst.snd.snd
  have ha := h.snd.fst
  have hs := h.snd.snd.fst
  have hc := h.snd.snd.snd
  have e := Reads.self (α := (MaxCutInstance × Cert) × (ℕ × ℕ)) |>.snd
  unfold Pass MaxCut.WellFormed
  apply Checks.and
  · apply Checks.and (Checks.nodup he)
    apply Checks.all he
    exact (Checks.lt e.fst hn.lift).and ((Checks.lt e.snd hn.lift).and
      ((Checks.eq e.fst e.snd).not.and (Checks.edge he.lift e.snd e.fst).not))
  apply Checks.and (Checks.lt (Reads.const 0) hk)
  apply Checks.and (Checks.all ha (Checks.lt Reads.self.snd hn.lift))
  apply Checks.and (Checks.all he ((Checks.mem e.fst ha.lift).and (Checks.mem e.snd ha.lift)))
  apply Checks.and (Checks.noClaw he ha)
  apply Checks.and (Checks.all hs (Checks.lt Reads.self.snd hn.lift))
  apply Checks.and (Checks.nodup hc)
  apply Checks.and (Checks.lengthEq hc hk)
  apply Checks.all hc
  have left := Checks.mem e.fst hs.lift
  have right := Checks.mem e.snd hs.lift
  exact (Checks.edge he.lift e.fst e.snd).and ((left.and right.not).or (left.not.and right))

private theorem sound {i : MaxCutInstance} {w : Cert} (h : Pass (i, w)) :
    WellFormed i ∧ MaxCutFeasible i := by
  obtain ⟨A, S, C⟩ := w
  obtain ⟨hw, hk, bound, cover, free, side, nd, len, good⟩ := h
  let F := i.2.1.filter (fun e => decide (e ∈ C))
  have sub : C ⊆ F := fun e he => List.mem_filter.mpr ⟨(good e he).1, decide_eq_true he⟩
  refine ⟨⟨hw, (noClaw_iff bound cover).mp free, hk⟩, S.toFinset,
    fun v hv => side v (List.mem_toFinset.mp hv), F, List.filter_sublist,
    len ▸ (nd.subperm sub).length_le, fun e he => ?_⟩
  have hc : e ∈ C := of_decide_eq_true (List.mem_filter.mp he).2
  simpa only [List.mem_toFinset] using (good e hc).2

private theorem complete {i : MaxCutInstance} (hw : WellFormed i) (hf : MaxCutFeasible i) :
    ∃ w : Cert, Pass (i, w) ∧ w.1.length ≤ 2 * i.2.1.length ∧
      w.2.1.length ≤ 2 * i.2.1.length := by
  obtain ⟨S, _, cut, sub, len, cross⟩ := hf
  let A := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let U := A.filter (fun v => decide (v ∈ S))
  let C := cut.take i.2.2
  have bound : ∀ v ∈ A, v < i.1 := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hw.1.2 e he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hw.1.2 e he).2.1
  have cover : ∀ e ∈ i.2.1, e.1 ∈ A ∧ e.2 ∈ A := fun e he =>
    ⟨List.mem_append_left _ (List.mem_map_of_mem he),
     List.mem_append_right _ (List.mem_map_of_mem he)⟩
  have size : A.length ≤ 2 * i.2.1.length := by simp [A, two_mul]
  have kept : C.Sublist i.2.1 := (List.take_sublist _ _).trans sub
  refine ⟨(A, U, C), ⟨hw.1, hw.2.2, bound, cover, (noClaw_iff bound cover).mpr hw.2.1,
    fun v hv => bound v (List.mem_filter.mp hv).1, hw.1.1.sublist kept,
    by simp [C, Nat.min_eq_left len], ?_⟩, size, List.length_filter_le _ _ |>.trans size⟩
  intro e he
  have hm := kept.subset he
  obtain ⟨hu, hv⟩ := cover e hm
  refine ⟨hm, ?_⟩
  simpa [U, hu, hv] using cross e ((List.take_sublist _ _).subset he)

/-! ### Size of the certificate -/

private theorem short {x : List Bool} {i : MaxCutInstance} (hx : bitDecode x = some i)
    {w : Cert} (hp : Pass (i, w)) (ha : w.1.length ≤ 2 * i.2.1.length)
    (hs : w.2.1.length ≤ 2 * i.2.1.length) :
    (bitEncode w).length ≤ 24 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨A, S, C⟩ := w
  obtain ⟨hw, _, bound, _, _, side, nd, _, good⟩ := hp
  have he := decoded_middle_list_length_le hx
  have hc : C.length ≤ E.length := (nd.subperm fun e h => (good e h).1).length_le
  have hn : n.size ≤ x.length := by
    obtain ⟨p, r, rfl, h, _⟩ := decoded_pair_parts hx
    have en : decodeNat p = n := Option.some.inj h
    rw [← en, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      List.length_append, length_delimit]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le p).trans (by omega)
  have vertices (V : List ℕ) (l : V.length ≤ 2 * E.length) (b : ∀ v ∈ V, v < n) :
      (bitEncode V).length ≤ 2 * x.length * (2 * x.length + 1) :=
    (list_nat_encode_length_le V x.length fun v hv =>
      (Nat.size_le_size (b v hv).le).trans hn).trans (Nat.mul_le_mul_right _ (by omega))
  have va := vertices A ha bound
  have vs := vertices S hs side
  have edges : (bitEncode C).length ≤ x.length * (2 * (3 * x.length + 1) + 1) := by
    refine (length_bitEncode_list_le (l := C) (m := 3 * x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hc.trans he))
    intro e h
    obtain ⟨u, v, _⟩ := hw.2 e (good e h).1
    have h₁ := (Nat.size_le_size u.le).trans hn
    have h₂ := (Nat.size_le_size v.le).trans hn
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  rw [length_bitEncode_prod, length_bitEncode_prod]
  nlinarith

/-- **SIMPLE MAX CUT for claw-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutClawFree_mem_NP :
    simpleMaxCutClawFreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MaxCutFeasible i)
    (check := fun i w => Pass (i, w)) (fun _ h => h.comp (Decodable.isSome (α := MaxCutInstance)))
    (fun _ h => h.comp (Decodable.isSome (α := Cert))) (Polynomial.C 24 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checksPass (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := MaxCutInstance) x <;> simp [simpleMaxCutClawFreeDec, hx]
  · obtain ⟨w, hp, ha, hs⟩ := complete h.1 h.2
    exact ⟨w, hp, by simpa using short hx hp ha hs⟩

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree
