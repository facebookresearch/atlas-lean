/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Perm.Subperm
import MathlibExt.Computability.TuringMachine.Composition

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

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaxCut (MaxCutInstance MaxCutFeasible)

-- Active vertices, vertices on the chosen side, and crossing edges.
local notation "Cert" => List ℕ × List ℕ × List (ℕ × ℕ)

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- An implementation need only represent the result correctly on successful decodes.
A projection returns a representation of the field; a test returns a truth value. -/
private def Realises {δ ε : Type} [BitstringEncoding δ] (rep : δ → ε → Prop) (f : α → ε) : Prop :=
  ∃ r : List Bool → δ, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → rep (r x) (f a)

private def Reads (f : α → β) := Realises (fun x b => bitDecode x = some b) f

private def Checks (P : α → Prop) := Realises (fun b p => b = true ↔ p) P

private theorem readPair : Reads (Prod.fst : α × β → α) ∧ Reads (Prod.snd : α × β → β) := by
  have parts (x : List Bool) (a : α × β) (h : bitDecode x = some a) := decode_pair_fields h
  exact ⟨⟨_, polyFirstFrame, fun x a h => (parts x a h).1⟩,
    ⟨_, polyAfterFrame, fun x a h => (parts x a h).2⟩⟩

private theorem Reads.comp {f : α → β} {g : β → γ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => g (f a)) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨s, hs, es⟩ := hg
  exact ⟨_, hr.comp hs, fun x a h => es _ _ (er x a h)⟩

private theorem Reads.left {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).1) :=
  hf.comp readPair.1

private theorem Reads.right {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).2) :=
  hf.comp readPair.2

private theorem Reads.up {f : α → β} (hf : Reads f) : Reads (fun a : α × γ => f a.1) :=
  readPair.1.comp hf

variable {P Q : α → Prop}

private theorem Checks.binary (hp : Checks P) (hq : Checks Q) (op : Bool → Bool → Bool)
    (conn : Prop → Prop → Prop) (spec : ∀ b c, op b c = true ↔ conn (b = true) (c = true)) :
    Checks (fun a => conn (P a) (Q a)) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  refine ⟨_, combine op hp hq, fun x a h => ?_⟩
  simp only [spec, ep x a h, eq x a h]

private theorem Checks.and (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ∧ Q a) :=
  hp.binary hq Bool.and And (fun _ _ => Bool.and_eq_true_iff)

private theorem Checks.disj (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ∨ Q a) :=
  hp.binary hq Bool.or Or (fun _ _ => Bool.or_eq_true_iff)

private theorem Checks.not (hp : Checks P) : Checks (fun a => ¬ P a) := by
  obtain ⟨p, hp, ep⟩ := hp
  exact ⟨_, polyNotB hp, fun x a h => by simp [← ep x a h]⟩

private theorem Reads.all {f : α → List β} {P : α × β → Prop} (hf : Reads f) (hp : Checks P) :
    Checks (fun a => ∀ b ∈ f a, P (a, b)) := by
  classical
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨t, ht, et⟩ := hp
  let loop := fun x y : List Bool => t (delimit x ++ y)
  have hl : IsPolyTime fun s => loop (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp ht
  have hi : IsPolyTime (fun s : List Bool => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF hl hi hr, fun x a hx => ?_⟩
  have step (y : List Bool) (b : β) (hy : bitDecode y = some b) :
      loop x y = decide (P (a, b)) := by
    have hd : bitDecode (delimit x ++ y) = some (a, b) := by
      simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, hx, hy]
    exact Bool.eq_iff_iff.mpr ((et _ _ hd).trans decide_eq_true_iff.symm)
  simp [allF_decode (er x a hx) step]

variable {f g : α → ℕ}

private theorem Reads.compare (hf : Reads f) (hg : Reads g) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (poly : ∀ {r s : List Bool → List Bool}, IsPolyTime r → IsPolyTime s →
      IsPolyTime fun x => decide (R (decodeNat (r x)) (decodeNat (s x)))) :
    Checks (fun a => R (f a) (g a)) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨s, hs, es⟩ := hg
  refine ⟨_, poly hr hs, fun x a h => ?_⟩
  dsimp only
  rw [decide_eq_true_eq, Option.some.inj (er x a h), Option.some.inj (es x a h)]

private theorem Reads.eqNat (hf : Reads f) (hg : Reads g) : Checks (fun a => f a = g a) :=
  hf.compare hg Eq polyNatEq

private theorem Reads.ltNat (hf : Reads f) (hg : Reads g) : Checks (fun a => f a < g a) :=
  hf.compare hg (· < ·) polyNatLt

private theorem Reads.lengthEq {f : α → List β} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => (f a).length = g a) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨s, hs, es⟩ := hg
  refine ⟨_, polyFrameCountEq hs hr, fun x a h => ?_⟩
  dsimp only
  rw [frameCountEq_decode (er x a h), decide_eq_true_eq, Option.some.inj (es x a h)]

private theorem Reads.nodup {f : α → List (ℕ × ℕ)} (hf : Reads f) :
    Checks (fun a => (f a).Nodup) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨t, ht, et⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  exact ⟨_, hr.comp ht, fun x a h => et _ _ (er x a h)⟩

private theorem Reads.memNat {f : α → List ℕ} {u : α → ℕ} (hf : Reads f) (hu : Reads u) :
    Checks (fun a => u a ∈ f a) := by
  have hy : Reads (Prod.snd : α × ℕ → ℕ) := readPair.2
  simpa [Checks, Realises] using (hf.all (hy.eqNat hu.up).not).not

private theorem Reads.memEdge {f : α → List (ℕ × ℕ)} {u v : α → ℕ} (hf : Reads f)
    (hu : Reads u) (hv : Reads v) : Checks (fun a => (u a, v a) ∈ f a) := by
  have hy : Reads (Prod.snd : α × (ℕ × ℕ) → ℕ × ℕ) := readPair.2
  have h := (hf.all ((hy.left.eqNat hu.up).and (hy.right.eqNat hv.up)).not).not
  simpa [Checks, Realises, Prod.forall] using h

end Tests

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
  have link_iff {u v : Fin n} : (labelGraph E).Adj u.val v.val ↔ (edgeGraph n E).Adj u v := by
    simp [labelGraph, edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]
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

private theorem Reads.link {α : Type} [BitstringEncoding α] {f : α → List (ℕ × ℕ)} {u v : α → ℕ}
    (hf : Reads f) (hu : Reads u) (hv : Reads v) :
    Checks (fun x => (labelGraph (f x)).Adj (u x) (v x)) :=
  (hu.eqNat hv).not.and ((hf.memEdge hu hv).disj (hf.memEdge hv hu))

private theorem Reads.noClaw {α : Type} [BitstringEncoding α] {f : α → List (ℕ × ℕ)}
    {g : α → List ℕ} (hf : Reads f) (hg : Reads g) : Checks (fun x => NoClaw (f x) (g x)) := by
  have c : Reads (Prod.snd : α × ℕ → ℕ) := readPair.2
  have a : Reads (Prod.snd : (α × ℕ) × ℕ → ℕ) := readPair.2
  have b : Reads (Prod.snd : ((α × ℕ) × ℕ) × ℕ → ℕ) := readPair.2
  have d : Reads (Prod.snd : (((α × ℕ) × ℕ) × ℕ) × ℕ → ℕ) := readPair.2
  have hc := c.up (γ := ℕ) |>.up (γ := ℕ) |>.up (γ := ℕ)
  have ha := a.up (γ := ℕ) |>.up (γ := ℕ)
  have hb := b.up (γ := ℕ)
  have he := hf.up (γ := ℕ) |>.up (γ := ℕ) |>.up (γ := ℕ) |>.up (γ := ℕ)
  have leaves := (he.link ha hb).not.and ((he.link ha d).not.and (he.link hb d).not)
  have spokes := (he.link hc ha).and ((he.link hc hb).and ((he.link hc d).and leaves))
  have claw := (ha.eqNat hb).not.and ((ha.eqNat d).not.and ((hb.eqNat d).not.and spokes))
  exact hg.all (hg.up.all (hg.up.up.all (hg.up.up.up.all claw.not)))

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

private theorem checksPass : Checks Pass := by
  have hi : Reads (Prod.fst : MaxCutInstance × Cert → MaxCutInstance) := readPair.1
  have hw : Reads (Prod.snd : MaxCutInstance × Cert → Cert) := readPair.2
  have hn := hi.left
  have he := hi.right.left
  have hk := hi.right.right
  have ha := hw.left
  have hs := hw.right.left
  have hc := hw.right.right
  have zero : Reads (fun _ : MaxCutInstance × Cert => (0 : ℕ)) :=
    ⟨_, polyConst [], fun _ _ _ => rfl⟩
  have e : Reads (Prod.snd : (MaxCutInstance × Cert) × (ℕ × ℕ) → ℕ × ℕ) := readPair.2
  have v : Reads (Prod.snd : (MaxCutInstance × Cert) × ℕ → ℕ) := readPair.2
  have valid := he.nodup.and (he.all ((e.left.ltNat hn.up).and ((e.right.ltNat hn.up).and
    ((e.left.eqNat e.right).not.and (he.up.memEdge e.right e.left).not))))
  have cover := he.all ((ha.up.memNat e.left).and (ha.up.memNat e.right))
  have left := hs.up.memNat e.left
  have right := hs.up.memNat e.right
  have cross := hc.all ((he.up.memEdge e.left e.right).and
    ((left.and right.not).disj (left.not.and right)))
  have cut := (hs.all (v.ltNat hn.up)).and (hc.nodup.and ((hc.lengthEq hk).and cross))
  exact valid.and ((zero.ltNat hk).and ((ha.all (v.ltNat hn.up)).and
    (cover.and ((he.noClaw ha).and cut))))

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
    rw [← en, List.length_append, length_delimit]
    have := MinimumEquivalentDigraph.size_decodeNat_le p
    omega
  have vertices (V : List ℕ) (l : V.length ≤ 2 * E.length) (b : ∀ v ∈ V, v < n) :
      (bitEncode V).length ≤ 2 * x.length * (2 * x.length + 1) :=
    (list_nat_encode_length_le V x.length fun v hv =>
      (Nat.size_le_size (b v hv).le).trans hn).trans (Nat.mul_le_mul_right _ (by omega))
  have va := vertices A ha bound
  have vs := vertices S hs side
  have edges : (bitEncode C).length ≤ x.length * (2 * (3 * x.length + 1) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le C (3 * x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hc.trans he))
    intro e h
    obtain ⟨u, v, _⟩ := hw.2 e (good e h).1
    have h₁ := (Nat.size_le_size u.le).trans hn
    have h₂ := (Nat.size_le_size v.le).trans hn
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  change (delimit (bitEncode A) ++ (delimit (bitEncode S) ++ bitEncode C)).length ≤ _
  rw [List.length_append, List.length_append, length_delimit, length_delimit]
  nlinarith

/-! ### From raw frames to the NP verifier -/

private theorem certificateVerifier (test : Checks Pass) :
    ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Pass (i, c) := by
  obtain ⟨t, ht, et⟩ := test
  let V := fun q : List Bool × List Bool => (bitDecode (α := MaxCutInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && t (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have un : IsPolyTime unframeBits := polyBlocks _ _ _
    have x := polyFirstFrame.comp un
    have w := polyAfterFrame.comp un
    have edges : PolyDecodable (List (ℕ × ℕ)) :=
      polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    have inst : PolyDecodable MaxCutInstance :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
    have l := polyDecodable_list polyDecodable_nat
    have cert : PolyDecodable Cert := polyDecodable_prod l (polyDecodable_prod l edges)
    have test := combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) ((polyPack x w).comp ht)
    refine polyFromRaw test fun ⟨a, b⟩ => ?_
    have pair : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
    simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · intro x w
    cases hx : bitDecode (α := MaxCutInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c =>
        have hd : bitDecode (delimit x ++ w) = some (i, c) := by
          rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
          simp [hx, hw]
        simp [V, hx, hw, et _ _ hd]

/-- **SIMPLE MAX CUT for claw-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutClawFree_mem_NP :
    simpleMaxCutClawFreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, spec⟩ := certificateVerifier checksPass
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := MaxCutInstance) x with
    | none => simp [simpleMaxCutClawFreeDec, hx] at h
    | some i =>
      simp only [simpleMaxCutClawFreeDec, hx, decide_eq_true_eq] at h
      obtain ⟨c, hp, ha, hs⟩ := complete h.1 h.2
      exact ⟨bitEncode c, by simpa using short hx hp ha hs,
        (spec _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hp⟩⟩
  · rintro ⟨w, _, hw⟩
    obtain ⟨i, c, hx, _, hp⟩ := (spec _ _).mp hw
    simpa only [simpleMaxCutClawFreeDec, hx, decide_eq_true_eq] using sound hp

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree
