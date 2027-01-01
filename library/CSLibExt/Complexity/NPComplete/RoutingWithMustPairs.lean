/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RoutingWithMustPairsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.ProdSigma
import Mathlib.Order.WellFoundedSet

/-!
# ROUTING WITH MUST PAIRS is NP-complete

`routingWithMustPairs_npComplete` states that the decision problem `routingWithMustPairsDec` lies
in NP and that every decision problem in NP has a polynomial-time many-one reduction to it. The
hardness part reduces MONOTONE 3-SAT to ROUTING WITH MUST PAIRS.

`CSLibExt.Complexity.NPComplete.RoutingWithMustPairsDefs` describes the problem, its encoding and
its sources. The proof is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RoutingWithMustPairs

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Logic.LegacyPL (CNF)
open DirectedTwoDisjointConnectingPaths (IsDirectedPath)
open DominatingSetGirthNineHX85K14Free (Reads Test readsId readsConst)
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec)
open PathWithForbiddenPairs (PathWithForbiddenPairsInstance)
open Relation (TransGen)

private abbrev Arcs := List (ℕ × ℕ)

/-- `v` is reachable from `u` along one or more arcs of `A`. -/
private abbrev Reach (A : Arcs) : ℕ → ℕ → Prop := TransGen fun u v => (u, v) ∈ A

private theorem pairwise_reach {A : Arcs} {p : List ℕ} (h : p.IsChain fun u v => (u, v) ∈ A) :
    p.Pairwise (Reach A) :=
  (h.imp fun _ _ => TransGen.single : p.IsChain (Reach A)).pairwise

/-- In an acyclic digraph every walk from `s` to `t` is a path. -/
private theorem isDirectedPath_iff {A : Arcs} (hA : ∀ v, ¬ Reach A v v) {s t : ℕ} {p : List ℕ} :
    IsDirectedPath A s t p ↔
      p.headD 0 = s ∧ p.IsChain (fun u v => (u, v) ∈ A) ∧ ∃ r, p = r ++ [t] := by
  constructor
  · rintro ⟨hs, ht, -, hp⟩
    exact ⟨by simp [List.headD_eq_head?_getD, hs], hp, List.getLast?_eq_some_iff.1 ht⟩
  · rintro ⟨hs, hp, r, rfl⟩
    refine ⟨?_, by simp, (pairwise_reach hp).imp fun h => ?_, hp⟩
    · cases r <;> simpa using hs
    · rintro rfl
      exact hA _ h

/-! ## Tests on decoded data

`Reads f` says that a polynomial-time map sends each bit string that decodes to `x` to one that
decodes to `f x`, and `Test P` that a polynomial-time test decides `P x` on those bit strings. -/

section Tests

variable {X Y Z : Type} [BitstringEncoding X] [BitstringEncoding Y] [BitstringEncoding Z]

/-- A value that is read can be passed to a map that is polynomial-time on canonical encodings. -/
private theorem readsMap {f : X → Y} {g : Y → Z} (hf : Reads f) (hY : PolyCanonical Y)
    (hg : PolyRaw g) : Reads fun x => g (f x) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨C, hC, eC⟩ := hY
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨fun s => G (C (F s)), (hF.comp hC).comp hG, fun s x hs => ?_⟩
  simp only [eC _ _ (eF s x hs), eG, bitDecode_bitEncode]

private theorem testTrue {f : X → Bool} (hf : Reads f) : Test fun x => f x = true := by
  obtain ⟨F, hF, eF⟩ := hf
  exact ⟨_, polyHead hF, fun s x hs => by simp [bool_eq_of_decode (eF s x hs)]⟩

private theorem testImp {P Q : X → Prop} (hP : Test P) (hQ : Test Q) :
    Test fun x => P x → Q x := by
  simpa only [imp_iff_not_or] using hP.neg.either hQ

private theorem testEnds {n : X → ℕ} {A : X → Arcs} (hn : Reads n) (hA : Reads A) :
    Test fun x => ∀ e ∈ A x, e.1 < n x ∧ e.2 < n x := by
  have e := (readsId (X := X × ℕ × ℕ)).snd
  exact hA.allEntries ((e.fst.lt hn.weaken).both (e.snd.lt hn.weaken))

private theorem testVertex {p : X → List ℕ} {u : X → ℕ} (hp : Reads p) (hu : Reads u) :
    Test fun x => u x ∈ p x := by
  have h := hp.someEntry (R := fun x v => v = u x) ((readsId (X := X × ℕ)).snd.eq hu.weaken)
  simpa only [exists_eq_right] using h

private theorem isChain_iff_zip {R : ℕ → ℕ → Prop} : ∀ l : List ℕ,
    l.IsChain R ↔ ∀ e ∈ l.zip l.tail, R e.1 e.2
  | [] | [_] => by simp
  | a :: b :: l => by simpa using fun _ => isChain_iff_zip (b :: l)

private theorem testChain {A : X → Arcs} {p : X → List ℕ} (hA : Reads A) (hp : Reads p) :
    Test fun x => (p x).IsChain fun u v => (u, v) ∈ A x := by
  have tail : PolyRaw fun l : List ℕ => l.tail := ⟨afterFrame, polyAfterFrame, fun
    | [] => rfl
    | _ :: _ => by simp [PolyRaw.encode_cons]⟩
  have h := readsMap (g := fun l : List ℕ => l.zip l.tail) hp
    (polyCanonical_list polyCanonical_nat) ((PolyRaw.id.pair tail).comp PolyRaw.zip)
  have e := (readsId (X := X × ℕ × ℕ)).snd
  simpa only [isChain_iff_zip] using h.allEntries (hA.weaken.arc e.fst e.snd)

end Tests

/-! ## Membership in NP -/

/-- Local conditions on a list `D` of pairs. They say that the arcs `A` form an acyclic digraph
and that `D` is their transitive closure (`isClosure_iff`). -/
private def IsClosure (A D : Arcs) : Prop :=
  (∀ a ∈ A, a ∈ D ∧ ∀ d ∈ D, a.2 = d.1 → (a.1, d.2) ∈ D) ∧
    ∀ d ∈ D, d.1 ≠ d.2 ∧ (d ∈ A ∨ ∃ a ∈ A, a.1 = d.1 ∧ (a.2, d.2) ∈ D)

private theorem isClosure_iff {A D : Arcs} :
    IsClosure A D ↔ (∀ v, ¬ Reach A v v) ∧ ∀ d, d ∈ D ↔ Reach A d.1 d.2 := by
  constructor
  · rintro ⟨hA, hD⟩
    have cover {u v : ℕ} (h : Reach A u v) : (u, v) ∈ D := by
      induction h using TransGen.head_induction_on with
      | single h => exact (hA _ h).1
      | head h _ ih => exact (hA _ h).2 _ ih rfl
    have acyclic (v : ℕ) : ¬ Reach A v v := fun h => (hD _ (cover h)).1 rfl
    refine ⟨acyclic, fun ⟨u, v⟩ => ⟨fun h => ?_, cover⟩⟩
    -- Reachability is a strict order, so it is well founded on the finitely many first entries.
    have : IsStrictOrder ℕ fun u v => Reach A v u :=
      { irrefl := acyclic, trans := fun _ _ _ h k => k.trans h }
    have wf := (D.map Prod.fst).finite_toSet.wellFoundedOn (r := fun u v => Reach A v u)
    have mem {u : ℕ} (h : (u, v) ∈ D) : u ∈ {u | u ∈ D.map Prod.fst} :=
      List.mem_map_of_mem (f := Prod.fst) h
    refine wf.induction (mem h) (P := fun u => (u, v) ∈ D → Reach A u v) (fun u _ ih h => ?_) h
    rcases (hD _ h).2 with ha | ⟨⟨_, w⟩, ha, rfl, hw⟩
    · exact .single ha
    · exact .head ha (ih w (mem hw) (.single ha) hw)
  · rintro ⟨acyclic, hD⟩
    refine ⟨fun a ha => ⟨(hD a).2 (.single ha), fun d hd h => (hD _).2 (.head ha ?_)⟩,
      fun d hd => ⟨fun h => ?_, ?_⟩⟩
    · exact h ▸ (hD d).1 hd
    · exact acyclic d.2 (h ▸ (hD d).1 hd)
    · obtain ⟨w, hw, h⟩ := TransGen.head'_iff.1 ((hD d).1 hd)
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
      · exact .inl (by rwa [← h] at hw)
      · exact .inr ⟨_, hw, rfl, (hD _).2 h⟩

private theorem reach_ends {A : Arcs} {u v : ℕ} (h : Reach A u v) :
    u ∈ A.map Prod.fst ∧ v ∈ A.map Prod.snd := by
  obtain ⟨_, hu, -⟩ := TransGen.head'_iff.1 h
  obtain ⟨_, -, hv⟩ := TransGen.tail'_iff.1 h
  exact ⟨List.mem_map_of_mem (f := Prod.fst) hu, List.mem_map_of_mem (f := Prod.snd) hv⟩

private theorem exists_closure (A : Arcs) :
    ∃ D : Arcs, (∀ d, d ∈ D ↔ Reach A d.1 d.2) ∧ D.length ≤ A.length * A.length := by
  classical
  refine ⟨(A.map Prod.fst ×ˢ A.map Prod.snd).filter fun d => Reach A d.1 d.2,
    fun ⟨u, v⟩ => ?_, ?_⟩
  · simpa only [List.mem_filter, List.mem_product, decide_eq_true_eq, and_iff_right_iff_imp]
      using reach_ends
  · exact (List.length_filter_le ..).trans (by simp [List.length_product])

/-- A certificate: the transitive closure of the arcs, and the path without its last vertex. -/
private abbrev Certificate := Arcs × List ℕ

/-- What the verifier checks of a decoded instance and a decoded certificate. -/
private def Accept (i : PathWithForbiddenPairsInstance) (c : Certificate) : Prop :=
  let p := c.2 ++ [i.2.2.2.1]
  PathWithForbiddenPairs.WellFormed i ∧ IsClosure i.2.1 c.1 ∧ (∀ m ∈ i.2.2.2.2, m ∈ c.1) ∧
    p.headD 0 = i.2.2.1 ∧ p.IsChain (fun u v => (u, v) ∈ i.2.1) ∧
      ∀ m ∈ i.2.2.2.2, m.1 ∈ p → m.2 ∈ p

private theorem sound {i : PathWithForbiddenPairsInstance} {c : Certificate} (h : Accept i c) :
    WellFormed i ∧ RoutingWithMustPairsFeasible i := by
  obtain ⟨hw, hD, hM, hs, hc, hp⟩ := h
  obtain ⟨hA, hD⟩ := isClosure_iff.1 hD
  exact ⟨⟨hw, hA, fun m hm => (hD m).1 (hM m hm)⟩, _,
    (isDirectedPath_iff hA).2 ⟨hs, hc, _, rfl⟩, hp⟩

private theorem complete {i : PathWithForbiddenPairsInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : RoutingWithMustPairsFeasible i) :
    ∃ c, Accept i c ∧ (bitEncode c).length ≤ 12 * (x.length + 1) ^ 3 := by
  obtain ⟨hw, hA, hM⟩ := hw
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨hs, hc, r, rfl⟩ := (isDirectedPath_iff hA).1 hp
  obtain ⟨D, hD, hl⟩ := exists_closure i.2.1
  refine ⟨(D, r), ⟨hw, isClosure_iff.2 ⟨hA, hD⟩, fun m hm => (hD m).2 (hM m hm), hs, hc, h⟩, ?_⟩
  have hE : i.2.1.length ≤ x.length := decoded_middle_list_length_le (a := i.1) (c := i.2.2) hx
  have size {v : ℕ} (hv : v ∈ i.2.1.map Prod.fst ∨ v ∈ i.2.1.map Prod.snd) :
      v.size ≤ x.length + 1 := by
    have hv : v < i.1 := by
      rcases hv with hv | hv <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      · exact (hw.1 a ha).1
      · exact (hw.1 a ha).2
    have hn := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields (a := i.1) (b := i.2) hx).1] at hn
    have := length_frames x
    exact (Nat.size_le_size hv.le).trans (by omega)
  have hr : r ⊆ i.2.1.map Prod.fst := fun v hv => (reach_ends
    ((List.pairwise_append.1 (pairwise_reach hc)).2.2 v hv _ (List.mem_singleton_self _))).1
  have h₁ := MinimumEquivalentDigraph.length_encode_list_le D (3 * x.length + 4) fun d hd => by
    obtain ⟨hu, hv⟩ := reach_ends ((hD d).1 hd)
    have := size (.inl hu)
    have := size (.inr hv)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have h₂ := list_nat_encode_length_le r (x.length + 1) fun v hv => size (.inl (hr hv))
  have h₃ := ((List.nodup_append.1 hp.2.2.1).1.subperm hr).length_le
  rw [List.length_map] at h₃
  have h₄ := h₁.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul hE hE)))
  have h₅ := h₂.trans (Nat.mul_le_mul_right _ (h₃.trans hE))
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  nlinarith

private theorem testIsClosure {X : Type} [BitstringEncoding X] {A D : X → Arcs} (hA : Reads A)
    (hD : Reads D) : Test fun x => IsClosure (A x) (D x) := by
  have a := (readsId (X := X × ℕ × ℕ)).snd
  have d := (readsId (X := (X × ℕ × ℕ) × ℕ × ℕ)).snd
  exact (hA.allEntries ((hD.weaken.arc a.fst a.snd).both (hD.weaken.allEntries
      (testImp (a.snd.weaken.eq d.fst) (hD.weaken.weaken.arc a.fst.weaken d.snd))))).both
    (hD.allEntries ((a.fst.eq a.snd).neg.both ((hA.weaken.arc a.fst a.snd).either
      (hA.weaken.someEntry ((d.fst.eq a.fst.weaken).both
        (hD.weaken.weaken.arc d.snd a.snd.weaken))))))

private theorem testAccept :
    Test fun z : PathWithForbiddenPairsInstance × Certificate => Accept z.1 z.2 := by
  have i := (readsId (X := PathWithForbiddenPairsInstance × Certificate)).fst
  have c := (readsId (X := PathWithForbiddenPairsInstance × Certificate)).snd
  have A := i.snd.fst
  have s := i.snd.snd.fst
  have t := i.snd.snd.snd.fst
  have M := i.snd.snd.snd.snd
  have list := polyCanonical_list polyCanonical_nat
  have p := readsMap (c.snd.pair t) (polyCanonical_prod list polyCanonical_nat)
    (PolyRaw.fst.append PolyRaw.snd.singleton)
  have start := readsMap (g := fun p => p.headD 0) p list ⟨firstFrame, polyFirstFrame, fun
    | [] => rfl
    | _ :: _ => by simp [PolyRaw.encode_cons]⟩
  have e := (readsId (X := (PathWithForbiddenPairsInstance × Certificate) × ℕ × ℕ)).snd
  exact ((testEnds i.fst A).both ((s.lt i.fst).both ((t.lt i.fst).both (testEnds i.fst M)))).both
    ((testIsClosure A c.fst).both ((M.allEntries (c.fst.weaken.arc e.fst e.snd)).both
      ((start.eq s).both ((testChain A p).both
        (M.allEntries (testImp (testVertex p.weaken e.fst) (testVertex p.weaken e.snd)))))))

private theorem mem_NP : routingWithMustPairsDec ∈ Cslib.Complexity.NP := by
  have arcs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hd : PolyDecodable (PathWithForbiddenPairsInstance × Certificate) :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod arcs
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat arcs))))
      (polyDecodable_prod arcs (polyDecodable_list polyDecodable_nat))
  obtain ⟨f, hf, ef⟩ := testAccept
  let check (s : List Bool) :=
    (bitDecode (α := PathWithForbiddenPairsInstance × Certificate) s).isSome && f s
  have hcheck : IsPolyTime check := IsPolyTime.combine Bool.and (hd _ polyId) hf
  have hjoin : IsPolyTime fun z : List Bool × List Bool => delimit z.1 ++ z.2 :=
    PolyTime.comp2 (PolyTime.fst.comp StreamScan.polyDelimit) PolyTime.snd PolyTime.append
  have check_iff (x w : List Bool) : check (delimit x ++ w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
    have hxw := Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq
      (α := PathWithForbiddenPairsInstance) (β := Certificate) (delimit x ++ w)
    rw [undelimit_delimit, Option.bind_some] at hxw
    cases hx : bitDecode (α := PathWithForbiddenPairsInstance) x with
    | none => simp [check, hxw, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [check, hxw, hx, hw]
      | some c => simpa [check, hxw, hx, hw] using ef _ (i, c) (by simp [hxw, hx, hw])
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 3, fun z => check (delimit z.1 ++ z.2),
    hjoin.comp hcheck, fun x => ?_⟩
  simp only [check_iff]
  cases hx : bitDecode (α := PathWithForbiddenPairsInstance) x with
  | none => simp [routingWithMustPairsDec, hx]
  | some i =>
    simp only [routingWithMustPairsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, i, c, rfl, bitDecode_bitEncode c, hc⟩
    · rintro ⟨w, -, i, c, ⟨⟩, -, hc⟩
      exact sound hc

/-! ## Layered digraphs -/

/-- Layer `r` consists of the vertices `3 * r`, `3 * r + 1` and `3 * r + 2`. For each `r ≤ K`,
there are arcs from every vertex of layer `r` to every vertex of layer `r + 1`. -/
private def layers (K : ℕ) : Arcs :=
  (List.range (K + 1)).flatMap fun r =>
    (List.range 3 ×ˢ List.range' 3 3).map fun e => (3 * r + e.1, 3 * r + e.2)

private theorem mem_layers {K u v : ℕ} :
    (u, v) ∈ layers K ↔ u / 3 ≤ K ∧ v / 3 = u / 3 + 1 := by
  simp only [layers, List.mem_flatMap, List.mem_range, List.mem_map, Prod.exists,
    List.mem_product, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, i, j, hij, rfl, rfl⟩
    omega
  · exact fun h => ⟨u / 3, by omega, u % 3, v % 3 + 3, by omega, by omega, by omega⟩

private theorem reach_layers {K u v : ℕ} :
    Reach (layers K) u v ↔ u / 3 < v / 3 ∧ v / 3 ≤ K + 1 := by
  constructor
  · intro h
    induction h with
    | single h => have := mem_layers.1 h; omega
    | tail _ h ih => have := mem_layers.1 h; omega
  · rintro ⟨h, hv⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
    induction d generalizing v with
    | zero => exact .single (mem_layers.2 (by omega))
    | succ d ih =>
      exact .tail (ih (v := 3 * (u / 3 + d + 1)) (by omega) (by omega) (by omega))
        (mem_layers.2 (by omega))

private theorem layers_acyclic (K v : ℕ) : ¬ Reach (layers K) v v :=
  fun h => lt_irrefl _ (reach_layers.1 h).1

/-- A path from the first vertex of layer `0` to the first vertex of layer `K + 1` consists of one
vertex of each layer, and the vertices of the layers in between are arbitrary. -/
private theorem path_iff {K : ℕ} {p : List ℕ} :
    IsDirectedPath (layers K) 0 (3 * (K + 1)) p ↔ ∃ o : ℕ → ℕ, (∀ r, o r < 3) ∧ o 0 = 0 ∧
      o (K + 1) = 0 ∧ p = (List.range (K + 2)).map fun r => 3 * r + o r := by
  rw [isDirectedPath_iff (layers_acyclic K)]
  constructor
  · rintro ⟨hs, hc, r, hr⟩
    have layer (k : ℕ) (hk : k < p.length) : p[k] / 3 = k := by
      induction k with
      | zero => rw [← List.getD_eq_getElem p 0 hk, ← List.headD_eq_getD, hs]
      | succ k ih => rw [(mem_layers.1 (List.isChain_iff_getElem.1 hc k hk)).2, ih]
    have hK : K + 1 = r.length := by simpa [hr] using layer r.length (by simp [hr])
    refine ⟨fun k => p.getD k 0 % 3, fun k => Nat.mod_lt _ (by decide), ?_, ?_,
      List.ext_getElem (by simp [hr, hK]) fun k h₁ _ => ?_⟩
    · exact congrArg (· % 3) (List.headD_eq_getD.symm.trans hs)
    · simp [hr, hK]
    · have := layer k h₁
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₁]
      omega
  · rintro ⟨o, ho, h0, h1, rfl⟩
    refine ⟨by simp [List.range_succ_eq_map, h0], ?_,
      (List.range (K + 1)).map fun r => 3 * r + o r, by simp [List.range_succ, h1]⟩
    rw [List.isChain_map, List.isChain_range_succ]
    intro r hr
    have h₁ := ho r
    have h₂ := ho r.succ
    exact mem_layers.2 (by omega)

private theorem mem_choice {K : ℕ} {o : ℕ → ℕ} (ho : ∀ r, o r < 3) {v : ℕ} (hv : v / 3 ≤ K + 1) :
    v ∈ (List.range (K + 2)).map (fun r => 3 * r + o r) ↔ v % 3 = o (v / 3) := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, -, rfl⟩
    have := ho r
    rw [show (3 * r + o r) / 3 = r by omega]
    omega
  · exact fun h => ⟨v / 3, by omega, by omega⟩

/-! ## The digraph of a formula -/

/-- The must-pairs of a formula with `m` clauses of three literals, listed one clause after the
other in `L`. The literal with index `i` in `L` is the vertex `i + 3` of the layer `i / 3 + 1` of
its clause, and the value `b` of the variable of the literal with index `q` is the vertex
`3 * (m + q + 1) + b` of the layer `m + q + 1`. -/
private def mustPairs (m : ℕ) (L : List (ℕ × Bool)) : Arcs :=
  L.zipIdx.flatMap fun l => L.zipIdx.flatMap fun x =>
    if x.1.1 = l.1.1 then [(l.2 + 3, 3 * (m + x.2 + 1) + l.1.2.toNat)] else []

/-- The instance of a formula: a layer for each clause and a layer for each literal, between the
layers of the start `0` and of the end. -/
private def target (m : ℕ) (L : List (ℕ × Bool)) : PathWithForbiddenPairsInstance :=
  (3 * (m + L.length + 2), layers (m + L.length), 0, 3 * (m + L.length + 1), mustPairs m L)

private theorem forall_mustPairs {m : ℕ} {L : List (ℕ × Bool)} {P : ℕ × ℕ → Prop} :
    (∀ e ∈ mustPairs m L, P e) ↔ ∀ i l q x, L[i]? = some l → L[q]? = some x → x.1 = l.1 →
      P (i + 3, 3 * (m + q + 1) + l.2.toNat) := by
  simp only [mustPairs, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · exact fun h i l q x hi hq hx => h _ ⟨(l, i), hi, (x, q), hq, by simp [hx]⟩
  · rintro h e ⟨⟨l, i⟩, hi, ⟨x, q⟩, hq, he⟩
    split at he
    · obtain rfl := List.mem_singleton.1 he
      exact h i l q x hi hq (by assumption)
    · simp at he

private theorem mustPairs_layers {m : ℕ} {L : List (ℕ × Bool)} (hL : L.length = 3 * m) :
    ∀ e ∈ mustPairs m L, e.1 / 3 < e.2 / 3 ∧ e.2 / 3 ≤ m + L.length :=
  forall_mustPairs.2 fun i l q x hi hq _ => by
    obtain ⟨hi, -⟩ := List.getElem_of_getElem? hi
    obtain ⟨hq, -⟩ := List.getElem_of_getElem? hq
    have := l.2.toNat_lt
    dsimp only
    omega

private theorem wellFormed_target {m : ℕ} {L : List (ℕ × Bool)} (hL : L.length = 3 * m) :
    WellFormed (target m L) := by
  refine ⟨⟨fun ⟨u, v⟩ h => ?_, ?_, ?_, fun e he => ?_⟩, layers_acyclic _, fun e he => ?_⟩
  · have := mem_layers.1 h
    dsimp only [target]
    omega
  · dsimp only [target]; omega
  · dsimp only [target]; omega
  · have := mustPairs_layers hL e he
    dsimp only [target]
    omega
  · have := mustPairs_layers hL e he
    exact reach_layers.2 (by omega)

/-- A solution is a choice of one vertex in each layer such that, whenever a literal is chosen in
its clause, the layers of all the literals with the same variable choose its sign. -/
private theorem feasible_target_iff {m : ℕ} {L : List (ℕ × Bool)} (hL : L.length = 3 * m) :
    RoutingWithMustPairsFeasible (target m L) ↔ ∃ o : ℕ → ℕ, (∀ r, o r < 3) ∧ o 0 = 0 ∧
      o (m + L.length + 1) = 0 ∧ ∀ i l q x, L[i]? = some l → L[q]? = some x → x.1 = l.1 →
        i % 3 = o (i / 3 + 1) → o (m + q + 1) = l.2.toNat := by
  simp only [RoutingWithMustPairsFeasible, target, path_iff]
  have key {o : ℕ → ℕ} (ho : ∀ r, o r < 3) :
      (∀ e ∈ mustPairs m L,
        e.1 ∈ (List.range (m + L.length + 2)).map (fun r => 3 * r + o r) →
          e.2 ∈ (List.range (m + L.length + 2)).map (fun r => 3 * r + o r)) ↔
        ∀ i l q x, L[i]? = some l → L[q]? = some x → x.1 = l.1 →
          i % 3 = o (i / 3 + 1) → o (m + q + 1) = l.2.toNat :=
    forall_mustPairs.trans <| forall₄_congr fun i l q x => forall₃_congr fun hi hq _ => by
      obtain ⟨hi, -⟩ := List.getElem_of_getElem? hi
      obtain ⟨hq, -⟩ := List.getElem_of_getElem? hq
      have := l.2.toNat_lt
      rw [mem_choice ho (by omega), mem_choice ho (by omega), show (i + 3) / 3 = i / 3 + 1 by omega,
        show (3 * (m + q + 1) + l.2.toNat) / 3 = m + q + 1 by omega]
      omega
  constructor
  · rintro ⟨_, ⟨o, ho, h0, h1, rfl⟩, h⟩
    exact ⟨o, ho, h0, h1, (key ho).1 h⟩
  · rintro ⟨o, ho, h0, h1, h⟩
    exact ⟨_, ⟨o, ho, h0, h1, rfl⟩, (key ho).2 h⟩

/-- The instance has a solution exactly when an assignment makes a literal of each clause true. -/
private theorem feasible_target {m : ℕ} {L : List (ℕ × Bool)} (hL : L.length = 3 * m) :
    RoutingWithMustPairsFeasible (target m L) ↔
      ∃ v : ℕ → Bool, ∀ j < m, ∃ p < 3, ∃ l, L[3 * j + p]? = some l ∧ v l.1 = l.2 := by
  classical
  rw [feasible_target_iff hL]
  constructor
  · rintro ⟨o, ho, -, -, h⟩
    refine ⟨fun x => ∃ q l, L[q]? = some l ∧ l.1 = x ∧ o (m + q + 1) = 1, fun j hj => ?_⟩
    have hp := ho (j + 1)
    have hi : 3 * j + o (j + 1) < L.length := by omega
    obtain ⟨l, hl⟩ : ∃ l, L[3 * j + o (j + 1)]? = some l := ⟨_, List.getElem?_eq_getElem hi⟩
    have key {q : ℕ} {x : ℕ × Bool} (hq : L[q]? = some x) (hx : x.1 = l.1) :
        o (m + q + 1) = l.2.toNat :=
      h _ l q x hl hq hx (by rw [show (3 * j + o (j + 1)) / 3 = j by omega]; omega)
    refine ⟨_, hp, l, hl, ?_⟩
    cases hb : l.2 with
    | true => exact decide_eq_true ⟨_, l, hl, rfl, by rw [key hl rfl, hb]; rfl⟩
    | false =>
      refine decide_eq_false ?_
      rintro ⟨q, x, hq, hx, h1⟩
      simp [key hq hx, hb] at h1
  · rintro ⟨v, hv⟩
    choose! f hf hs using hv
    let o : ℕ → ℕ
      | 0 => 0
      | r + 1 => if r < m then f r else ((L[r - m]?).any fun l => v l.1).toNat
    refine ⟨o, fun r => ?_, rfl, ?_, fun i l q x hi hq hx h => ?_⟩
    · cases r with
      | zero => exact Nat.zero_lt_succ 2
      | succ r =>
        dsimp only [o]
        split_ifs with h
        · exact hf r h
        · exact (Bool.toNat_lt _).trans (by decide)
    · simp [o]
    · obtain ⟨hi', -⟩ := List.getElem_of_getElem? hi
      have hj : i / 3 < m := by omega
      obtain ⟨l', hl, hv⟩ := hs _ hj
      have hf : o (i / 3 + 1) = f (i / 3) := ite_eq_left hj
      rw [← hf, ← h, Nat.div_add_mod, hi] at hl
      obtain rfl := Option.some.inj hl
      simp [o, hq, hx, hv]

/-! ## The reduction from MONOTONE 3-SAT -/

private theorem length_flatten {φ : CNF} (hφ : ∀ c ∈ φ, c.length = 3) :
    φ.flatten.length = 3 * φ.length := by
  rw [List.length_flatten, List.map_congr_left hφ, List.map_const', List.sum_replicate, smul_eq_mul,
    mul_comm]

private theorem satisfies_iff {φ : CNF} (hφ : ∀ c ∈ φ, c.length = 3) (v : ℕ → Bool) :
    φ.Satisfies v ↔
      ∀ j < φ.length, ∃ p < 3, ∃ l, φ.flatten[3 * j + p]? = some l ∧ v l.1 = l.2 := by
  induction φ with
  | nil => simp
  | cons c φ ih =>
    have hc := hφ c (by simp)
    have head (p : ℕ) (hp : p < 3) : (c :: φ).flatten[3 * 0 + p]? = c[p]? := by
      simp [List.getElem?_append_left (hc ▸ hp)]
    have tail (j p : ℕ) : (c :: φ).flatten[3 * (j + 1) + p]? = φ.flatten[3 * j + p]? := by
      rw [List.flatten_cons, List.getElem?_append_right (by omega), hc]
      congr 1
      omega
    rw [Cslib.Logic.LegacyPL.CNF.satisfies_cons, ih fun d hd => hφ d (by simp [hd]),
      List.length_cons, Nat.forall_lt_succ_left']
    simp only [tail]
    refine and_congr_left fun _ => ⟨fun ⟨l, hl, h⟩ => ?_, fun ⟨p, hp, l, hl, h⟩ => ?_⟩
    · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hl
      have h3 := hc ▸ (List.getElem_of_getElem? hp).1
      exact ⟨p, h3, l, (head p h3).trans hp, h⟩
    · exact ⟨l, List.mem_of_getElem? ((head p hp).symm.trans hl), h⟩

private theorem feasible_iff {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSat.MonotoneThreeSatFeasible i ↔ ∃ v, i.2.Satisfies v := by
  constructor
  · rintro ⟨a, -, h⟩
    exact ⟨_, h⟩
  · rintro ⟨v, h⟩
    refine ⟨(List.range i.1).map v, by simp, fun c hc => ?_⟩
    obtain ⟨l, hl, e⟩ := h c hc
    exact ⟨l, hl, by simpa [(hw c hc).2.1 l hl] using e⟩

private theorem polyLayers {X : Type} [BitstringEncoding X] {K : X → ℕ}
    (hK : PolyRaw fun x => List.range (K x + 1)) : PolyRaw fun x => layers (K x) := by
  have hr := (PolyRaw.const 3).natMul ((PolyRaw.fst (α := X × ℕ) (β := ℕ × ℕ)).comp PolyRaw.snd)
  exact PolyRaw.listFlatMap (f := fun _ r => (List.range 3 ×ˢ List.range' 3 3).map fun e =>
    (3 * r + e.1, 3 * r + e.2)) hK (PolyRaw.listMap
      (f := fun (x : X × ℕ) (e : ℕ × ℕ) => (3 * x.2 + e.1, 3 * x.2 + e.2)) (PolyRaw.const _)
      ((hr.natAdd (PolyRaw.snd.comp PolyRaw.fst)).pair
        (hr.natAdd (PolyRaw.snd.comp PolyRaw.snd))))

private theorem polyMustPairs {X : Type} [BitstringEncoding X] {m : X → ℕ}
    {L : X → List (ℕ × Bool)} (hm : PolyRaw m) (hL : PolyRaw L) :
    PolyRaw fun x => mustPairs (m x) (L x) := by
  let W := (X × (ℕ × Bool) × ℕ) × (ℕ × Bool) × ℕ
  have hx : PolyRaw fun w : W => w.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have hl : PolyRaw fun w : W => w.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have hy : PolyRaw fun w : W => w.2 := PolyRaw.snd
  have hb : PolyRaw Bool.toNat :=
    (PolyRaw.ite PolyRaw.id (PolyRaw.const 1) (PolyRaw.const 0)).congr fun b => by cases b <;> rfl
  have h := PolyRaw.ite
    ((((hy.comp PolyRaw.fst).comp PolyRaw.fst).pair ((hl.comp PolyRaw.fst).comp PolyRaw.fst)).comp
      PolyRaw.natEq)
    (PolyRaw.singleton (((hl.comp PolyRaw.snd).natAdd (PolyRaw.const 3)).pair
      (((PolyRaw.const 3).natMul (((hx.comp hm).natAdd (hy.comp PolyRaw.snd)).comp
        PolyRaw.succ)).natAdd (((hl.comp PolyRaw.fst).comp PolyRaw.snd).comp hb)))) PolyRaw.nil
  simp only [decide_eq_true_eq] at h
  exact PolyRaw.listFlatMapIdx (f := fun x l => (L x).zipIdx.flatMap fun y =>
    if y.1.1 = l.1.1 then [(l.2 + 3, 3 * (m x + y.2 + 1) + l.1.2.toNat)] else []) hL
      (PolyRaw.listFlatMapIdx (PolyRaw.fst.comp hL) h)

private theorem polyTarget :
    PolyRaw fun i : MonotoneThreeSatInstance => target i.2.length i.2.flatten := by
  have hφ : PolyRaw fun i : MonotoneThreeSatInstance => i.2 := PolyRaw.snd
  have hm := hφ.comp PolyRaw.length
  have hL := hφ.comp PolyRaw.flatten
  have hK := (hm.natAdd (hL.comp PolyRaw.length)).comp PolyRaw.succ
  have hrange := PolyRaw.range hK (Polynomial.C 2 * Polynomial.X + 1) fun i => by
    have h₁ := PolyRaw.length_le_encode_list i.2
    have h₂ := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le)
      (bitDecode_bitEncode i.2)
    rw [← List.length_flatten] at h₂
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, PolyRaw.encode_prod, List.length_append]
    omega
  exact ((PolyRaw.const 3).natMul (hK.comp PolyRaw.succ)).pair ((polyLayers hrange).pair
    ((PolyRaw.const 0).pair (((PolyRaw.const 3).natMul hK).pair (polyMustPairs hm hL))))

private theorem testWellFormed : Test MonotoneThreeSat.WellFormed := by
  have i := readsId (X := MonotoneThreeSatInstance)
  have c := (readsId (X := MonotoneThreeSatInstance × List (ℕ × Bool))).snd
  have l := (readsId (X := (MonotoneThreeSatInstance × List (ℕ × Bool)) × ℕ × Bool)).snd
  refine i.snd.allEntries (Test.both ?_ (Test.both ?_ (Test.either ?_ ?_)))
  · exact (readsMap c (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_bool)) PolyRaw.length).eq (readsConst 3)
  · exact c.allEntries (l.fst.lt i.fst.weaken.weaken)
  · exact c.allEntries (testTrue l.snd)
  · have h := (testTrue l.snd).neg
    simp only [Bool.not_eq_true] at h
    exact c.allEntries h

private theorem reduction :
    Cslib.Complexity.PolyManyOneRed monotoneThreeSatDec routingWithMustPairsDec := by
  obtain ⟨c, hc, ec⟩ : PolyCanonical MonotoneThreeSatInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  have hd : PolyDecodable MonotoneThreeSatInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
  obtain ⟨f, hf, ef⟩ := testWellFormed
  obtain ⟨g, hg, eg⟩ := polyTarget
  -- Malformed inputs go to the empty bit string, which decodes to no instance.
  refine ⟨fun x => if (bitDecode (α := MonotoneThreeSatInstance) x).isSome && f x then g (c x)
    else [], polyIte (IsPolyTime.combine Bool.and (hd _ polyId) hf) (hc.comp hg)
    (PolyTime.const []), fun x => ?_⟩
  have no : routingWithMustPairsDec [] = false := rfl
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [monotoneThreeSatDec, hx, no]
  | some i =>
    by_cases hw : MonotoneThreeSat.WellFormed i
    · have h3 (c) (hc : c ∈ i.2) := (hw c hc).1
      have hL := length_flatten h3
      simp only [monotoneThreeSatDec, routingWithMustPairsDec, hx, (ef x i hx).2 hw, ec x i hx,
        eg, bitDecode_bitEncode, Option.isSome_some, Bool.and_self, ite_true, decide_eq_decide,
        wellFormed_target hL, feasible_target hL, hw, feasible_iff hw, satisfies_iff h3, true_and]
    · simp [monotoneThreeSatDec, hx, hw, mt (ef x i hx).1 hw, no]

/-- **ROUTING WITH MUST PAIRS is NP-complete.** Source: Johnson, NP-completeness column (1982),
problem [2]; Ntafos and Hakimi (1979). -/
public theorem routingWithMustPairs_npComplete :
    routingWithMustPairsDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L routingWithMustPairsDec :=
  ⟨mem_NP, fun L hL => (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L hL).trans reduction⟩

end MetaMathlibExt.Complexity.NPComplete.RoutingWithMustPairs
