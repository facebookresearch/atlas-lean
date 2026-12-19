/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphHomomorphismDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# GRAPH HOMOMORPHISM belongs to NP

A certificate for an instance `(n, E, m, F)` is a list `C` of pairs of numbers: for the `j`-th pair
`(u, v)` of `E`, the images `(a, b)` of `u` and `v`. The check `check i C` runs the GRAPH COLORING
check `GraphColoring.Verification.ok` twice, with target vertices as colors:

* on `(n, E, m)` with the colors `C`: `C` has as many pairs as `E`, `n = 0` or `m ≠ 0`, every pair
  of `E` has distinct entries below `n`, every pair of `C` has distinct entries below `m`, no two
  pairs at different positions of `E` are equal or reversed, and equal endpoints of pairs of `E` get
  equal entries in the corresponding pairs of `C`;
* on `(m, F, m)` with the colors `F`, each target vertex its own color: every pair of `F` has
  distinct entries below `m`, and no two pairs at different positions of `F` are equal or reversed.

It also asks that, for every pair `(a, b)` of `C`, the pair `(a, b)` or the pair `(b, a)` belongs
to `F`. Vertices are only compared, never enumerated, so the certificate stays short when `n` and
`m` are large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  homomorphism (a vertex takes the image of its first occurrence in `E`, read by
  `GraphColoring.Verification.colorOf`, and `0` if it occurs in no pair of `E`), and a well-formed
  instance with a homomorphism `f` passes the certificate of the pairs `(f u, f v)`, which has at
  most `9 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings. It asks that the instance decodes, runs the polynomial-time
  GRAPH COLORING check `GraphColoring.Verification.gcCheck` on the raw instances of `(n, E, m)` and
  `(m, F, m)` built from the input, and compares the pairs of `C` with those of `F` by their decoded
  values with the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates it to
  `check`.
* `graphHomomorphism_mem_NP`: GRAPH HOMOMORPHISM belongs to NP.

The raw check and the verifier follow `ConjunctiveBooleanQueryMemNP`, whose private `pairEqRaw` and
`size_decodeNat_le` are copied below and whose `polyVerify` is adapted below. Running the GRAPH
COLORING check on raw instances built from the input follows `MatchingWithConflictPairsMemNP` and
`MaximumLeafSpanningTreeMemNP`; `sourceRaw` and `targetRaw` are adapted from the private `reduce` of
`MatchingWithConflictPairsMemNP`, and the certificate bound follows the private
`length_certificateOf_le_of_decode` of `ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Helpers copied from other modules

Each helper of this section copies or adapts a private declaration of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. -/

/-- Two raw pairs `k` and `p` with equal decoded entries, read on `delimit k ++ p`.

Copy of the private def `pairEqRaw` of `ConjunctiveBooleanQueryMemNP`. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

/-- The binary length of the value of a bit string `p` is at most `|p| + 1`.

Copy of the private theorem `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP`. -/
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- For a type `α` whose decoding test is polynomial-time and a raw check `R` that is
polynomial-time on any two polynomial-time maps of the input, the verifier that asks that the first
bit string decodes at `α` and that `R` passes on the two bit strings is polynomial-time.

Adapted from the private theorem `polyVerify` of `ConjunctiveBooleanQueryMemNP`. -/
private theorem isPolyTime_verify {α : Type} [BitstringEncoding α] (hα : PolyDecodable α)
    {R : List Bool → List Bool → Bool}
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) :
    IsPolyTime fun q : List Bool × List Bool => (bitDecode (α := α) q.1).isSome && R q.1 q.2 := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (hα _ hX) (hR hX hW)) fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

/-! ### The check on decoded instances -/

/-- The check of a list `C` of image pairs against a decoded instance `(n, E, m, F)`: the GRAPH
COLORING check accepts `(n, E, m)` with the colors `C` and `(m, F, m)` with the colors `F`, and for
every pair `(a, b)` of `C`, the pair `(a, b)` or the pair `(b, a)` belongs to `F`. -/
private def check (i : GraphHomomorphismInstance) (C : List (ℕ × ℕ)) : Bool :=
  GraphColoring.Verification.ok i.1 i.2.2.1 i.2.1 C &&
    GraphColoring.Verification.ok i.2.2.1 i.2.2.1 i.2.2.2 i.2.2.2 &&
    C.all fun c => i.2.2.2.any fun e => decide (e = c ∨ e = (c.2, c.1))

/-- The colors of a record of `GraphColoring.Verification.recs es cs` form a pair of `cs`. -/
private theorem mem_of_mem_recs {es cs : List (ℕ × ℕ)} {r : GraphColoring.Verification.Rec}
    (h : r ∈ GraphColoring.Verification.recs es cs) : (r.2.2.1, r.2.2.2) ∈ cs := by
  have he : GraphColoring.Verification.recs es cs =
      (es.zip cs).map fun p => (p.1.1, p.1.2, p.2.1, p.2.2) := by
    rw [List.map_zip_eq_zipWith]
    rfl
  rw [he] at h
  obtain ⟨⟨e, c⟩, hp, rfl⟩ := List.mem_map.1 h
  exact (List.of_mem_zip hp).2

/-- **Soundness.** A passing list of image pairs gives a well-formed instance with a homomorphism:
a vertex takes the image that `GraphColoring.Verification.colorOf` reads from its first occurrence
in `E`, and `0` if it occurs in no pair of `E`. -/
private theorem check_sound {i : GraphHomomorphismInstance} {C : List (ℕ × ℕ)}
    (h : check i C = true) : WellFormed i ∧ GraphHomomorphismFeasible i := by
  obtain ⟨n, E, m, F⟩ := i
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hE, hF⟩, hC⟩ := h
  obtain ⟨⟨hEnd, hEw⟩, -⟩ := GraphColoring.Verification.sound hE
  obtain ⟨⟨hFnd, hFw⟩, -⟩ := GraphColoring.Verification.sound hF
  simp only [GraphColoring.Verification.ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.all_eq_true] at hE
  obtain ⟨⟨⟨hlen, hnm⟩, hs⟩, hp⟩ := hE
  have hm : ∀ v : Fin n, 0 < m := fun v =>
    Nat.pos_of_ne_zero (hnm.resolve_left (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt v.isLt)))
  let rs := GraphColoring.Verification.recs E C
  refine ⟨⟨hEnd, hEw, hFnd, hFw⟩,
    fun v => ⟨GraphColoring.Verification.colorOf rs v.val,
      GraphColoring.Verification.colorOf_lt hs (hm v) v.val⟩, fun e he h1 h2 => ?_⟩
  obtain ⟨r, hr, h₁, h₂⟩ := GraphColoring.Verification.mem_es hlen he
  obtain ⟨c₁, c₂⟩ := GraphColoring.Verification.colorOf_rec hs hp hr
  have hab := ((GraphColoring.Verification.single_iff n m r).1 (hs r hr)).2.2.2.2.2
  obtain ⟨e', he', hor⟩ := hC _ (mem_of_mem_recs hr)
  have k₁ : GraphColoring.Verification.colorOf rs e.1 = r.2.2.1 := h₁ ▸ c₁
  have k₂ : GraphColoring.Verification.colorOf rs e.2 = r.2.2.2 := h₂ ▸ c₂
  rw [GraphTarget, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun hEq => hab ?_, ?_⟩
  · have := congrArg Fin.val hEq
    simp only at this
    rw [← k₁, ← k₂]
    exact this
  · simp only [k₁, k₂]
    rcases hor with rfl | rfl
    · exact Or.inl he'
    · exact Or.inr he'

/-- The GRAPH COLORING check accepts `(n, es, K)` with the colors `(g u, g v)` of the pairs
`(u, v)` of `es` when `(n, es, K)` is a well-formed GRAPH COLORING instance, `n = 0` or `K ≠ 0`,
and every pair `(u, v)` of `es` has `g u < K`, `g v < K` and `g u ≠ g v`. -/
private theorem ok_map {n K : ℕ} {es : List (ℕ × ℕ)} (hw : GraphColoring.WellFormed (n, es, K))
    (hnK : n = 0 ∨ K ≠ 0) (g : ℕ → ℕ)
    (hg : ∀ e ∈ es, g e.1 < K ∧ g e.2 < K ∧ g e.1 ≠ g e.2) :
    GraphColoring.Verification.ok n K es (es.map fun e => (g e.1, g e.2)) = true := by
  obtain ⟨hnd, hwf⟩ := hw
  simp only [GraphColoring.Verification.ok, GraphColoring.Verification.recs_map,
    Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, List.length_map,
    List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    GraphColoring.Verification.allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, hnK⟩, fun e he => ?_⟩, hnd.imp_of_mem fun {e e'} he he' hne => ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hwf e he
    obtain ⟨g₁, g₂, g₃⟩ := hg e he
    exact (GraphColoring.Verification.single_iff _ _ _).2 ⟨h₁, h₂, g₁, g₂, h₃, g₃⟩
  · refine (GraphColoring.Verification.pairOk_iff _ _).2
      ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hwf e he).2.2.2 ?_, fun h => ?_, fun h => ?_,
        fun h => ?_, fun h => ?_⟩
    · have : (e.2, e.1) = e' := Prod.ext h.2 h.1
      rw [this]
      exact he'
    all_goals simp only at h ⊢; rw [h]

/-- The image of a number `v` under a map `f` from the source vertices to the target vertices:
`f v` when `v` is a source vertex, and `0` otherwise. -/
private def imageOf (i : GraphHomomorphismInstance) (f : Fin i.1 → Fin i.2.2.1) (v : ℕ) : ℕ :=
  if h : v < i.1 then f ⟨v, h⟩ else 0

/-- The certificate of a map `f` from the source vertices to the target vertices: for each pair
`(u, v)` of `E`, the pair of the images of `u` and `v`. -/
private def certificateOf (i : GraphHomomorphismInstance) (f : Fin i.1 → Fin i.2.2.1) :
    List (ℕ × ℕ) :=
  i.2.1.map fun e => (imageOf i f e.1, imageOf i f e.2)

/-- **Completeness.** A well-formed instance with a homomorphism `f` passes the certificate of
`f`. -/
private theorem check_complete {i : GraphHomomorphismInstance} (hw : WellFormed i)
    {f : Fin i.1 → Fin i.2.2.1}
    (hf : ∀ e ∈ i.2.1, ∀ (h1 : e.1 < i.1) (h2 : e.2 < i.1),
      (GraphTarget i).Adj (f ⟨e.1, h1⟩) (f ⟨e.2, h2⟩)) :
    check i (certificateOf i f) = true := by
  obtain ⟨n, E, m, F⟩ := i
  obtain ⟨hEnd, hEw, hFnd, hFw⟩ := hw
  have hnm : n = 0 ∨ m ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl h
    · exact Or.inr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt (f ⟨0, h⟩).isLt))
  have hlt : ∀ v, v < n → imageOf (n, E, m, F) f v < m := fun v hv => by
    simp only [imageOf, hv, ↓reduceDIte]
    exact (f ⟨v, hv⟩).isLt
  have hadj : ∀ e ∈ E, imageOf (n, E, m, F) f e.1 ≠ imageOf (n, E, m, F) f e.2 ∧
      ((imageOf (n, E, m, F) f e.1, imageOf (n, E, m, F) f e.2) ∈ F ∨
        (imageOf (n, E, m, F) f e.2, imageOf (n, E, m, F) f e.1) ∈ F) := by
    intro e he
    obtain ⟨h1, h2, -, -⟩ := hEw e he
    have := hf e he h1 h2
    rw [GraphTarget, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at this
    simp only [imageOf, h1, h2, ↓reduceDIte]
    exact ⟨fun h => this.1 (Fin.ext h), this.2⟩
  have hF : GraphColoring.Verification.ok m m F F = true := by
    have h := ok_map (n := m) (K := m) (es := F) ⟨hFnd, hFw⟩ (eq_or_ne m 0) id fun e he =>
      ⟨(hFw e he).1, (hFw e he).2.1, (hFw e he).2.2.1⟩
    simpa using h
  simp only [check, certificateOf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨⟨ok_map ⟨hEnd, hEw⟩ hnm _ fun e he => ⟨hlt _ (hEw e he).1, hlt _ (hEw e he).2.1,
    (hadj e he).1⟩, hF⟩, fun e he => ?_⟩
  rcases (hadj e he).2 with h | h
  · exact ⟨_, h, Or.inl rfl⟩
  · exact ⟨_, h, Or.inr rfl⟩

/-! ### The check on raw bit strings -/

/-- On a raw instance `delimit N ++ (delimit E ++ (delimit M ++ F))`, the raw GRAPH COLORING
instance `delimit N ++ (delimit E ++ M)`.

Adapted from the private def `reduce` of `MatchingWithConflictPairsMemNP`, which takes `N` for the
last field. -/
private def sourceRaw (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++
    (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame (afterFrame x)))

/-- On a raw instance `delimit N ++ (delimit E ++ (delimit M ++ F))`, the raw GRAPH COLORING
instance `delimit M ++ (delimit F ++ M)`.

Adapted, like `sourceRaw`, from the private def `reduce` of `MatchingWithConflictPairsMemNP`. -/
private def targetRaw (x : List Bool) : List Bool :=
  delimit (firstFrame (afterFrame (afterFrame x))) ++
    (delimit (afterFrame (afterFrame (afterFrame x))) ++ firstFrame (afterFrame (afterFrame x)))

/-- A raw pair `e` equal, by decoded values, to the raw pair `c` or to its reverse. -/
private def adjRaw (c e : List Bool) : Bool :=
  pairEqRaw c e || pairEqRaw (delimit (afterFrame c) ++ firstFrame c) e

/-- The check on a raw instance `x = delimit N ++ (delimit E ++ (delimit M ++ F))` and a raw
certificate `w`: the GRAPH COLORING check accepts `sourceRaw x` with `w` and `targetRaw x` with
`F`, and every pair of `w` is, by decoded values, a pair of `F` or the reverse of one. -/
private def checkRaw (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (sourceRaw x) w &&
    GraphColoring.Verification.gcCheck (targetRaw x) (afterFrame (afterFrame (afterFrame x))) &&
    allF (fun T c => anyF adjRaw c T) (afterFrame (afterFrame (afterFrame x))) w

/-- **The verifier.** The instance decodes and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GraphHomomorphismInstance) q.1).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

/-- On decoded pairs `v` and `u`, `adjRaw` asks that `u` is `v` or its reverse. -/
private theorem adjRaw_eq {c e : List Bool} {v u : ℕ × ℕ} (hc : bitDecode c = some v)
    (he : bitDecode e = some u) : adjRaw c e = decide (u = v ∨ u = (v.2, v.1)) := by
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨hc₁, hc₂⟩ := decode_pair_fields hc
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  have ec₁ : decodeNat (firstFrame c) = v₁ := Option.some.inj hc₁
  have ec₂ : decodeNat (afterFrame c) = v₂ := Option.some.inj hc₂
  have ee₁ : decodeNat (firstFrame e) = u₁ := Option.some.inj he₁
  have ee₂ : decodeNat (afterFrame e) = u₂ := Option.some.inj he₂
  simp only [adjRaw, pairEqRaw, firstFrame_delimit, afterFrame_delimit, ec₁, ec₂, ee₁, ee₂,
    Prod.mk.injEq]
  by_cases h₁ : u₁ = v₁ <;> by_cases h₂ : u₂ = v₂ <;> by_cases h₃ : u₁ = v₂ <;>
    by_cases h₄ : u₂ = v₁ <;> simp [h₁, h₂, h₃, h₄]

/-- On a decoded instance and a decoded certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : GraphHomomorphismInstance}
    {C : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨n, E, m, F⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hM, hF⟩ := decode_pair_fields hx₂
  have hs : bitDecode (α := GraphColoring.GraphColoringInstance) (sourceRaw x) =
      some (n, E, m) := by
    simp only [sourceRaw, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hE, hM, Option.map_some]
  have ht : bitDecode (α := GraphColoring.GraphColoringInstance) (targetRaw x) =
      some (m, F, m) := by
    simp only [targetRaw, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hM, hF, Option.map_some]
  have hall : allF (fun T c => anyF adjRaw c T) (afterFrame (afterFrame (afterFrame x))) w =
      C.all fun c => F.any fun e => decide (e = c ∨ e = (c.2, c.1)) :=
    allF_decode hw fun _ _ hc => anyF_decode hF fun _ _ he => adjRaw_eq hc he
  simp only [checkRaw, check, GraphColoring.Verification.gcCheck, hs, ht, hw, hF, hall]

/-- A certificate that does not decode as a list of pairs of numbers fails the raw check. -/
private theorem checkRaw_of_decode_none {w : List Bool}
    (hw : bitDecode (α := List (ℕ × ℕ)) w = none) (x : List Bool) : checkRaw x w = false := by
  unfold checkRaw GraphColoring.Verification.gcCheck
  rw [hw]
  cases bitDecode (α := GraphColoring.GraphColoringInstance) (sourceRaw x) with
  | none => rfl
  | some a => rfl

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- As in `ConjunctiveBooleanQueryMemNP.polyCheckRaw`.
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hRev : IsPolyTime fun s =>
      pairEqRaw (delimit (afterFrame (firstFrame s)) ++ firstFrame (firstFrame s))
        (afterFrame s) := by
    have h := (polyPack (polyPack (hF.comp hA) (hF.comp hF)) hA).comp hPair
    simpa [Function.comp_def] using h
  have hAdj : IsPolyTime fun s => adjRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or hPair hRev
  have hT := (hX.comp hA).comp hA
  have hTF := hT.comp hA
  have hsrc : IsPolyTime fun s => sourceRaw (X s) :=
    polyPack (hX.comp hF) (polyPack ((hX.comp hA).comp hF) (hT.comp hF))
  have htgt : IsPolyTime fun s => targetRaw (X s) :=
    polyPack (hT.comp hF) (polyPack hTF (hT.comp hF))
  have hgc₁ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hsrc hW).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hgc₂ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair htgt hTF).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hhom := polyAllF (P := fun T c => anyF adjRaw c T) (polyAnyF hAdj hA hF) hTF hW
  exact combine Bool.and (combine Bool.and hgc₁ hgc₂) hhom

private theorem polyVerify : IsPolyTime verify :=
  isPolyTime_verify (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
    polyCheckRaw

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance, the certificate of a map from
the source vertices to the target vertices has at most `9 (|x| + 1)²` bits.

The proof follows the private theorem `length_certificateOf_le_of_decode` of
`ConjunctiveBooleanQueryMemNP`. -/
private theorem length_certificateOf_le {x : List Bool} {i : GraphHomomorphismInstance}
    (hx : bitDecode x = some i) (f : Fin i.1 → Fin i.2.2.1) :
    (bitEncode (certificateOf i f)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, m, F⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, r₂, rfl, hEp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Mp, Fp, rfl, hMp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have hsm : m.size ≤ Mp.length + 1 := by
    have := size_decodeNat_le Mp
    rwa [(Option.some.inj hMp : decodeNat Mp = m)] at this
  have hlen : E.length ≤ Ep.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hval : ∀ v, (imageOf (n, E, m, F) f v).size ≤ m.size := by
    intro v
    unfold imageOf
    split
    · exact Nat.size_le_size (f _).isLt.le
    · simp
  have hterm : ∀ t ∈ (certificateOf (n, E, m, F) f).map
      (fun p => 4 * p.1.size + 2 * p.2.size + 3), t ≤ 6 * m.size + 3 := by
    simp only [certificateOf, List.map_map, List.mem_map, Function.comp_apply]
    rintro _ ⟨e, -, rfl⟩
    have := hval e.1
    have := hval e.2
    omega
  have hsum := List.sum_le_length_nsmul _ _ hterm
  have hcl : (certificateOf (n, E, m, F) f).length = E.length := List.length_map _
  rw [List.length_map, hcl, smul_eq_mul] at hsum
  rw [GraphColoring.Verification.encoded_pairs_length]
  simp only [List.length_append, length_delimit]
  have h₁ : E.length * (6 * m.size + 3) ≤ Ep.length * (6 * (Mp.length + 1) + 3) :=
    Nat.mul_le_mul hlen (by omega)
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + (2 * Mp.length + 1 + Fp.length))
  have h₂ : Ep.length * (6 * (Mp.length + 1) + 3) ≤ X * (9 * (X + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **GRAPH HOMOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphHomomorphism_mem_NP :
    graphHomomorphismDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphHomomorphismInstance) x with
  | none =>
    simp [graphHomomorphismDec, hx, verify]
  | some i =>
    simp only [graphHomomorphismDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, f, hf⟩
      refine ⟨bitEncode (certificateOf i f), ?_, ?_⟩
      · simpa using length_certificateOf_le hx f
      · simp only [verify, hx, Option.isSome_some, Bool.true_and]
        rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hf
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and] at hv
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [checkRaw_of_decode_none hw] at hv
      | some C =>
        rw [checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism
