/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatFrames
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# Hamiltonian path on cubic planar graphs belongs to NP

The certificate lists the vertices of the path and two ranks for each vertex. The path doubles
as the list of all vertices for the fixed-degree check of `HamiltonianCircuitRegularMemNP` and
the four nested loops checking `SimpleGraph.VisibleOrder`. The ranks are indexed by vertex
number, not path position. All three lists can be short because every vertex is incident with
an explicitly listed edge. The verifier never enumerates the potentially large binary range.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicPlanar

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

@[expose] public section

open Classical in
/-- Well-formedness of an instance: a well-formed HAMILTONIAN PATH instance whose graph is
cubic (every vertex has degree exactly `3`) and planar. -/
def CubicPlanarWellFormed (i : HamiltonianPathUndirectedInstance) : Prop :=
  WellFormed i ∧ (Graph i).IsRegularOfDegree 3 ∧ (Graph i).IsPlanar

open Classical in
/-- HAMILTONIAN PATH on cubic planar graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianPathCubicPlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathUndirectedInstance) x with
  | some i => decide (CubicPlanarWellFormed i ∧ HamiltonianPathUndirectedFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open HamiltonianCircuitRegular hiding WellFormed

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

/-! ### Four nested loops over an explicit list -/

private def loop (Q : Bits → Bits → Bool) (w t : Bits) : Bool :=
  allF (fun r a => Q (firstFrame r) (delimit a ++ afterFrame r)) (delimit w ++ t) w

private lemma polyLoop {Q : Bits → Bits → Bool}
    (hQ : IsPolyTime fun s => Q (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => loop Q (firstFrame s) (afterFrame s) := by
  have h := polyPack (polyFirstFrame.comp polyFirstFrame)
    (polyPack polyAfterFrame (polyFirstFrame.comp polyAfterFrame))
  exact polyAllF (P := fun r a => Q (firstFrame r) (delimit a ++ afterFrame r))
    (by simpa [Function.comp_def] using h.comp hQ) (polyPack polyFirstFrame polyAfterFrame)
    polyFirstFrame

private lemma loop_iff {Q : Bits → Bits → Bool} {w t : Bits} {l : List ℕ} {P : ℕ → Prop}
    (hw : bitDecode w = some l)
    (h : ∀ a, Q w (delimit a ++ t) = true ↔ P (decodeNat a)) :
    loop Q w t = true ↔ ∀ a ∈ l, P a := by
  classical
  unfold loop
  rw [allF_decode (Q := fun a => decide (P a)) hw]
  · simp
  · intro u a hu
    rw [Bool.eq_iff_iff, decide_eq_true_iff, firstFrame_delimit, afterFrame_delimit, h,
      Option.some.inj hu]

-- Rank tables are total: a failed lookup has value zero. Even a malformed table must give
-- injective ranks and pass every comparison to witness a drawing.
private def quad (E X Y a b c d : Bits) : Bool :=
  let x u := frameAt u X
  let y u := frameAt u Y
  (sameNat a b || (!sameNat (x a) (x b) && !sameNat (y a) (y b))) &&
    !(linkedRaw E a b && linkedRaw E c d &&
      decide (decodeNat (x a) < decodeNat (x c)) && decide (decodeNat (x c) < decodeNat (x b)) &&
      (decide (decodeNat (y c) < decodeNat (y a)) || decide (decodeNat (y c) < decodeNat (y b))) &&
      decide (decodeNat (y a) < decodeNat (y d)) && decide (decodeNat (y b) < decodeNat (y d)))

-- Each iteration pushes the current entry onto the front of the context. From innermost
-- to outermost, the frames are therefore `d, c, b, a, E, X`, followed by the raw table `Y`.
private def inner (_ t : Bits) : Bool :=
  let u := afterFrame t
  let v := afterFrame u
  let z := afterFrame v
  let r := afterFrame z
  quad (firstFrame r) (firstFrame (afterFrame r)) (afterFrame (afterFrame r))
    (firstFrame z) (firstFrame v) (firstFrame u) (firstFrame t)

private def drawing (E V X Y : Bits) : Bool :=
  loop (loop (loop (loop inner))) V (delimit E ++ (delimit X ++ Y))

private lemma polyDrawing {E V X Y : Bits → Bits} (hE : IsPolyTime E) (hV : IsPolyTime V)
    (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => drawing (E s) (V s) (X s) (Y s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hu := A.comp A
  have hv := hu.comp A
  have hz := hv.comp A
  have hr := hz.comp A
  have he := hr.comp F
  have hx := (hr.comp A).comp F
  have hy := (hr.comp A).comp A
  have ha := hz.comp F
  have hb := hv.comp F
  have hc := hu.comp F
  have hd := A.comp F
  have hinj := combine Bool.or (polyNatEq ha hb) (combine Bool.and
    (polyNotB (polyNatEq (polyFrameAt ha hx) (polyFrameAt hb hx)))
    (polyNotB (polyNatEq (polyFrameAt ha hy) (polyFrameAt hb hy))))
  have hedges := combine Bool.and (polyLinked he ha hb) (polyLinked he hc hd)
  have hspan := combine Bool.and (combine Bool.and hedges
    (polyNatLt (polyFrameAt ha hx) (polyFrameAt hc hx)))
    (polyNatLt (polyFrameAt hc hx) (polyFrameAt hb hx))
  have hlow := combine Bool.or (polyNatLt (polyFrameAt hc hy) (polyFrameAt ha hy))
    (polyNatLt (polyFrameAt hc hy) (polyFrameAt hb hy))
  have hinner : IsPolyTime fun s => inner (firstFrame s) (afterFrame s) :=
    combine Bool.and hinj (polyNotB (combine Bool.and (combine Bool.and
      (combine Bool.and hspan hlow) (polyNatLt (polyFrameAt ha hy) (polyFrameAt hd hy)))
      (polyNatLt (polyFrameAt hb hy) (polyFrameAt hd hy))))
  have h := polyLoop (polyLoop (polyLoop (polyLoop hinner)))
  simpa [Function.comp_def, drawing] using (polyPack hV (polyPack hE (polyPack hX hY))).comp h

private def valid (es : Edges) (X Y : Bits) (a b c d : ℕ) : Prop :=
  (a = b ∨ (rankAt X a ≠ rankAt X b ∧ rankAt Y a ≠ rankAt Y b)) ∧
    (linked es a b → linked es c d → rankAt X a < rankAt X c → rankAt X c < rankAt X b →
      rankAt Y c < max (rankAt Y a) (rankAt Y b) → rankAt Y d ≤ max (rankAt Y a) (rankAt Y b))

private lemma loop_spec {E V : Bits} {es : Edges} {l : List ℕ}
    (hE : bitDecode E = some es) (hV : bitDecode V = some l) (X Y : Bits) :
    drawing E V X Y = true ↔
      ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ d ∈ l, valid es X Y a b c d := by
  unfold drawing
  refine loop_iff hV fun a => loop_iff hV fun b => loop_iff hV fun c => loop_iff hV fun d => ?_
  simp only [inner, quad, firstFrame_delimit, afterFrame_delimit, linkedRaw_eq hE,
    sameNat, readRank, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq, valid, lt_max_iff, ← not_lt, max_lt_iff, not_and, and_imp]

private lemma drawing_iff {i : HamiltonianPathUndirectedInstance} {E V : Bits} {l : List ℕ}
    (hE : bitDecode E = some i.2) (hV : bitDecode V = some l) (X Y : Bits)
    (hb : ∀ a ∈ l, a < i.1) (hall : ∀ u : Fin i.1, u.val ∈ l) :
    drawing E V X Y = true ↔
      (Graph i).VisibleOrder (fun u => rankAt X u) (fun u => rankAt Y u) := by
  rw [loop_spec hE hV]
  have fin (a b : Fin i.1) : linked i.2 a b = true ↔ (Graph i).Adj a b := linked_iff (i := i) a b
  constructor
  · intro hv
    have inj (a b : Fin i.1) := (hv _ (hall a) _ (hall b) _ (hall a) _ (hall b)).1
    refine ⟨fun a b he => Fin.ext ((inj a b).resolve_right fun hn => hn.1 he),
      fun a b he => Fin.ext ((inj a b).resolve_right fun hn => hn.2 he), ?_⟩
    intro a b c d hab hcd
    exact (hv _ (hall a) _ (hall b) _ (hall c) _ (hall d)).2
      ((fin a b).mpr hab) ((fin c d).mpr hcd)
  · rintro ⟨hx, hy, hv⟩ a ha b hb' c hc d hd
    let A : Fin i.1 := ⟨a, hb a ha⟩
    let B : Fin i.1 := ⟨b, hb b hb'⟩
    let C : Fin i.1 := ⟨c, hb c hc⟩
    let D : Fin i.1 := ⟨d, hb d hd⟩
    suffices hs : valid i.2 X Y A.val B.val C.val D.val from hs
    refine ⟨or_iff_not_imp_left.mpr fun hn => ?_, fun hab hcd =>
      @hv A B C D ((fin A B).mp hab) ((fin C D).mp hcd)⟩
    have hne : A ≠ B := fun e => hn (congrArg Fin.val e)
    exact ⟨hx.ne hne, hy.ne hne⟩

/-! ### The path and graph checks -/

-- Put the out-of-range vertex `n` at both ends so the two streams have equal length.
private def step (x a b : Bits) : Bool :=
  sameNat a (firstFrame x) || sameNat b (firstFrame x) || linkedRaw (afterFrame x) a b

private def chain (x w : Bits) : Bool :=
  let n := delimit (firstFrame x)
  all2 step x (n ++ w) (w ++ n)

private lemma chain_iff {i : HamiltonianPathUndirectedInstance} {x w : Bits} {l : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) (hb : ∀ a ∈ l, a < i.1) :
    chain x w = true ↔ l.IsChain (fun a b => linked i.2 a b = true) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  let n := firstFrame x
  have ends : bitDecode (delimit n ++ w) = some (i.1 :: l) ∧
      bitDecode (w ++ delimit n) = some (l ++ [i.1]) := by
    simpa only [n, Option.some.inj hn] using decode_nat_ends hw (firstFrame x)
  let Q (a b : ℕ) := decide (a = i.1) || decide (b = i.1) || linked i.2 a b
  have hs : chain x w = true ↔ (i.1 :: l ++ [i.1]).IsChain (fun a b => Q a b = true) := by
    rw [chain, all2_decode (Q := Q) ends.1 ends.2 (fun a b u v ha hb => by
      simp only [step, sameNat, Q, linkedRaw_eq he, Option.some.inj ha, Option.some.inj hb,
        Option.some.inj hn]), List.isChain_cons_append_singleton_iff_forall₂,
      List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
    exact and_congr_right fun _ => ⟨fun h _ _ hmem => h _ hmem, fun h ⟨_, _⟩ hmem => h hmem⟩
  rw [hs, List.isChain_append, List.isChain_cons]
  have hc : l.IsChain (fun a b => Q a b = true) ↔ l.IsChain (fun a b => linked i.2 a b = true) := by
    rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
    apply forall_congr' fun j => forall_congr' fun hj => ?_
    simp [Q, (hb _ (List.getElem_mem (l := l) (Nat.lt_of_succ_lt hj))).ne,
      (hb _ (List.getElem_mem (l := l) hj)).ne]
  rw [hc]
  simp [Q]

private def enumeration (i : HamiltonianPathUndirectedInstance) (l : List ℕ) : Prop :=
  l.Nodup ∧ l.length = i.1 ∧ ∀ a ∈ l, a < i.1

private def checkRaw (x w X Y : Bits) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame x)) && checkRegular 3 x w &&
    chain x w && drawing (afterFrame x) w X Y

private def verify (q : Bits × Bits) : Bool :=
  let w := firstFrame q.2
  let z := afterFrame q.2
  (bitDecode (α := HamiltonianPathUndirectedInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) w).isSome && checkRaw q.1 w (firstFrame z) (afterFrame z)

open Classical in
private lemma check_iff {i : HamiltonianPathUndirectedInstance} {x w : Bits} {l : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) (X Y : Bits) :
    checkRaw x w X Y = true ↔ WellFormed i ∧ enumeration i l ∧
      l.IsChain (fun a b => linked i.2 a b = true) ∧ (Graph i).IsRegularOfDegree 3 ∧
      (Graph i).VisibleOrder (fun u => rankAt X u) (fun u => rankAt Y u) := by
  classical
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  simp only [checkRaw, Bool.and_eq_true, decide_eq_true_eq, show decodeNat [] = 0 from rfl,
    Option.some.inj hN, checkRegular_iff hx hw]
  constructor
  · rintro ⟨⟨⟨hn, he, hp, hd, hl, hb, hr⟩, hc⟩, h⟩
    exact ⟨⟨hn, he, hp⟩, ⟨hd, hl, hb⟩, (chain_iff hx hw hb).mp hc, hr,
      (drawing_iff (i := i) hE hw X Y hb (covers_vertices hd hl hb)).mp h⟩
  · rintro ⟨⟨hn, he, hp⟩, ⟨hd, hl, hb⟩, hc, hr, h⟩
    exact ⟨⟨⟨hn, he, hp, hd, hl, hb, hr⟩, (chain_iff hx hw hb).mpr hc⟩,
      (drawing_iff (i := i) hE hw X Y hb (covers_vertices hd hl hb)).mpr h⟩

/-! ### Polynomial time on all raw inputs -/

private lemma polyCheck {x w X Y : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w)
    (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => checkRaw (x s) (w s) (X s) (Y s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hN := hx.comp F
  have hE := hx.comp A
  have hg := combine Bool.and (polyNatLt (polyConst []) hN) (polyCheckRegular 3 hx hw)
  have hc := polyAll2 (P := step) (combine Bool.or (combine Bool.or
    (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp F)))
    (polyLinked (F.comp A) (A.comp F) (A.comp A))) hx (polyPack hN hw)
    (polyAppend hw (hN.comp polyDelimit))
  exact combine Bool.and (combine Bool.and hg hc) (polyDrawing hE hw hX hY)

private lemma polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have hV := hw.comp polyFirstFrame
  have hz := hw.comp polyAfterFrame
  have hI : PolyDecodable HamiltonianPathUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hdec := combine Bool.and (hI _ hx) (polyDecodable_list polyDecodable_nat _ hV)
  refine polyFromRaw (combine Bool.and hdec (polyCheck hx hV (hz.comp polyFirstFrame)
    (hz.comp polyAfterFrame))) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Correctness and length of the certificate -/

private lemma sound {x w : Bits} {i : HamiltonianPathUndirectedInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    CubicPlanarWellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  classical
  cases hw : bitDecode (α := List ℕ) (firstFrame w) with
  | none => simp [verify, hw] at hv
  | some l =>
    simp only [verify, Bool.and_eq_true] at hv
    obtain ⟨hf, ⟨hd, hl, hb⟩, hc, hr, hp⟩ := (check_iff hx hw _ _).mp hv.2
    let L : List (Fin i.1) := l.pmap (fun a h => ⟨a, h⟩) hb
    have he : L.map Fin.val = l := by unfold L; rw [List.map_pmap]; simp
    refine ⟨⟨hf, hr, hp.planar⟩, L, List.Nodup.of_map Fin.val (by rwa [he]),
      by rw [← List.length_map (f := Fin.val), he, hl], ?_, ?_⟩
    · intro v
      have hall := covers_vertices hd hl hb v
      rw [← he] at hall
      obtain ⟨u, hu, huv⟩ := List.mem_map.mp hall
      exact Fin.ext huv ▸ hu
    · refine (List.isChain_iff_getElem (R := (Graph i).Adj) (l := L)).mp ?_
      apply List.isChain_of_isChain_map (S := fun a b => linked i.2 a b = true)
        Fin.val (fun a b => (linked_iff (i := i) a b).mp)
      rwa [he]

private def witness {n : ℕ} (l : List (Fin n)) (X Y : Fin n → ℕ) : Bits :=
  delimit (bitEncode (l.map Fin.val)) ++
    (delimit (bitEncode (List.ofFn X)) ++ bitEncode (List.ofFn Y))

open Classical in
private lemma short {i : HamiltonianPathUndirectedInstance} {x : Bits}
    (hx : bitDecode x = some i) (hr : (Graph i).IsRegularOfDegree 3)
    {l : List (Fin i.1)} (hl : l.length = i.1) {X Y : Fin i.1 → ℕ}
    (h : ∀ a, X a ≤ i.1 ∧ Y a ≤ i.1) :
    (witness l X Y).length ≤ 60 * (x.length + 1) ^ 2 := by
  have hn := vertexCount_le (k := 3) (by decide) hx hr
  have bound (L : List ℕ) (hL : L.length = i.1) (hB : ∀ a ∈ L, a ≤ i.1) :
      (bitEncode L).length ≤ (i.1 + 1) * (2 * (i.1 + 1) + 1) :=
    bounded_nat_list_encode_length_le L (i.1 + 1) (by omega)
      (fun a ha => Nat.lt_succ_iff.mpr (hB a ha))
  have b₁ := bound (l.map Fin.val) (by rwa [List.length_map]) (by
    intro a ha; obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha; exact u.isLt.le)
  have b₂ := bound (List.ofFn X) (by simp) (by
    intro a ha; obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha; exact (h u).1)
  have b₃ := bound (List.ofFn Y) (by simp) (by
    intro a ha; obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha; exact (h u).2)
  have hmul := Nat.mul_le_mul (show i.1 + 1 ≤ 2 * x.length + 1 by omega)
    (show 2 * (i.1 + 1) + 1 ≤ 4 * x.length + 3 by omega)
  simp only [witness, List.length_append, length_delimit]
  nlinarith

private lemma complete {i : HamiltonianPathUndirectedInstance} {x : Bits}
    (hx : bitDecode x = some i) (hf : CubicPlanarWellFormed i)
    (hp : HamiltonianPathUndirectedFeasible i) :
    ∃ w : Bits, w.length ≤ 60 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  classical
  obtain ⟨hw, hr, hG⟩ := hf
  obtain ⟨X, Y, ho, hb⟩ := SimpleGraph.VisibleOrder.of_planar hr hG
  rw [Fintype.card_fin] at hb
  obtain ⟨l, hd, hl, -, hc⟩ := hp
  refine ⟨witness l X Y, short hx hr hl hb, ?_⟩
  simp only [verify, witness, firstFrame_delimit, afterFrame_delimit, hx, bitDecode_bitEncode,
    Option.isSome_some, Bool.true_and]
  apply (check_iff hx (bitDecode_bitEncode (l.map Fin.val)) _ _).mpr
  refine ⟨hw, ⟨hd.map Fin.val_injective, by rwa [List.length_map], ?_⟩, ?_, hr, ?_⟩
  · intro a ha
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    exact u.isLt
  · exact List.isChain_map_of_isChain Fin.val (fun a b => (linked_iff (i := i) a b).mpr)
      (List.isChain_iff_getElem.mpr hc)
  · simpa only [rank_ofFn] using ho

/-- **HAMILTONIAN PATH on cubic planar graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianPathCubicPlanar_mem_NP :
    hamiltonianPathCubicPlanarDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [hamiltonianPathCubicPlanarDec, hx, verify]
  | some i =>
    simp only [hamiltonianPathCubicPlanarDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, hp⟩
      simpa using complete hx hf hp
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicPlanar
