/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ACHROMATIC NUMBER belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT5] ACHROMATIC NUMBER.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ACHROMATIC NUMBER belongs to NP

This module proves `achromaticNumber_mem_NP`.

A certificate for an instance `(n, E, K)` is a triple `(cs, q, C)`. The list `cs` is a
certificate of GRAPH COLORING for the instance `(n, E, q)`, checked by
`GraphColoring.Verification.gcCheck`: it lists the colors of the two endpoints of every edge, and
the check makes sure that the edge list is well formed and that these colors come from one proper
coloring with colors below `q`, the vertices on no edge getting color `0`. The list `C` lists the
colors `0, …, q - 1`; the verifier checks that it is strictly increasing, bounded by `q` and of
length `q`, so that it lists every color below `q`. It also checks that `K ≤ q`, that `q = 0`
when `n = 0`, and that every two distinct entries of `C` are the colors of the endpoints of some
edge. The checks run on the raw input with the polynomial-time loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`. Vertex numbers are only compared, never
unrolled, so the certificate stays short when `n` is large; the number of colors `q` is at most
`2 |E| + 1` for a yes-instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumber

/-- **Instances of ACHROMATIC NUMBER.** An instance of ACHROMATIC NUMBER is a triple $(n, E, K)$
of a natural number $n$ (the number of vertices), a finite list $E$ of ordered pairs of natural
numbers (the edges) and a natural number $K$ (the bound). -/
abbrev AchromaticNumberInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- **Well-formed ACHROMATIC NUMBER instances.** An instance $(n, E, K)$ of ACHROMATIC NUMBER is
well-formed when the list $E$ has no repeated entries and every pair $(u, v)$ in $E$ satisfies
$u < n$, $v < n$, $u \ne v$ and $(v, u) \notin E$. -/
def WellFormed (i : AchromaticNumberInstance) : Prop :=
  i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1

/-- **Feasible ACHROMATIC NUMBER instances.** An instance $(n, E, K)$ of ACHROMATIC NUMBER is
feasible when there are a natural number $q \ge K$ and a list $c = (c_0, \dots, c_{n-1})$ of $n$
natural numbers, with $c_u$ read as $0$ for $u \ge n$, such that $c_v < q$ for every $v < n$, every
$a < q$ equals $c_v$ for some $v < n$, $c_u \ne c_v$ for every pair $(u, v)$ in $E$, and for all
distinct $a, b < q$ some pair $(u, v)$ in $E$ has $(c_u, c_v) = (a, b)$ or
$(c_u, c_v) = (b, a)$. -/
def AchromaticNumberFeasible
    (i : AchromaticNumberInstance) : Prop :=
  ∃ q : ℕ, i.2.2 ≤ q ∧
    ∃ coloring : List ℕ, coloring.length = i.1 ∧ (∀ v < i.1, coloring.getD v 0 < q) ∧
    (∀ c < q, ∃ v < i.1, coloring.getD v 0 = c) ∧
    (∀ e ∈ i.2.1, coloring.getD e.1 0 ≠ coloring.getD e.2 0) ∧
    ∀ a < q, ∀ b < q, a ≠ b → ∃ e ∈ i.2.1,
      (coloring.getD e.1 0 = a ∧ coloring.getD e.2 0 = b) ∨
      (coloring.getD e.1 0 = b ∧ coloring.getD e.2 0 = a)

open Classical in
/-- **ACHROMATIC NUMBER as a decision problem.** The ACHROMATIC NUMBER decision problem accepts a
bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding of instances
$(n, E, K)$, to an instance of ACHROMATIC NUMBER that is well-formed and feasible; it rejects
every bitstring that does not decode to an instance. -/
noncomputable def achromaticNumberDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := AchromaticNumberInstance) x with
  | some i => decide (WellFormed i ∧ AchromaticNumberFeasible i)
  | none => false

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding (decoded_pair_parts decoded_fst_list_length_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode
  polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification (recs colorOf single single_iff ok)

/-! ### The check on decoded data -/

-- The certificate: a GRAPH COLORING certificate, the number of colors and the list of colors.
private abbrev Cert := List (ℕ × ℕ) × ℕ × List ℕ

-- The pair `p` is the pair `e` in one of its two orders.
private def hitN (e p : ℕ × ℕ) : Bool :=
  (decide (e.1 = p.1) && decide (e.2 = p.2)) || (decide (e.1 = p.2) && decide (e.2 = p.1))

private def checkD (n K q : ℕ) (cs : List (ℕ × ℕ)) (C : List ℕ) : Bool :=
  !decide (q < K) && (decide (0 < n) || !decide (0 < q)) && decide (C.length = q) &&
    (!decide (0 < q) || (decide (C.length = (C.tail ++ [q]).length) &&
      (C.zip (C.tail ++ [q])).all fun p => decide (p.1 < p.2))) &&
    C.all fun a => C.all fun b => decide (a = b) || cs.any (hitN (a, b))

/-! ### The check on raw bit strings -/

private def natEqR (p q : List Bool) : Bool := decide (decodeNat p = decodeNat q)

private def natLtR (p q : List Bool) : Bool := decide (decodeNat p < decodeNat q)

-- The raw pairs `c` and `e` are equal up to order.
private def hitR (c e : List Bool) : Bool :=
  (natEqR (firstFrame c) (firstFrame e) && natEqR (afterFrame c) (afterFrame e)) ||
    (natEqR (firstFrame c) (afterFrame e) && natEqR (afterFrame c) (firstFrame e))

private def ltP (_c x y : List Bool) : Bool := natLtR x y

-- Read on `delimit cs ++ a`: the color `b` is `a`, or `(a, b)` is a color pair of `cs`.
private def innerR (ctx b : List Bool) : Bool :=
  natEqR (afterFrame ctx) b || anyF hitR (delimit (afterFrame ctx) ++ b) (firstFrame ctx)

-- Read on `delimit cs ++ C`: the color `a` meets every color of `C`.
private def outerR (ctx a : List Bool) : Bool :=
  allF innerR (delimit (firstFrame ctx) ++ a) (afterFrame ctx)

private def pairR (cs C : List Bool) : Bool := allF outerR (delimit cs ++ C) C

private def checkR (x w : List Bool) : Bool :=
  !natLtR (firstFrame (afterFrame w)) (afterFrame (afterFrame x)) &&
    (natLtR [] (firstFrame x) || !natLtR [] (firstFrame (afterFrame w))) &&
    frameCountEq (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    (!natLtR [] (firstFrame (afterFrame w)) ||
      all2 ltP [] (afterFrame (afterFrame w))
        (afterFrame (afterFrame (afterFrame w)) ++ delimit (firstFrame (afterFrame w)))) &&
    pairR (firstFrame w) (afterFrame (afterFrame w))

-- The raw GRAPH COLORING instance `(n, E, q)`.
private def instG (x w : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame w))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := AchromaticNumberInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    GraphColoring.Verification.gcCheck (instG q.1 q.2) (firstFrame q.2) && checkR q.1 q.2

/-! ### The verifier is polynomial-time -/

private theorem polyHit : IsPolyTime fun s => hitR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h := combine Bool.or
    (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) (hA.comp hA)))
    (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hA))
      (polyNatEq (hF.comp hA) (hA.comp hF)))
  exact h

private theorem polyCheckR {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkR (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hInner : IsPolyTime fun s => innerR (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp hA) hA)
      (polyAnyF polyHit (polyPack (hF.comp hA) hA) (hF.comp hF))
  have hOuter : IsPolyTime fun s => outerR (firstFrame s) (afterFrame s) :=
    polyAllF hInner (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hPair : IsPolyTime fun s => pairR (firstFrame s) (afterFrame s) :=
    polyAllF hOuter (polyPack hF hA) hA
  have hLt : IsPolyTime fun s => ltP (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hN := hX.comp hF
  have hK := (hX.comp hA).comp hA
  have hCs := hW.comp hF
  have hQ := (hW.comp hA).comp hF
  have hC := (hW.comp hA).comp hA
  have hD : IsPolyTime fun s => delimit (firstFrame (afterFrame (W s))) := by
    simpa using polyPack hQ (polyConst [])
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatLt hQ hK))
    (combine Bool.or (polyNatLt (polyConst []) hN) (polyNotB (polyNatLt (polyConst []) hQ))))
    (polyFrameCountEq hQ hC))
    (combine Bool.or (polyNotB (polyNatLt (polyConst []) hQ))
      (polyAll2 hLt (polyConst []) hC (polyAppend (hC.comp hA) hD))))
    (polyAllF hOuter (polyPack hCs hC) hC)
  exact h

private theorem polyGc {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime fun s => GraphColoring.Verification.gcCheck (A s) (B s) := by
  have hp : IsPolyTime fun s => ((A s, B s) : List Bool × List Bool) :=
    polyDecode (polyPack (hA.comp polyEncode) (hB.comp polyEncode))
  exact hp.comp GraphColoring.Verification.isPolyTime_gcCheck

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hinst : PolyDecodable AchromaticNumberInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Cert :=
    polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyGc (polyPack (hX.comp hF) (polyPack ((hX.comp hA).comp hF) ((hW.comp hA).comp hF)))
      (hW.comp hF))) (polyCheckR hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, instG]

/-! ### Decoding lemmas -/

private theorem eq_of_undelimit : ∀ {s p r : List Bool}, undelimit s = some (p, r) →
    s = delimit p ++ r
  | [], _, _, h => by simp [undelimit] at h
  | false :: rest, p, r, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | [true], _, _, h => by simp [undelimit] at h
  | true :: b :: input, p, r, h => by
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨⟨p', r'⟩, h', hh⟩ := h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    rw [eq_of_undelimit h']
    rfl

private theorem eq_of_blocksAux : ∀ (fuel : ℕ) {s : List Bool} {bs : List (List Bool)},
    undelimitBlocksAux fuel s = some bs → s = (bs.map delimit).flatten
  | 0, [], bs, h => by
    simp only [undelimitBlocksAux, Option.some.injEq] at h
    subst h
    rfl
  | 0, _ :: _, _, h => by simp [undelimitBlocksAux] at h
  | _ + 1, [], bs, h => by
    simp only [undelimitBlocksAux, Option.some.injEq] at h
    subst h
    rfl
  | fuel + 1, a :: s, bs, h => by
    simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨p, r⟩, hp, l, hl, rfl⟩ := h
    dsimp only at hl ⊢
    rw [eq_of_undelimit hp, eq_of_blocksAux fuel hl]
    simp

private theorem decodeNat_of {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem decodeNat_nil : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).2 rfl

private theorem decode_list_flatten {bs : List (List Bool)} {l : List ℕ}
    (h : bs.mapM (bitDecode (α := ℕ)) = some l) :
    bitDecode (α := List ℕ) (bs.map delimit).flatten = some l := by
  change (undelimitBlocks (bs.map delimit).flatten).bind (List.mapM (bitDecode (α := ℕ))) = _
  rw [undelimitBlocks_flatten_delimit]
  exact h

private theorem decode_snoc {L p : List Bool} {l : List ℕ}
    (hL : bitDecode (α := List ℕ) L = some l) :
    bitDecode (α := List ℕ) (L ++ delimit p) = some (l ++ [decodeNat p]) := by
  change (undelimitBlocks L).bind (List.mapM (bitDecode (α := ℕ))) = some l at hL
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hL
  have hL' : L = (bs.map delimit).flatten := eq_of_blocksAux L.length hb
  subst hL'
  have hp : bitDecode (α := ℕ) p = some (decodeNat p) := rfl
  have h : (bs.map delimit).flatten ++ delimit p = ((bs ++ [p]).map delimit).flatten := by simp
  rw [h]
  apply decode_list_flatten
  simp [List.mapM_append, hm, hp]

private theorem decode_after {C : List Bool} {l : List ℕ}
    (hC : bitDecode (α := List ℕ) C = some l) :
    bitDecode (α := List ℕ) (afterFrame C) = some l.tail := by
  change (undelimitBlocks C).bind (List.mapM (bitDecode (α := ℕ))) = some l at hC
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hC
  have hC' : C = (bs.map delimit).flatten := eq_of_blocksAux C.length hb
  subst hC'
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  cases hf with
  | nil => rfl
  | cons _ hrest =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    exact decode_list_flatten (List.mapM_eq_some_iff_forall₂.mpr hrest)

private theorem decode_pack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hp, hr]

/-! ### The raw check reads the decoded data -/

private theorem hitR_eq {c e : List Bool} {a b : ℕ × ℕ} (hc : bitDecode c = some a)
    (he : bitDecode e = some b) : hitR c e = hitN a b := by
  obtain ⟨h1, h2⟩ := decode_pair_fields hc
  obtain ⟨h3, h4⟩ := decode_pair_fields he
  simp only [hitR, hitN, natEqR, decodeNat_of h1, decodeNat_of h2, decodeNat_of h3,
    decodeNat_of h4]

private theorem innerR_eq {cs a b : List Bool} {csl : List (ℕ × ℕ)} {a' b' : ℕ}
    (hcs : bitDecode cs = some csl) (ha : bitDecode (α := ℕ) a = some a')
    (hb : bitDecode (α := ℕ) b = some b') :
    innerR (delimit cs ++ a) b = (decide (a' = b') || csl.any (hitN (a', b'))) := by
  simp only [innerR, firstFrame_delimit, afterFrame_delimit, natEqR, decodeNat_of ha,
    decodeNat_of hb]
  rw [anyF_decode hcs fun e e' he => hitR_eq (decode_pack ha hb) he]

private theorem outerR_eq {cs C a : List Bool} {csl : List (ℕ × ℕ)} {Cl : List ℕ} {a' : ℕ}
    (hcs : bitDecode cs = some csl) (hC : bitDecode C = some Cl)
    (ha : bitDecode (α := ℕ) a = some a') :
    outerR (delimit cs ++ C) a =
      Cl.all fun b => decide (a' = b) || csl.any (hitN (a', b)) := by
  simp only [outerR, firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hC fun b b' hb => innerR_eq hcs ha hb

private theorem checkR_eq {x w : List Bool} {n K q : ℕ} {es cs : List (ℕ × ℕ)} {C : List ℕ}
    (hx : bitDecode (α := AchromaticNumberInstance) x = some (n, es, K))
    (hw : bitDecode (α := Cert) w = some (cs, q, C)) : checkR x w = checkD n K q cs C := by
  obtain ⟨hN, hx1⟩ := decode_pair_fields hx
  obtain ⟨-, hK⟩ := decode_pair_fields hx1
  obtain ⟨hcs, hw1⟩ := decode_pair_fields hw
  obtain ⟨hq, hC⟩ := decode_pair_fields hw1
  have h2 := all2_decode (P := ltP) (Q := fun a b => decide (a < b)) (c := []) hC
    (decode_snoc (p := firstFrame (afterFrame w)) (decode_after hC))
    fun x y a b hx hy => by simp only [ltP, natLtR, decodeNat_of hx, decodeNat_of hy]
  have hp : pairR (firstFrame w) (afterFrame (afterFrame w)) =
      C.all fun a => C.all fun b => decide (a = b) || cs.any (hitN (a, b)) := by
    unfold pairR
    exact allF_decode hC fun a a' ha => outerR_eq hcs hC ha
  rw [checkR, h2, hp, frameCountEq_decode hC]
  simp only [checkD, natLtR, decodeNat_nil, decodeNat_of hN, decodeNat_of hK, decodeNat_of hq]

private theorem verify_of_decode {x w : List Bool} {n K q : ℕ} {es cs : List (ℕ × ℕ)}
    {C : List ℕ} (hx : bitDecode (α := AchromaticNumberInstance) x = some (n, es, K))
    (hw : bitDecode (α := Cert) w = some (cs, q, C)) :
    verify (x, w) = (ok n q es cs && checkD n K q cs C) := by
  obtain ⟨hN, hx1⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx1
  obtain ⟨hcs, hw1⟩ := decode_pair_fields hw
  obtain ⟨hq, -⟩ := decode_pair_fields hw1
  have hG : bitDecode (α := GraphColoring.GraphColoringInstance) (instG x w) = some (n, es, q) :=
    decode_pack hN (decode_pack hE hq)
  have hgc : GraphColoring.Verification.gcCheck (instG x w) (firstFrame w) = ok n q es cs := by
    simp only [GraphColoring.Verification.gcCheck, hG, hcs]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, hgc, checkR_eq hx hw]

private theorem verify_none {x : List Bool}
    (hx : bitDecode (α := AchromaticNumberInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_none_right {w : List Bool} (hw : bitDecode (α := Cert) w = none)
    (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### Soundness of the decoded check -/

private theorem hitN_iff (e p : ℕ × ℕ) : hitN e p = true ↔ p = e ∨ p = (e.2, e.1) := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, d⟩ := p
  simp only [hitN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private theorem sorted_of {q : ℕ} : ∀ {l : List ℕ},
    (∀ p ∈ l.zip (l.tail ++ [q]), p.1 < p.2) → l.Pairwise (· < ·) ∧ ∀ a ∈ l, a < q
  | [], _ => by simp
  | [a], h => ⟨List.pairwise_singleton _ _, by simpa using h (a, q) (by simp)⟩
  | a :: b :: l, h => by
    have h1 : a < b := h (a, b) (by simp)
    have h2 : ∀ p ∈ (b :: l).zip ((b :: l).tail ++ [q]), p.1 < p.2 := fun p hp =>
      h p (by
        simp only [List.tail_cons, List.cons_append, List.zip_cons_cons]
        exact List.mem_cons_of_mem _ hp)
    obtain ⟨hp, hlt⟩ := sorted_of h2
    have hb : ∀ c ∈ l, b < c := (List.pairwise_cons.1 hp).1
    refine ⟨List.Pairwise.cons (fun c hc => ?_) hp, fun c hc => ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h1
      · exact h1.trans (hb c hc)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h1.trans (hlt b (by simp))
      · exact hlt c hc

private theorem mem_of_sorted {q : ℕ} {l : List ℕ} (hp : l.Pairwise (· < ·))
    (hlt : ∀ a ∈ l, a < q) (hlen : l.length = q) : ∀ a < q, a ∈ l := by
  have hnd : l.Nodup := hp.imp fun h => ne_of_lt h
  have hsub : l.toFinset ⊆ Finset.range q := fun a ha =>
    Finset.mem_range.2 (hlt a (List.mem_toFinset.1 ha))
  have hcard : (Finset.range q).card ≤ l.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro a ha
  have h : a ∈ Finset.range q := Finset.mem_range.2 ha
  rw [← heq] at h
  exact List.mem_toFinset.1 h

private theorem map_recs_colors (es cs : List (ℕ × ℕ)) (h : es.length = cs.length) :
    (recs es cs).map (fun r => (r.2.2.1, r.2.2.2)) = cs := by
  induction es generalizing cs with
  | nil => cases cs with
    | nil => rfl
    | cons c cs => simp at h
  | cons e es ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simpa [recs, List.zipWith_cons_cons] using ih cs h

private theorem getD_col (f : ℕ → ℕ) {n v : ℕ} (hv : v < n) :
    ((List.range n).map f).getD v 0 = f v := by
  simp [List.getD_eq_getElem?_getD, hv]

private theorem sound {n K q : ℕ} {es cs : List (ℕ × ℕ)} {C : List ℕ}
    (hok : ok n q es cs = true) (hc : checkD n K q cs C = true) :
    WellFormed (n, es, K) ∧ AchromaticNumberFeasible (n, es, K) := by
  have hwf := (GraphColoring.Verification.sound hok).1
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨hlen, hnq⟩, hs⟩, hp⟩ := hok
  simp only [checkD, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hKq, hnq'⟩, hCl⟩, hsort⟩, hpair'⟩ := hc
  have hKq' : ¬ q < K := by simpa using hKq
  have hn' : 0 < n ∨ ¬ 0 < q := by simpa using hnq'
  have hCl' : C.length = q := of_decide_eq_true hCl
  have hpair : ∀ a ∈ C, ∀ b ∈ C, a = b ∨ ∃ p ∈ cs, hitN (a, b) p = true := fun a ha b hb =>
    (Bool.or_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 hpair' a ha) b hb)).imp
      of_decide_eq_true List.any_eq_true.1
  have hmem : ∀ a < q, a ∈ C := by
    rcases Bool.or_eq_true_iff.1 hsort with h0 | h1
    · intro a ha
      have : ¬ 0 < q := by simpa using h0
      omega
    · rw [Bool.and_eq_true] at h1
      have hz := List.all_eq_true.1 h1.2
      obtain ⟨hpw, hlt⟩ := sorted_of fun p hp => of_decide_eq_true (hz p hp)
      exact mem_of_sorted hpw hlt hCl'
  have hcolor_lt : ∀ v < n, colorOf (recs es cs) v < q := by
    intro v hv
    unfold colorOf
    cases hf : (recs es cs).find? (fun r => r.1 == v || r.2.1 == v) with
    | none =>
      dsimp only
      omega
    | some r =>
      have hr := List.mem_of_find?_eq_some hf
      obtain ⟨-, -, h1, h2, -, -⟩ := (single_iff n q r).1 (hs r hr)
      dsimp only
      split_ifs <;> assumption
  have hrec : ∀ r ∈ recs es cs, colorOf (recs es cs) r.1 = r.2.2.1 ∧
      colorOf (recs es cs) r.2.1 = r.2.2.2 := fun r hr =>
    GraphColoring.Verification.colorOf_rec hs hp hr
  have hedge : ∀ r ∈ recs es cs, (r.1, r.2.1) ∈ es := by
    intro r hr
    rw [← GraphColoring.Verification.map_recs es cs hlen]
    exact List.mem_map_of_mem (f := fun r : GraphColoring.Verification.Rec => (r.1, r.2.1)) hr
  have realize : ∀ a < q, ∀ b < q, a ≠ b → ∃ r ∈ recs es cs,
      (r.2.2.1 = a ∧ r.2.2.2 = b) ∨ (r.2.2.1 = b ∧ r.2.2.2 = a) := by
    intro a ha b hb hab
    rcases hpair a (hmem a ha) b (hmem b hb) with h | ⟨p, hpc, hh⟩
    · exact absurd h hab
    · rw [← map_recs_colors es cs hlen] at hpc
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hpc
      refine ⟨r, hr, ?_⟩
      rcases (hitN_iff _ _).1 hh with h | h
      · simp only [Prod.mk.injEq] at h
        exact Or.inl h
      · simp only [Prod.mk.injEq] at h
        exact Or.inr h
  refine ⟨⟨hwf.1, hwf.2⟩, q, (by dsimp only; omega), (List.range n).map (colorOf (recs es cs)),
    by simp, fun v hv => ?_, fun c hc => ?_, fun e he => ?_, fun a ha b hb hab => ?_⟩
  · rw [getD_col _ hv]
    exact hcolor_lt v hv
  · by_cases hq1 : q = 1
    · have hn : 0 < n := by omega
      refine ⟨0, hn, ?_⟩
      rw [getD_col _ hn]
      have := hcolor_lt 0 hn
      omega
    · have hb : (if c = 0 then 1 else 0) < q := by split_ifs <;> omega
      have hne : c ≠ (if c = 0 then 1 else 0) := by split_ifs <;> omega
      obtain ⟨r, hr, h⟩ := realize c hc _ hb hne
      obtain ⟨h1, h2, -, -, -, -⟩ := (single_iff n q r).1 (hs r hr)
      obtain ⟨hc1, hc2⟩ := hrec r hr
      rcases h with ⟨ha, -⟩ | ⟨-, ha⟩
      · exact ⟨r.1, h1, by rw [getD_col _ h1, hc1, ha]⟩
      · exact ⟨r.2.1, h2, by rw [getD_col _ h2, hc2, ha]⟩
  · obtain ⟨h1, h2, -, -⟩ := hwf.2 e he
    obtain ⟨r, hr, hr1, hr2⟩ := GraphColoring.Verification.mem_es hlen he
    obtain ⟨-, -, -, -, -, hne⟩ := (single_iff n q r).1 (hs r hr)
    obtain ⟨hc1, hc2⟩ := hrec r hr
    rw [getD_col _ h1, getD_col _ h2, ← hr1, ← hr2, hc1, hc2]
    exact hne
  · obtain ⟨r, hr, h⟩ := realize a ha b hb hab
    obtain ⟨h1, h2, -, -, -, -⟩ := (single_iff n q r).1 (hs r hr)
    obtain ⟨hc1, hc2⟩ := hrec r hr
    refine ⟨(r.1, r.2.1), hedge r hr, ?_⟩
    dsimp only
    rw [getD_col _ h1, getD_col _ h2, hc1, hc2]
    exact h

/-! ### Completeness of the decoded check -/

private theorem recs_map (es : List (ℕ × ℕ)) (g : ℕ × ℕ → ℕ × ℕ) :
    recs es (es.map g) = es.map fun e => (e.1, e.2, (g e).1, (g e).2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons]
    change (e.1, e.2, (g e).1, (g e).2) :: recs es (es.map g) = _
    rw [ih]

private theorem zip_succ (l : List ℕ) :
    (l.zip (l.map Nat.succ)).all (fun p => decide (p.1 < p.2)) = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih, Bool.and_true]
    simp

private theorem range_sorted (m : ℕ) :
    (!decide (0 < m) || (decide ((List.range m).length = ((List.range m).tail ++ [m]).length) &&
      ((List.range m).zip ((List.range m).tail ++ [m])).all fun p => decide (p.1 < p.2))) =
      true := by
  cases m with
  | zero => rfl
  | succ m =>
    have h : (List.range (m + 1)).tail ++ [m + 1] = (List.range (m + 1)).map Nat.succ := by
      conv_lhs => rw [List.range_succ_eq_map]
      rw [List.tail_cons, List.range_succ, List.map_append, List.map_singleton]
    rw [h, zip_succ]
    simp

private theorem complete {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K))
    (hf : AchromaticNumberFeasible (n, es, K)) :
    ∃ q : ℕ, ∃ cs : List (ℕ × ℕ), ok n q es cs = true ∧ checkD n K q cs (List.range q) = true ∧
      cs.length = es.length ∧ (∀ c ∈ cs, c.1 < q ∧ c.2 < q) ∧ q ≤ 2 * es.length + 1 := by
  obtain ⟨q, hKq, col, -, hlt, hused, hprop, hpairs⟩ := hf
  dsimp only at hKq hlt hused hprop hpairs
  obtain ⟨hnd, hwe⟩ := hw
  dsimp only at hnd hwe
  have hq0 : n = 0 ∨ q ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl h
    · have := hlt 0 h
      omega
  have hn0 : 0 < n ∨ ¬ 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact Or.inr (by omega)
    · obtain ⟨v, hv, -⟩ := hused 0 h
      exact Or.inl (by omega)
  refine ⟨q, es.map fun e => (col.getD e.1 0, col.getD e.2 0), ?_, ?_, by simp, ?_, ?_⟩
  · have hs : (es.map fun e => (e.1, e.2, col.getD e.1 0, col.getD e.2 0)).all (single n q) =
        true := by
      refine List.all_eq_true.2 fun r hr => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
      obtain ⟨h1, h2, h3, -⟩ := hwe e he
      exact (single_iff n q _).2 ⟨h1, h2, hlt _ h1, hlt _ h2, h3, hprop e he⟩
    have hp : GraphColoring.Verification.allPairs
        (es.map fun e => (e.1, e.2, col.getD e.1 0, col.getD e.2 0)) = true := by
      refine (GraphColoring.Verification.allPairs_iff _).2 (List.pairwise_map.2 ?_)
      refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
      refine (GraphColoring.Verification.pairOk_iff _ _).2 ⟨fun h => hne (Prod.ext h.1 h.2),
        fun h => (hwe e' he').2.2.2 ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have he2 : (e'.2, e'.1) = e := Prod.ext h.1.symm h.2.symm
        rw [he2]
        exact he
      all_goals
        dsimp only at h ⊢
        rw [h]
    simp only [ok, recs_map, hs, hp, List.length_map, beq_self_eq_true, Bool.true_and,
      Bool.and_true]
    rcases hq0 with h | h
    · simp [h]
    · simp [h]
  · have e5 : ((List.range q).all fun a => (List.range q).all fun b => decide (a = b) ||
        (es.map fun e => (col.getD e.1 0, col.getD e.2 0)).any (hitN (a, b))) = true := by
      refine List.all_eq_true.2 fun a ha => List.all_eq_true.2 fun b hb => ?_
      rw [List.mem_range] at ha hb
      by_cases hab : a = b
      · simp [hab]
      · obtain ⟨e, he, h⟩ := hpairs a ha b hb hab
        refine Bool.or_eq_true_iff.2 (Or.inr (List.any_eq_true.2 ⟨_, List.mem_map_of_mem he, ?_⟩))
        rw [hitN_iff]
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (by rw [h1, h2])
        · exact Or.inr (by rw [h1, h2])
    simp only [checkD, range_sorted, e5, Bool.and_true]
    simp only [List.length_range, decide_true, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨by omega, hn0⟩
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, h2, -, -⟩ := hwe e he
    exact ⟨hlt _ h1, hlt _ h2⟩
  · by_cases hq : q ≤ 1
    · omega
    · have hsub : Finset.range q ⊆ ((es.map fun e => col.getD e.1 0) ++
          es.map fun e => col.getD e.2 0).toFinset := by
        intro a ha
        rw [Finset.mem_range] at ha
        have hb : (if a = 0 then 1 else 0) < q := by split_ifs <;> omega
        have hne : a ≠ (if a = 0 then 1 else 0) := by split_ifs <;> omega
        obtain ⟨e, he, h⟩ := hpairs a ha _ hb hne
        rw [List.mem_toFinset, List.mem_append]
        rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact Or.inl (List.mem_map.2 ⟨e, he, h1⟩)
        · exact Or.inr (List.mem_map.2 ⟨e, he, h2⟩)
      have h := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
      simp only [Finset.card_range, List.length_append, List.length_map] at h
      omega

/-! ### The certificate is short -/

private theorem length_encode_nats_le (l : List ℕ) (M : ℕ) (h : ∀ a ∈ l, a < M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha : a.size ≤ M := Nat.size_le.2 ((h a (by simp)).trans Nat.lt_two_pow_self)
    have hT := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

private theorem witness_le {x : List Bool} {n K q : ℕ} {es cs : List (ℕ × ℕ)}
    (hx : bitDecode (α := AchromaticNumberInstance) x = some (n, es, K))
    (hcs : (bitEncode cs).length ≤ cs.length * (6 * q + 3))
    (hlen : cs.length = es.length) (hq : q ≤ 2 * es.length + 1) :
    (bitEncode ((cs, q, List.range q) : Cert)).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨Np, r, rfl, -, hr⟩ := decoded_pair_parts hx
  have hes : es.length ≤ r.length := decoded_fst_list_length_le hr
  have hC := length_encode_nats_le (List.range q) q fun a ha => List.mem_range.1 ha
  rw [List.length_range] at hC
  have hqs : q.size ≤ q := Nat.size_le.2 Nat.lt_two_pow_self
  have hxl : (delimit Np ++ r).length = 2 * Np.length + 1 + r.length := by
    simp only [List.length_append, length_delimit]
  rw [hxl]
  change (delimit (bitEncode cs) ++ (delimit (bitEncode q) ++ bitEncode (List.range q))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  rw [hlen] at hcs
  generalize hY : 2 * Np.length + 1 + r.length + 1 = Y
  have ha : es.length ≤ Y := by omega
  have hqY : q ≤ 2 * Y := by omega
  have h1 : (bitEncode cs).length ≤ Y * (12 * Y + 3) :=
    hcs.trans (Nat.mul_le_mul ha (by omega))
  have h2 : (bitEncode (List.range q)).length ≤ (2 * Y) * (4 * Y + 1) :=
    hC.trans (Nat.mul_le_mul hqY (by omega))
  have hY1 : 1 ≤ Y := by omega
  nlinarith

end Helpers

/-- **ACHROMATIC NUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem achromaticNumber_mem_NP :
    achromaticNumberDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := AchromaticNumberInstance) x with
  | none => simp [achromaticNumberDec, hx, verify_none hx]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [achromaticNumberDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨q, cs, hok, hc, hlen, hb, hq⟩ := complete hw hf
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode ((cs, q, List.range q) : Cert), ?_, ?_⟩
      · refine le_of_le_of_eq (witness_le hx
          (GraphColoring.Verification.witness_length_le cs q hb) hlen hq) ?_
        simp
      · rw [verify_of_decode hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _), hok, hc]
        rfl
    · rintro ⟨w, -, hv⟩
      cases hw : MetaMathlibExt.BitstringEncoding.bitDecode (α := Cert) w with
      | none => simp [verify_none_right hw] at hv
      | some c =>
        obtain ⟨cs, q, C⟩ := c
        rw [verify_of_decode hx hw, Bool.and_eq_true] at hv
        exact sound hv.1 hv.2

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
