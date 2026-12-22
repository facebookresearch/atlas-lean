/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PRECOLORING EXTENSION belongs to NP

The certificate is the completed coloring, one binary number per vertex. The input already
contains a partial coloring of length `n`, and each completed color takes at most as many
bits as `K` in canonical form. Neither `n` nor `K` needs a unary encoding.

For the edge list check, give the GRAPH COLORING verifier the edge list itself as the list
of color pairs: this is the identity coloring with `n` colors. A separate pass checks the
actual certificate at both endpoints of each edge. A parallel scan of the two color lists
checks the palette bound and every prescribed color, including those at isolated vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension

/-- **Instances of PRECOLORING EXTENSION.** An instance of precoloring extension is a tuple
$(n, E, c, K)$ consisting of a natural number $n$ (the number of vertices), a list $E$ of pairs
of natural numbers (the edges), a list $c$ of natural numbers (the partial coloring, where an
entry $0$ means uncolored and an entry $k + 1$ means color $k$), and a natural number $K$ (the
number of colors). -/
abbrev PrecoloringExtensionInstance := ℕ × List (ℕ × ℕ) × List ℕ × ℕ

/-- **Well-formed precoloring extension instances.** An instance $(n, E, c, K)$ of precoloring
extension is well formed when the edge list $E$ has no repeated entries, every edge $(u, v)$ in
$E$ satisfies $u < n$, $v < n$, $u \ne v$ and $(v, u) \notin E$, and the partial coloring $c$
has length $n$. -/
def WellFormed (i : PrecoloringExtensionInstance) : Prop :=
  i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    i.2.2.1.length = i.1

/-- **Feasible precoloring extension instances.** An instance $(n, E, c, K)$ of precoloring
extension is feasible when there is a list $\chi = (\chi_0, \dots, \chi_{n-1})$ of $n$ natural
numbers such that $\chi_v < K$ for every vertex $v < n$, $\chi_v = c_v - 1$ for every vertex
$v < n$ with $c_v \ne 0$, and $\chi_u \ne \chi_v$ for every edge $(u, v)$ in $E$. Here $c_v$ is
the entry of $c$ at position $v$, and an entry of a list at a position beyond its length is read
as $0$. -/
def PrecoloringExtensionFeasible
    (i : PrecoloringExtensionInstance) : Prop :=
  ∃ coloring : List ℕ, coloring.length = i.1 ∧ (∀ v < i.1, coloring.getD v 0 < i.2.2.2) ∧
    (∀ v < i.1, i.2.2.1.getD v 0 ≠ 0 → coloring.getD v 0 = i.2.2.1.getD v 0 - 1) ∧
    ∀ e ∈ i.2.1, coloring.getD e.1 0 ≠ coloring.getD e.2 0

open Classical in
/-- **PRECOLORING EXTENSION as a decision problem.** The decision problem PRECOLORING EXTENSION
accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding, to a
precoloring extension instance that is well formed and feasible; bitstrings that do not decode
are rejected. -/
noncomputable def precoloringExtensionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PrecoloringExtensionInstance) x with
  | some i => decide (WellFormed i ∧ PrecoloringExtensionFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)
open GraphColoring.Verification

/-! ### The verifier on arbitrary bit strings -/

private def vertex (k a b : List Bool) : Bool :=
  decide (decodeNat b < decodeNat k) &&
    (decide (decodeNat a = 0) || decide (decodeNat b + 1 = decodeNat a))

private def edge (w e : List Bool) : Bool :=
  !decide (decodeNat (frameAt (firstFrame e) w) = decodeNat (frameAt (afterFrame e) w))

private def verify (q : List Bool × List Bool) : Bool :=
  let n := firstFrame q.1
  let es := firstFrame (afterFrame q.1)
  let rest := afterFrame (afterFrame q.1)
  (bitDecode (α := PrecoloringExtensionInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    gcCheck (delimit n ++ (delimit es ++ n)) es && frameCountEq n (firstFrame rest) &&
    all2 vertex (afterFrame rest) (firstFrame rest) q.2 && allF edge q.2 es

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hr := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hc := hr.comp polyFirstFrame
  have hk := hr.comp polyAfterFrame
  have hd := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable PrecoloringExtensionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod hd polyDecodable_nat))
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have hv : IsPolyTime fun s => vertex (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatLt hb polyFirstFrame)
      (combine Bool.or (polyNatEq ha (polyConst [])) (polyNatAdd hb (polyConst [true]) ha))
  have hg : IsPolyTime fun s => edge (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatEq (polyFrameAt ha polyFirstFrame) (polyFrameAt hb polyFirstFrame))
  have hgraph := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (hd _ hw)) hgraph) (polyFrameCountEq hn hc))
    (polyAll2 hv hk hc hw)) (polyAllF hg hw he)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Correctness of the individual checks -/

private theorem identity_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hends⟩
  have hr : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map es id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, ?_⟩, ?_⟩
  · intro r hr'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨hu, hv, hne, -⟩ := hends e he
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {e f} he hf hne => ?_
    apply (pairOk_iff _ _).mpr
    refine ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    intro h
    have heq : (e.2, e.1) = f := Prod.ext h.2 h.1
    exact (hends e he).2.2.2 (heq.symm ▸ hf)

private theorem lookup_eq {w : List Bool} {colors : List ℕ} (hw : bitDecode w = some colors)
    (j : List Bool) : decodeNat (frameAt j w) = colors.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < colors.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact Option.some.inj (frameAt_decode hw hj)
  · obtain ⟨blocks, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
    have hlen := length_eq_of_mapM_eq_some _ hm
    rw [List.getD_eq_default _ _ (not_lt.mp hj), frameAt, hb]
    change decodeNat (blocks.getD (decodeNat j) []) = 0
    rw [List.getD_eq_default _ _ (by omega)]
    rfl

private theorem edges_iff {w es : List Bool} {colors : List ℕ} {E : List (ℕ × ℕ)}
    (hw : bitDecode w = some colors) (he : bitDecode es = some E) :
    allF edge w es = true ↔ ∀ e ∈ E, colors.getD e.1 0 ≠ colors.getD e.2 0 := by
  rw [allF_decode (Q := fun e => !decide (colors.getD e.1 0 = colors.getD e.2 0)) he]
  · simp [List.all_eq_true]
  · intro b e hb
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    simp only [edge, lookup_eq hw, Option.some.inj h₁, Option.some.inj h₂]

private theorem vertices_iff {k c w : List Bool} {K : ℕ} {pre colors : List ℕ}
    (hk : bitDecode k = some K) (hc : bitDecode c = some pre) (hw : bitDecode w = some colors) :
    all2 vertex k c w = true ↔ colors.length = pre.length ∧
      (∀ v < pre.length, colors.getD v 0 < K) ∧
      ∀ v < pre.length, pre.getD v 0 ≠ 0 → colors.getD v 0 = pre.getD v 0 - 1 := by
  let test (a b : ℕ) := decide (b < K) && (decide (a = 0) || decide (b + 1 = a))
  have htest (a b : ℕ) : test a b = true ↔ b < K ∧ (a ≠ 0 → b = a - 1) := by
    simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have hzip := all2_decode (P := vertex) (Q := test) (c := k) hc hw (by
    intro x y a b hx hy
    simp only [vertex, test, Option.some.inj hx, Option.some.inj hy, Option.some.inj hk])
  rw [hzip, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_iff_getElem]
  constructor
  · rintro ⟨hl, ht⟩
    have h (v : ℕ) (hv : v < pre.length) :
        test (pre.getD v 0) (colors.getD v 0) = true := by
      rw [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ (hl ▸ hv : v < colors.length)]
      have hpair := ht v (by rw [List.length_zip, ← hl, min_self]; exact hv)
      rw [List.getElem_zip] at hpair
      exact hpair
    exact ⟨hl.symm, fun v hv => ((htest _ _).mp (h v hv)).1,
      fun v hv => ((htest _ _).mp (h v hv)).2⟩
  · rintro ⟨hl, hb, hp⟩
    refine ⟨hl.symm, fun v hv => ?_⟩
    rw [List.getElem_zip]
    have hv' : v < pre.length := by simpa only [List.length_zip, hl, min_self] using hv
    have ht := (htest _ _).mpr ⟨hb v hv', hp v hv'⟩
    rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ (by omega : v < colors.length)] at ht
    exact ht

/-! ### Soundness, completeness and certificate size -/

private theorem verify_iff {x w : List Bool} {i : PrecoloringExtensionInstance} {colors : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some colors) :
    verify (x, w) = true ↔ WellFormed i ∧ colors.length = i.1 ∧
      (∀ v < i.1, colors.getD v 0 < i.2.2.2) ∧
      (∀ v < i.1, i.2.2.1.getD v 0 ≠ 0 → colors.getD v 0 = i.2.2.1.getD v 0 - 1) ∧
      ∀ e ∈ i.2.1, colors.getD e.1 0 ≠ colors.getD e.2 0 := by
  obtain ⟨n, E, pre, K⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, ht⟩ := decode_pair_fields hr
  obtain ⟨hc, hk⟩ := decode_pair_fields ht
  have hd : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, gcCheck, hd, he,
    identity_iff, frameCountEq_decode hc, decide_eq_true_eq, Option.some.inj hn,
    vertices_iff hk hc hw, edges_iff hw he, WellFormed, GraphColoring.WellFormed]
  by_cases h : pre.length = n
  · rw [h]
    tauto
  · simp only [h, and_false, false_and]

private theorem length_bound {x : List Bool} {i : PrecoloringExtensionInstance} {colors : List ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hl : colors.length = i.1)
    (hb : ∀ v < i.1, colors.getD v 0 < i.2.2.2) :
    (bitEncode colors).length ≤ x.length * (2 * (x.length + 1) + 1) := by
  obtain ⟨n, E, pre, K⟩ := i
  have hp : pre.length = n := hw.2.2
  obtain ⟨_, hr⟩ := decode_pair_fields hx
  obtain ⟨_, ht⟩ := decode_pair_fields hr
  obtain ⟨hc, hk⟩ := decode_pair_fields ht
  have hn := decoded_list_length_le hc
  have hs := size_decodeNat_le (afterFrame (afterFrame (afterFrame x)))
  rw [Option.some.inj hk] at hs
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := length_frames (afterFrame (afterFrame x))
  change colors.length = n at hl
  refine (list_nat_encode_length_le colors (x.length + 1) ?_).trans
    (Nat.mul_le_mul_right _ (by omega))
  rw [List.forall_mem_iff_getElem]
  intro j hj
  have hj' : colors.getD j 0 < K := hb j (hl ▸ hj)
  rw [List.getD_eq_getElem _ _ hj] at hj'
  exact (Nat.size_le_size hj'.le).trans (by omega)

/-- **PRECOLORING EXTENSION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem precoloringExtension_mem_NP :
    precoloringExtensionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PrecoloringExtensionInstance) x with
  | none => simp [precoloringExtensionDec, hx, verify]
  | some i =>
    simp only [precoloringExtensionDec, hx, decide_eq_true_eq, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · rintro ⟨hw, colors, hl, hb, hp, he⟩
      exact ⟨bitEncode colors, length_bound hx hw hl hb,
        (verify_iff hx (bitDecode_bitEncode colors)).mpr ⟨hw, hl, hb, hp, he⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some colors =>
        obtain ⟨hi, h⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, colors, h⟩

end MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension
