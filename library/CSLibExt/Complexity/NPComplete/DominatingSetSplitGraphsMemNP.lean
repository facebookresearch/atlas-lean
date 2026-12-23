/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# DOMINATING SET for split graphs belongs to NP

The certificate lists the clique vertices that occur on edges. It also lists a directed
star forest: one arc from each vertex **outside** the dominating set to a neighbour in it.
Thus even when the binary vertex count is large we need not list isolated vertices. The
number of vertices in the dominating set is the vertex count minus the number of arcs.

We use the GRAPH COLORING verifier twice, with auxiliary colour certificates, to check
simplicity of the input and the forest. The SAT reduction is proved separately in
`CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification (ok gcCheck)
open DominatingSet (Graph DominatingSetInstance DominatingSetFeasible)

private abbrev Edges := List (ℕ × ℕ)

/-- Clique entries, arcs, claimed arc count, input colours and arc colours, in that order. -/
private abbrev Certificate := List ℕ × Edges × ℕ × Edges × Edges

/-- The clique meets every edge. Arcs belong to the graph in either orientation, have
consistent targets for each source, and never point to another source. -/
private def StructureOK (E : Edges) (C : List ℕ) (F : Edges) : Prop :=
  (∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C) ∧
  (∀ a ∈ C, ∀ b ∈ C, a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E) ∧
  (∀ p ∈ F, p ∈ E ∨ p.swap ∈ E) ∧
  ∀ p ∈ F, ∀ q ∈ F, p.2 ≠ q.1 ∧ (p.1 = q.1 → p.2 = q.2)

private theorem recover {n k : ℕ} {E F : Edges} {C : List ℕ}
    (hf : DominatingSet.WellFormed (n, F, k))
    (hb : n ≤ k + F.length) (h : StructureOK E C F) :
    IsSplitGraph (Graph (n, E, k)) ∧ DominatingSetFeasible (n, E, k) := by
  obtain ⟨hit, clique, sub, stars⟩ := h
  constructor
  · let D := Finset.univ.filter fun v : Fin n => v.val ∈ C
    have mem (v : Fin n) : v ∈ D ↔ v.val ∈ C := by simp [D]
    refine ⟨D, ?_, ?_⟩
    · intro u hu v hv hne
      exact ⟨hne, (clique _ ((mem u).mp hu) _ ((mem v).mp hv)).resolve_left
        (fun eq => hne (Fin.ext eq))⟩
    · intro u hu v hv _ adj
      have nu := mt (mem u).mpr (Finset.mem_compl.mp hu)
      have nv := mt (mem v).mpr (Finset.mem_compl.mp hv)
      rcases adj.2 with e | e
      · exact (hit _ e).elim nu nv
      · exact (hit _ e).elim nv nu
  · let T := Finset.univ.filter fun v : Fin n => v.val ∈ F.map Prod.fst
    have mem (v : Fin n) : v ∈ T ↔ ∃ p ∈ F, p.1 = v.val := by simp [T]
    have nd : (F.map Prod.fst).Nodup := hf.1.map_on fun p hp q hq eq =>
      Prod.ext eq ((stars p hp q hq).2 eq)
    have hcard : F.length ≤ T.card := by
      have hs : (F.map Prod.fst).toFinset ⊆ T.image Fin.val := by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
        let v : Fin n := ⟨p.1, (hf.2 p hp).1⟩
        exact Finset.mem_image.mpr ⟨v, (mem v).mpr ⟨p, hp, rfl⟩, rfl⟩
      simpa [List.toFinset_card_of_nodup nd, Finset.card_image_of_injective _ Fin.val_injective]
        using Finset.card_le_card hs
    refine ⟨Tᶜ, ?_, fun v => or_iff_not_imp_left.mpr fun hv => ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin]
      change n - T.card ≤ k
      omega
    · obtain ⟨p, hp, heq⟩ := (mem v).mp (by simpa using hv)
      let u : Fin n := ⟨p.2, (hf.2 p hp).2.1⟩
      refine ⟨u, Finset.mem_compl.mpr fun hu => ?_, SimpleGraph.Adj.symm ?_⟩
      · obtain ⟨q, hq, eq⟩ := (mem u).mp hu
        exact (stars p hp q hq).1 eq.symm
      · refine ⟨fun eq => (hf.2 p hp).2.2.1 (heq.trans (congrArg Fin.val eq)), ?_⟩
        change (v.val, p.2) ∈ E ∨ (p.2, v.val) ∈ E
        rw [← heq]
        exact sub _ hp

private theorem compress {n k : ℕ} {E : Edges} (h : WellFormed (n, E, k))
    (hd : DominatingSetFeasible (n, E, k)) :
    ∃ C F, StructureOK E C F ∧ DominatingSet.WellFormed (n, F, k) ∧ n ≤ k + F.length ∧
      C.length ≤ 2 * E.length ∧ (∀ v ∈ C, v < n) ∧ F.length ≤ 2 * E.length := by
  classical
  obtain ⟨he, ⟨D, clique, indep⟩, -, -⟩ := h
  obtain ⟨S, budget, dom⟩ := hd
  let ends := E.map Prod.fst ++ E.map Prod.snd
  let C := ends.filter fun a => decide (a ∈ D.image Fin.val)
  have ofC {a : ℕ} (ha : a ∈ C) : ∃ v ∈ D, v.val = a :=
    Finset.mem_image.mp (of_decide_eq_true (List.mem_filter.mp ha).2)
  have pick (v : Fin n) : ∃ u : Fin n, v ∈ Sᶜ → u ∈ S ∧ (Graph (n, E, k)).Adj u v := by
    by_cases hv : v ∈ S
    · exact ⟨v, fun h => False.elim (Finset.mem_compl.mp h hv)⟩
    · obtain ⟨u, hu⟩ := (dom v).resolve_left hv
      exact ⟨u, fun _ => hu⟩
  choose f hf using pick
  let F := Sᶜ.toList.map fun v => (v.val, (f v).val)
  have arc {p} (hp : p ∈ F) : ∃ v ∈ Sᶜ, (v.val, (f v).val) = p := by
    simpa only [F, List.mem_map, Finset.mem_toList] using hp
  have separate {p q} (hp : p ∈ F) (hq : q ∈ F) : p.2 ≠ q.1 ∧ (p.1 = q.1 → p.2 = q.2) := by
    obtain ⟨v, hv, rfl⟩ := arc hp
    obtain ⟨w, hw, rfl⟩ := arc hq
    exact ⟨fun eq => Finset.mem_compl.mp hw (Fin.ext eq ▸ (hf v hv).1),
      fun eq => congrArg (fun u => (f u).val) (Fin.ext eq)⟩
  have included (p) (hp : p ∈ F) : p ∈ E ∨ p.swap ∈ E := by
    obtain ⟨v, hv, rfl⟩ := arc hp
    exact (hf v hv).2.symm.2
  have nd : (F.map Prod.fst).Nodup := by
    rw [show F.map Prod.fst = Sᶜ.toList.map Fin.val by simp [F, Function.comp_def]]
    exact List.Nodup.map Fin.val_injective (Finset.nodup_toList _)
  refine ⟨C, F, ⟨?_, ?_, included, fun _ hp _ hq => separate hp hq⟩,
    ⟨List.Nodup.of_map _ nd, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e hem
    obtain ⟨ha, hb, ne, -⟩ := he.2 e hem
    let a : Fin n := ⟨e.1, ha⟩
    let b : Fin n := ⟨e.2, hb⟩
    have inside : a ∈ D ∨ b ∈ D := by
      by_contra! hout
      have hn : a ≠ b := fun eq => ne (congrArg Fin.val eq)
      exact indep (Finset.mem_compl.mpr hout.1) (Finset.mem_compl.mpr hout.2) hn ⟨hn, .inl hem⟩
    exact inside.imp (fun h => List.mem_filter.mpr ⟨List.mem_append_left _
      (List.mem_map.mpr ⟨e, hem, rfl⟩), decide_eq_true (Finset.mem_image_of_mem _ h)⟩)
      (fun h => List.mem_filter.mpr ⟨List.mem_append_right _
        (List.mem_map.mpr ⟨e, hem, rfl⟩), decide_eq_true (Finset.mem_image_of_mem _ h)⟩)
  · intro a ha b hb
    obtain ⟨v, hv, rfl⟩ := ofC ha
    obtain ⟨w, hw, rfl⟩ := ofC hb
    exact or_iff_not_imp_left.mpr fun ne => (clique hv hw (fun eq => ne (congrArg Fin.val eq))).2
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := arc hp
    exact ⟨v.isLt, (f v).isLt, (separate hp hp).1.symm, fun h => (separate hp h).1 rfl⟩
  · simp only [F, List.length_map, Finset.length_toList, Finset.card_compl, Fintype.card_fin]
    change S.card ≤ k at budget
    omega
  · exact (List.length_filter_le _ ends).trans (by simp [ends, two_mul])
  · intro a ha
    obtain ⟨v, -, rfl⟩ := ofC ha
    exact v.isLt
  · have sub : F.map Prod.fst ⊆ ends := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      rcases included p hp with h | h
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, h, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨p.swap, h, rfl⟩)
    simpa [ends, two_mul] using (nd.subperm sub).length_le

/-! ### The verifier on binary strings -/

private abbrev Bits := List Bool

private def touches (e a : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat a) || decide (decodeNat (afterFrame e) = decodeNat a)

private def realizes (p e : Bits) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame p))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame p)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame p)))

private def compatible (p q : Bits) : Bool :=
  !decide (decodeNat (afterFrame p) = decodeNat (firstFrame q)) &&
    (!decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
      decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)))

private def cliquePair (ea b : Bits) : Bool :=
  decide (decodeNat (afterFrame ea) = decodeNat b) ||
    anyF realizes (delimit (afterFrame ea) ++ b) (firstFrame ea)

private def cliqueRow (ec a : Bits) : Bool :=
  allF cliquePair (delimit (firstFrame ec) ++ a) (afterFrame ec)

private def structureCheck (es cs fs : Bits) : Bool :=
  allF (fun c e => anyF touches e c) cs es &&
    (allF cliqueRow (delimit es ++ cs) cs &&
    (allF (fun l p => anyF realizes p l) es fs && allF (fun l p => allF compatible p l) fs fs))

private theorem allFrames {α : Type} [BitstringEncoding α] {xs c : Bits} {l : List α}
    {P : Bits → Bits → Bool} {R : α → Prop} (h : bitDecode xs = some l)
    (step : ∀ b v, bitDecode b = some v → (P c b = true ↔ R v)) :
    allF P c xs = true ↔ ∀ v ∈ l, R v := by
  classical
  rw [allF_decode (Q := fun v => decide (R v)) h (fun b v hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, step b v hb]), List.all_eq_true]
  simp

private theorem realizes_iff {es p : Bits} {E : Edges} {u v : ℕ} (he : bitDecode es = some E)
    (hu : decodeNat (firstFrame p) = u) (hv : decodeNat (afterFrame p) = v) :
    anyF realizes p es = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  rw [anyF_decode (Q := fun e => decide (e = (u, v) ∨ e = (v, u))) he (by
    intro b e hb
    obtain ⟨hl, hr⟩ := decode_pair_fields hb
    simp [realizes, hu, hv, Option.some.inj hl, Option.some.inj hr, Prod.ext_iff])]
  simp [List.any_eq_true, and_or_left, exists_or]

private theorem structureCheck_iff {es cs fs : Bits} {E F : Edges} {C : List ℕ}
    (he : bitDecode es = some E) (hc : bitDecode cs = some C) (hf : bitDecode fs = some F) :
    structureCheck es cs fs = true ↔ StructureOK E C F := by
  simp only [structureCheck, StructureOK, Bool.and_eq_true]
  refine and_congr (allFrames he ?_) (and_congr (allFrames hc ?_)
    (and_congr (allFrames hf ?_) (allFrames hf ?_)))
  · intro b e hb
    obtain ⟨hl, hr⟩ := decode_pair_fields hb
    rw [anyF_decode (Q := fun a => decide (e.1 = a ∨ e.2 = a)) hc (by
      intro t a ht
      simp [touches, Option.some.inj hl, Option.some.inj hr, Option.some.inj ht])]
    simp [List.any_eq_true, and_or_left, exists_or]
  · intro s a hs
    simp only [cliqueRow, firstFrame_delimit, afterFrame_delimit]
    refine allFrames hc fun t b ht => ?_
    simp only [cliquePair, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      decide_eq_true_eq, Option.some.inj hs, Option.some.inj ht]
    apply or_congr_right
    exact realizes_iff he (by simpa using Option.some.inj hs) (by simpa using Option.some.inj ht)
  · intro s p hs
    obtain ⟨hl, hr⟩ := decode_pair_fields hs
    exact realizes_iff he (Option.some.inj hl) (Option.some.inj hr)
  · intro s p hs
    refine allFrames hf fun t q ht => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields hs
    obtain ⟨hu, hv⟩ := decode_pair_fields ht
    simp [compatible, Option.some.inj ha, Option.some.inj hb, Option.some.inj hu,
      Option.some.inj hv, or_iff_not_imp_left]

private def check (x w : Bits) : Bool :=
  let n := firstFrame x
  let es := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let cs := firstFrame w
  let fs := firstFrame (afterFrame w)
  let d := firstFrame (afterFrame (afterFrame w))
  let colours := afterFrame (afterFrame (afterFrame w))
  gcCheck (delimit n ++ (delimit es ++ n)) (firstFrame colours) &&
    (gcCheck (delimit n ++ (delimit fs ++ n)) (afterFrame colours) &&
    (!k.isEmpty && (!decide (decodeNat n < decodeNat k) &&
    (frameCountEq d fs && (!decide (decodeNat (encodeNat (decodeNat k + decodeNat d)) <
      decodeNat n) && structureCheck es cs fs)))))

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := DominatingSetInstance) p.1).isSome &&
    ((bitDecode (α := Certificate) p.2).isSome && check p.1 p.2)

private theorem verify_iff {x w : Bits} {n k d : ℕ} {E F A B : Edges} {C : List ℕ}
    (hx : bitDecode x = some (n, E, k)) (hw : bitDecode w = some (C, F, d, A, B)) :
    verify (x, w) = true ↔ ok n n E A = true ∧ ok n n F B = true ∧ 0 < k ∧ k ≤ n ∧
      F.length = d ∧ n ≤ k + d ∧ StructureOK E C F := by
  obtain ⟨hn, hek⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hek
  obtain ⟨hc, ht⟩ := decode_pair_fields hw
  obtain ⟨hf, hs⟩ := decode_pair_fields ht
  obtain ⟨hd, hab⟩ := decode_pair_fields hs
  obtain ⟨ha, hb⟩ := decode_pair_fields hab
  have paint {es : Bits} {L : Edges} (h : bitDecode es = some L) :
      bitDecode (delimit (firstFrame x) ++ (delimit es ++ firstFrame x)) = some (n, L, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, h, Option.map_some]
  have pos : (afterFrame (afterFrame x)).isEmpty = false ↔ 0 < k := by
    rw [Nat.pos_iff_ne_zero, ← Option.some.inj hk, Ne, decodeNat_eq_zero_iff]
    cases afterFrame (afterFrame x) <;> simp
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, gcCheck,
    paint he, paint hf, ha, hb, frameCountEq_decode hf, Option.some.inj hn, Option.some.inj hk,
    Option.some.inj hd, decode_encodeNat, Bool.and_eq_true, Bool.not_eq_true', pos,
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, structureCheck_iff he hc hf]

/-! ### Running time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyStructure {es cs fs : Bits → Bits} (he : IsPolyTime es)
    (hc : IsPolyTime cs) (hf : IsPolyTime fs) :
    IsPolyTime fun s => structureCheck (es s) (cs s) (fs s) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have u := l.comp l
  have v := l.comp r
  have a := r.comp l
  have b := r.comp r
  have t : IsPolyTime fun s => touches (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq u r) (polyNatEq v r)
  have m : IsPolyTime fun s => realizes (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq a u) (polyNatEq b v))
      (combine Bool.and (polyNatEq a v) (polyNatEq b u))
  have stars : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyNatEq v a))
      (combine Bool.or (polyNotB (polyNatEq u a)) (polyNatEq v b))
  have pair : IsPolyTime fun s => cliquePair (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq v r) (polyAnyF m (polyPack v r) u)
  have row : IsPolyTime fun s => cliqueRow (firstFrame s) (afterFrame s) :=
    polyAllF pair (polyPack u r) v
  exact combine Bool.and (polyAllF (P := fun c e => anyF touches e c) (polyAnyF t r l) hc he)
    (combine Bool.and (polyAllF row (polyPack he hc) hc)
      (combine Bool.and (polyAllF (P := fun e p => anyF realizes p e) (polyAnyF m r l) he hf)
        (polyAllF (P := fun f p => allF compatible p f) (polyAllF stars r l) hf hf)))

private theorem polyVerify : IsPolyTime verify := by
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have l := polyFirstFrame
  have r := polyAfterFrame
  have x := l.comp unpack
  have w := r.comp unpack
  have n := x.comp l
  have es := (x.comp r).comp l
  have k := (x.comp r).comp r
  have cs := w.comp l
  have fs := (w.comp r).comp l
  have rest := (w.comp r).comp r
  have d := rest.comp l
  have A := (rest.comp r).comp l
  have B := (rest.comp r).comp r
  have input := (StreamScan.polyPair (polyPack n (polyPack es n)) A).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have forest := (StreamScan.polyPair (polyPack n (polyPack fs n)) B).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have budget := combine Bool.and (polyFrameCountEq d fs)
    (combine Bool.and (polyNotB (polyNatLt (polyEncodeAdd k d) n)) (polyStructure es cs fs))
  have valid := combine Bool.and input (combine Bool.and forest
    (combine Bool.and (polyNotB (k.comp polyIsEmpty))
      (combine Bool.and (polyNotB (polyNatLt n k)) budget)))
  have edges : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have ins : PolyDecodable DominatingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
  have cert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod edges
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges edges)))
  have raw := combine Bool.and (ins _ x) (combine Bool.and (cert _ w) valid)
  refine KeyTheorems.PHCollapse.polyFromRaw raw fun ⟨i, c⟩ => ?_
  change verify (StreamScan.unframeBits (firstFrame (delimit (bitEncode i) ++ bitEncode c)),
    StreamScan.unframeBits (afterFrame (delimit (bitEncode i) ++ bitEncode c))) = _
  rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    StreamScan.unframeBits_encode]

/-! ### Length of the certificate -/

private theorem paint {n k : ℕ} {L : Edges} (h : DominatingSet.WellFormed (n, L, k)) :
    ∃ A, ok n n L A = true ∧ (bitEncode A).length ≤ L.length * (12 * L.length + 3) := by
  have colour : GraphColoring.GraphColoringFeasible (n, L, n) :=
    ⟨SimpleGraph.Coloring.mk id fun {_ _} adj => adj.ne⟩
  obtain ⟨A, ha, len, small⟩ := GraphColoring.Verification.complete (K := n) h colour
  refine ⟨A, ha, ?_⟩
  have bound := GraphColoring.Verification.witness_length_le A _ small
  rw [len] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (by omega))

private theorem short {x : Bits} {n k : ℕ} {E F A B : Edges} {C : List ℕ}
    (hx : bitDecode x = some (n, E, k)) (hf : DominatingSet.WellFormed (n, F, k))
    (hc : C.length ≤ 2 * E.length) (hv : ∀ a ∈ C, a < n) (hl : F.length ≤ 2 * E.length)
    (ha : (bitEncode A).length ≤ E.length * (12 * E.length + 3))
    (hb : (bitEncode B).length ≤ F.length * (12 * F.length + 3)) :
    (bitEncode (C, F, F.length, A, B)).length ≤ 128 * (x.length + 1) ^ 2 := by
  have m := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have lim := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Option.some.inj (decode_pair_fields hx).1, BinaryNatEncoding.length_encodeNat] at lim
    exact lim.trans (by have := length_frames x; omega)
  have c := list_nat_encode_length_le C n.size fun a h => Nat.size_le_size (hv a h).le
  have f : (bitEncode F).length ≤ F.length * (6 * n.size + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    apply le_trans (List.sum_le_length_nsmul _ (6 * n.size + 3) ?_)
    · simp
    · intro cost h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have : p.1.size ≤ n.size := Nat.size_le_size (hf.2 p hp).1.le
      have : p.2.size ≤ n.size := Nat.size_le_size (hf.2 p hp).2.1.le
      omega
  have d : F.length.size ≤ F.length := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (bitEncode C) ++ (delimit (bitEncode F) ++ (delimit (bitEncode F.length) ++
    (delimit (bitEncode A) ++ bitEncode B)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have c' := c.trans (Nat.mul_le_mul (hc.trans (Nat.mul_le_mul_left 2 m))
    (show 2 * n.size + 1 ≤ 2 * (x.length + 1) + 1 by omega))
  have f' := f.trans (Nat.mul_le_mul (hl.trans (Nat.mul_le_mul_left 2 m))
    (show 6 * n.size + 3 ≤ 6 * (x.length + 1) + 3 by omega))
  have a' := ha.trans (Nat.mul_le_mul m (show 12 * E.length + 3 ≤ 12 * x.length + 3 by omega))
  have b' := hb.trans (Nat.mul_le_mul (hl.trans (Nat.mul_le_mul_left 2 m))
    (show 12 * F.length + 3 ≤ 24 * x.length + 3 by omega))
  nlinarith

/-- **DOMINATING SET for split graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem dominatingSetSplitGraphs_mem_NP :
    dominatingSetSplitGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 128 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none => simp [dominatingSetSplitGraphsDec, verify, hx]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [dominatingSetSplitGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hd⟩
      obtain ⟨C, F, good, hf, budget, hc, hv, hl⟩ := compress h hd
      obtain ⟨A, a, ha⟩ := paint h.1
      obtain ⟨B, b, hb⟩ := paint hf
      refine ⟨bitEncode (C, F, F.length, A, B), ?_, ?_⟩
      · simpa using short hx hf hc hv hl ha hb
      · exact (verify_iff hx (bitDecode_bitEncode _)).mpr
          ⟨a, b, h.2.2.1, h.2.2.2, rfl, budget, good⟩
    · rintro ⟨w, -, hw⟩
      cases h : bitDecode (α := Certificate) w with
      | none => simp [verify, h] at hw
      | some c =>
        obtain ⟨C, F, d, A, B⟩ := c
        obtain ⟨a, b, pos, le, rfl, budget, good⟩ := (verify_iff hx h).mp hw
        obtain ⟨split, dom⟩ := recover (k := k) (GraphColoring.Verification.sound b).1 budget good
        exact ⟨⟨(GraphColoring.Verification.sound a).1, split, pos, le⟩, dom⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs
