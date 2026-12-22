/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# INDUCED SUBGRAPH ISOMORPHISM belongs to NP

View an embedding as the restriction of a permutation of the `n` host labels to the first
`k` labels. A certificate lists pairs `(a, σ a)` for the endpoints of host edges, including
those outside the image of the embedding. The first column must cover the pattern edges,
the second the host edges. The two columns must define a partial bijection, and rows with
first coordinate below `k` must preserve and reflect adjacency. Any permutation extending
the table then works: a failure in either direction would involve a listed edge.

This avoids enumerating isolated vertices, whose number can be exponential in the input
length. The verifier uses frame loops on the input and certificate and checks each graph's
well-formedness by giving the GRAPH COLORING verifier the identity coloring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private abbrev Table := List (ℕ × ℕ)

private def Covers (T : Table) (col : ℕ × ℕ → ℕ) (E : Table) : Prop :=
  ∀ e ∈ E, (∃ p ∈ T, col p = e.1) ∧ (∃ p ∈ T, col p = e.2)

private def Linked (E : Table) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)

private theorem ends {T E : Table} {col : ℕ × ℕ → ℕ} (h : Covers T col E)
    {a b : ℕ} (hab : Linked E a b) : (∃ p ∈ T, col p = a) ∧ (∃ p ∈ T, col p = b) := by
  rcases hab.2 with he | he
  · exact h _ he
  · exact (h _ he).symm

private def Valid (n : ℕ) (E : Table) (k : ℕ) (F T : Table) : Prop :=
  k ≤ n ∧ Covers T Prod.fst F ∧ Covers T Prod.snd E ∧
    ∀ p ∈ T, (p.1 < n ∧ p.2 < n) ∧ ∀ q ∈ T,
      (p.1 = q.1 ↔ p.2 = q.2) ∧
      (p.1 < k → q.1 < k → (Linked F p.1 q.1 ↔ Linked E p.2 q.2))

private theorem valid_sound {n k : ℕ} {E F T : Table} (h : Valid n E k F T) :
    InducedSubgraphIsomorphismFeasible (n, E, k, F) := by
  obtain ⟨hk, hF, hE, rows⟩ := h
  let S := T.toFinset
  have mem (p : ↥S) : p.val ∈ T := List.mem_toFinset.mp p.property
  let l (p : ↥S) : Fin n := ⟨p.val.1, (rows _ (mem p)).1.1⟩
  let r (p : ↥S) : Fin n := ⟨p.val.2, (rows _ (mem p)).1.2⟩
  have same (p q : ↥S) := ((rows _ (mem p)).2 _ (mem q)).1
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair l r
    (fun p q he => Subtype.ext (Prod.ext (congrArg Fin.val he)
      ((same p q).mp (congrArg Fin.val he))))
    (fun p q he => Subtype.ext (Prod.ext ((same p q).mpr (congrArg Fin.val he))
      (congrArg Fin.val he)))
  let f (a : Fin k) := σ (Fin.castLE hk a)
  have row (a : Fin k) (p : ℕ × ℕ) (hp : p ∈ T) : p.1 = a.val ↔ p.2 = (f a).val := by
    let s : ↥S := ⟨p, List.mem_toFinset.mpr hp⟩
    change (l s).val = (Fin.castLE hk a).val ↔ (r s).val = (σ (Fin.castLE hk a)).val
    rw [← Fin.ext_iff, ← Fin.ext_iff, ← hσ, σ.injective.eq_iff]
  refine ⟨f, σ.injective.comp (Fin.castLE_injective hk), fun a b => ?_⟩
  change (a ≠ b ∧ _) ↔ (f a ≠ f b ∧ _)
  rw [Ne, Ne, Fin.ext_iff, Fin.ext_iff]
  change Linked F a.val b.val ↔ Linked E (f a).val (f b).val
  have agree (p q : ℕ × ℕ) (hp : p ∈ T) (hq : q ∈ T) (ha : p.1 = a.val) (hb : q.1 = b.val) :
      Linked F a.val b.val ↔ Linked E (f a).val (f b).val := by
    have he := ((rows _ hp).2 _ hq).2 (ha.symm ▸ a.isLt) (hb.symm ▸ b.isLt)
    rwa [ha, hb, (row a p hp).mp ha, (row b q hq).mp hb] at he
  constructor
  · intro hab
    obtain ⟨⟨p, hp, ha⟩, ⟨q, hq, hb⟩⟩ := ends hF hab
    exact (agree p q hp hq ha hb).mp hab
  · intro hab
    obtain ⟨⟨p, hp, ha⟩, ⟨q, hq, hb⟩⟩ := ends hE hab
    exact (agree p q hp hq ((row a p hp).mpr ha) ((row b q hq).mpr hb)).mpr hab

private theorem valid_complete {n k : ℕ} {E F : Table} (hw : WellFormed (n, E, k, F))
    (hf : InducedSubgraphIsomorphismFeasible (n, E, k, F)) :
    ∃ T : Table, T.length = 2 * E.length ∧ Valid n E k F T := by
  obtain ⟨-, hE, -, hF⟩ := hw
  obtain ⟨f, inj, adj⟩ := hf
  dsimp only at f inj adj hE hF
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective f inj
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hk) f
    (Fin.castLE_injective hk) inj
  let vs := E.map Prod.fst ++ E.map Prod.snd
  have bound (v : ℕ) (hv : v ∈ vs) : v < n := by
    rcases List.mem_append.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact (hE e he).1
    · exact (hE e he).2.1
  let T := vs.attach.map fun v => ((σ.symm ⟨v.val, bound _ v.property⟩).val, v.val)
  have host : Covers T Prod.snd E := by
    have hit (v : ℕ) (hv : v ∈ vs) : ∃ p ∈ T, p.2 = v :=
      ⟨_, List.mem_map_of_mem (List.mem_attach vs ⟨v, hv⟩), rfl⟩
    exact fun e he => ⟨hit _ (List.mem_append_left _ (List.mem_map_of_mem he)),
      hit _ (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  have row (p : ℕ × ℕ) (hp : p ∈ T) : ∃ a : Fin n, p.1 = a.val ∧ p.2 = (σ a).val := by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨σ.symm ⟨v.val, bound _ v.property⟩, rfl, by simp⟩
  have image (a : Fin k) (p : ℕ × ℕ) (hp : p ∈ T) : p.1 = a.val ↔ p.2 = (f a).val := by
    obtain ⟨u, hu, hu'⟩ := row p hp
    rw [hu, hu', ← hσ, ← Fin.ext_iff, σ.injective.eq_iff, Fin.ext_iff]
    rfl
  have linked (a b : Fin k) : Linked F a.val b.val ↔ Linked E (f a).val (f b).val := by
    have h := adj a b
    change (a ≠ b ∧ _) ↔ (f a ≠ f b ∧ _) at h
    rw [Ne, Ne, Fin.ext_iff, Fin.ext_iff] at h
    exact h
  refine ⟨T, by simp [T, vs, two_mul], hk, ?_, host, ?_⟩
  · intro e he
    obtain ⟨ha, hb, hne, -⟩ := hF e he
    let a : Fin k := ⟨e.1, ha⟩
    let b : Fin k := ⟨e.2, hb⟩
    obtain ⟨⟨p, hp, hpa⟩, ⟨q, hq, hqb⟩⟩ := ends host ((linked a b).mp ⟨hne, Or.inl he⟩)
    exact ⟨⟨p, hp, (image a p hp).mpr hpa⟩, ⟨q, hq, (image b q hq).mpr hqb⟩⟩
  · intro p hp
    obtain ⟨u, hu, hu'⟩ := row p hp
    refine ⟨⟨hu.symm ▸ u.isLt, hu'.symm ▸ (σ u).isLt⟩, fun q hq => ⟨?_, ?_⟩⟩
    · obtain ⟨v, hv, hv'⟩ := row q hq
      rw [hu, hu', hv, hv', ← Fin.ext_iff, ← Fin.ext_iff, σ.injective.eq_iff]
    · intro ha hb
      rw [(image ⟨p.1, ha⟩ p hp).mp rfl, (image ⟨q.1, hb⟩ q hq).mp rfl]
      exact linked ⟨p.1, ha⟩ ⟨q.1, hb⟩

/-! ### Checks on the original bit strings -/

private abbrev Word := List Bool

private def graphOK (m es : Word) : Bool := gcCheck (delimit m ++ (delimit es ++ m)) es

private theorem graphOK_iff {m es : Word} {n : ℕ} {E : Table} (hn : bitDecode m = some n)
    (he : bitDecode es = some E) : graphOK m es = true ↔ GraphColoring.WellFormed (n, E, n) := by
  have hd : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit m ++ (delimit es ++ m)) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  simp only [graphOK, gcCheck, hd, he]
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨nd, wf⟩
  have recEq := recs_map E id
  simp only [List.map_id, id_eq] at recEq
  simp only [ok, recEq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hb, hne, -⟩ := wf e he'
    exact (single_iff ..).mpr ⟨ha, hb, ha, hb, hne, hne⟩
  · refine nd.imp_of_mem fun {e d} he' hd' hne => (pairOk_iff ..).mpr ?_
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (wf d hd').2.2.2 ?_, id, id, id, id⟩
    rwa [show (d.2, d.1) = e from Prod.ext h.1.symm h.2.symm]

private def hit (col : Word → Word) (w a : Word) : Bool :=
  anyF (fun u p => decide (decodeNat (col p) = decodeNat u)) a w

private def cover (col : Word → Word) (w es : Word) : Bool :=
  allF (fun t e => hit col t (firstFrame e) && hit col t (afterFrame e)) w es

private def edge (es a b : Word) : Bool :=
  !decide (decodeNat a = decodeNat b) && anyF (fun c e =>
    (decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
      decide (decodeNat (afterFrame c) = decodeNat (afterFrame e))) ||
    (decide (decodeNat (afterFrame c) = decodeNat (firstFrame e)) &&
      decide (decodeNat (firstFrame c) = decodeNat (afterFrame e)))) (delimit a ++ b) es

private def agreeRows (x p q : Word) : Bool :=
  let k := firstFrame (afterFrame (afterFrame x))
  let es := firstFrame (afterFrame x)
  let fs := afterFrame (afterFrame (afterFrame x))
  (decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ==
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) &&
    (!(decide (decodeNat (firstFrame p) < decodeNat k) &&
      decide (decodeNat (firstFrame q) < decodeNat k)) ||
      (edge fs (firstFrame p) (firstFrame q) == edge es (afterFrame p) (afterFrame q)))

private def checkRow (x w p : Word) : Bool :=
  (decide (decodeNat (firstFrame p) < decodeNat (firstFrame x)) &&
    decide (decodeNat (afterFrame p) < decodeNat (firstFrame x))) &&
    allF (fun c q => agreeRows (firstFrame c) (afterFrame c) q) (delimit x ++ p) w

private def checkTable (x w : Word) : Bool :=
  let m := firstFrame x
  let es := firstFrame (afterFrame x)
  let k := firstFrame (afterFrame (afterFrame x))
  let fs := afterFrame (afterFrame (afterFrame x))
  graphOK m es && graphOK k fs && !decide (decodeNat m < decodeNat k) &&
    cover firstFrame w fs && cover afterFrame w es &&
    allF (fun c p => checkRow (firstFrame c) (afterFrame c) p) (delimit x ++ w) w

private def verify (z : Word × Word) : Bool :=
  (bitDecode (α := InducedSubgraphIsomorphismInstance) z.1).isSome &&
    (bitDecode (α := Table) z.2).isSome && checkTable z.1 z.2

private theorem fields {p : Word} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩

private theorem cover_iff {es w : Word} {E T : Table} (he : bitDecode es = some E)
    (ht : bitDecode w = some T) (col : Word → Word) (proj : ℕ × ℕ → ℕ)
    (hcol : ∀ p a, bitDecode p = some a → decodeNat (col p) = proj a) :
    cover col w es = true ↔ Covers T proj E := by
  let found (u : ℕ) := T.any fun a => decide (proj a = u)
  have hh (u : Word) : hit col w u = found (decodeNat u) := by
    unfold hit found
    refine anyF_decode ht fun p a hp => ?_
    rw [hcol p a hp]
  unfold cover
  rw [allF_decode he (Q := fun e => found e.1 && found e.2) fun p a hp => by
    rw [hh, hh, (fields hp).1, (fields hp).2]]
  simp only [List.all_eq_true, Bool.and_eq_true, found, List.any_eq_true, decide_eq_true_eq,
    Covers]

private theorem edge_iff {es : Word} {E : Table} (he : bitDecode es = some E) (a b : Word) :
    edge es a b = true ↔ Linked E (decodeNat a) (decodeNat b) := by
  unfold edge
  rw [anyF_decode he (Q := fun e => decide ((decodeNat a, decodeNat b) = e) ||
    decide ((decodeNat b, decodeNat a) = e)) fun p e hp => by
      apply Bool.eq_iff_iff.mpr
      simp only [firstFrame_delimit, afterFrame_delimit, (fields hp).1, (fields hp).2,
        Prod.ext_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Linked, ne_eq]
  constructor
  · rintro ⟨hne, e, he', h | h⟩
    · exact ⟨hne, Or.inl (h.symm ▸ he')⟩
    · exact ⟨hne, Or.inr (h.symm ▸ he')⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, _, h, Or.inl rfl⟩
    · exact ⟨hne, _, h, Or.inr rfl⟩

private theorem allRows {w c : Word} {T : Table} (ht : bitDecode w = some T)
    {P : Word → Word → Bool} {Q : ℕ × ℕ → Prop}
    (h : ∀ p a, bitDecode p = some a → (P c p = true ↔ Q a)) :
    allF P c w = true ↔ ∀ a ∈ T, Q a := by
  classical
  rw [allF_decode ht (Q := fun a => decide (Q a)) fun p a hp => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h p a hp]]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem checkTable_iff {x w : Word} {n k : ℕ} {E F T : Table}
    (hx : bitDecode x = some (n, E, k, F)) (ht : bitDecode w = some T) :
    checkTable x w = true ↔ WellFormed (n, E, k, F) ∧ Valid n E k F T := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hr'⟩ := decode_pair_fields hr
  obtain ⟨hk, hf⟩ := decode_pair_fields hr'
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have ek : decodeNat (firstFrame (afterFrame (afterFrame x))) = k := Option.some.inj hk
  simp only [checkTable, Bool.and_eq_true, graphOK_iff hn he, graphOK_iff hk hf, en, ek,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    cover_iff hf ht firstFrame Prod.fst (fun _ _ h => (fields h).1),
    cover_iff he ht afterFrame Prod.snd (fun _ _ h => (fields h).2), and_assoc, Valid]
  rw [← and_assoc]
  apply and_congr (by simp only [GraphColoring.WellFormed, WellFormed, and_assoc])
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine allRows ht fun p a hp => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, checkRow, Bool.and_eq_true,
    decide_eq_true_eq, en, (fields hp).1, (fields hp).2, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => allRows ht fun q b hq => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, agreeRows, Bool.and_eq_true,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  rw [Bool.eq_iff_iff (a := decide _) (b := decide _), Bool.eq_iff_iff (a := edge _ _ _)
    (b := edge _ _ _), edge_iff hf, edge_iff he]
  simp only [decide_eq_true_eq, (fields hp).1, (fields hp).2, (fields hq).1, (fields hq).2, ek]
  tauto

/-! ### Polynomial running time -/

private theorem polyGraphOK {m es : Word → Word} (hm : IsPolyTime m) (he : IsPolyTime es) :
    IsPolyTime fun s => graphOK (m s) (es s) :=
  (StreamScan.polyPair (polyPack hm (polyPack he hm)) he).comp isPolyTime_gcCheck

private theorem polyCover {col w es : Word → Word} (hc : IsPolyTime col) (hw : IsPolyTime w)
    (he : IsPolyTime es) : IsPolyTime fun s => cover col (w s) (es s) := by
  have h : IsPolyTime fun s => decide (decodeNat (col (afterFrame s)) = decodeNat (firstFrame s)) :=
    polyNatEq (polyAfterFrame.comp hc) polyFirstFrame
  have hh : IsPolyTime fun s => hit col (firstFrame s) (firstFrame (afterFrame s)) &&
      hit col (firstFrame s) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAnyF (P := fun u p => decide (decodeNat (col p) = decodeNat u))
      h (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyAnyF (P := fun u p => decide (decodeNat (col p) = decodeNat u))
        h (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)
  exact polyAllF (P := fun t e => hit col t (firstFrame e) && hit col t (afterFrame e)) hh hw he

private theorem polyEdge {es a b : Word → Word} (he : IsPolyTime es) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => edge (es s) (a s) (b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold edge
  refine combine Bool.and (polyNotB (polyNatEq ha hb)) (polyAnyF ?_ (polyPack ha hb) he)
  exact combine Bool.or
    (combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g)))
    (combine Bool.and (polyNatEq (f.comp g) (g.comp f)) (polyNatEq (f.comp f) (g.comp g)))

private theorem polyAgreeRows {x p q : Word → Word} (hx : IsPolyTime x) (hp : IsPolyTime p)
    (hq : IsPolyTime q) : IsPolyTime fun s => agreeRows (x s) (p s) (q s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hk := ((hx.comp g).comp g).comp f
  have he := (hx.comp g).comp f
  have hf := ((hx.comp g).comp g).comp g
  exact combine Bool.and
    (combine (· == ·) (polyNatEq (hp.comp f) (hq.comp f)) (polyNatEq (hp.comp g) (hq.comp g)))
    (combine Bool.or (polyNotB (combine Bool.and (polyNatLt (hp.comp f) hk)
      (polyNatLt (hq.comp f) hk))) (combine (· == ·) (polyEdge hf (hp.comp f) (hq.comp f))
        (polyEdge he (hp.comp g) (hq.comp g))))

private theorem polyCheckTable {x w : Word → Word} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkTable (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have m := hx.comp f
  have es := (hx.comp g).comp f
  have k := ((hx.comp g).comp g).comp f
  have fs := ((hx.comp g).comp g).comp g
  have hRow : IsPolyTime fun s => checkRow (firstFrame (firstFrame s))
      (afterFrame (firstFrame s)) (afterFrame s) := by
    unfold checkRow
    exact combine Bool.and (combine Bool.and (polyNatLt (g.comp f) ((f.comp f).comp f))
      (polyNatLt (g.comp g) ((f.comp f).comp f)))
      (polyAllF (P := fun c q => agreeRows (firstFrame c) (afterFrame c) q)
        (polyAgreeRows (f.comp f) (f.comp g) g) (polyPack (f.comp f) g) (f.comp g))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyGraphOK m es) (polyGraphOK k fs))
      (polyNotB (polyNatLt m k))) (polyCover f hw fs)) (polyCover g hw es))
    (polyAllF (P := fun c p => checkRow (firstFrame c) (afterFrame c) p) hRow (polyPack hx hw) hw)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have table := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have graph := polyDecodable_prod polyDecodable_nat table
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod table graph)
  have h := combine Bool.and (combine Bool.and (inst _ hx) (table _ hw)) (polyCheckTable hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Bit length and membership -/

private theorem table_length {x : Word} {n k : ℕ} {E F T : Table}
    (hx : bitDecode x = some (n, E, k, F)) (hlen : T.length = 2 * E.length)
    (ht : Valid n E k F T) :
    (bitEncode T).length ≤ (Polynomial.C 18 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  have size : n.size ≤ x.length + 1 := by
    rw [← hn, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by
      have := length_frames x
      omega)
  rw [encoded_pairs_length]
  refine (List.sum_le_length_nsmul _ (6 * x.length + 9) ?_).trans ?_
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    obtain ⟨ha, hb⟩ := (ht.2.2.2 p hp).1
    have := Nat.size_le_size ha.le
    have := Nat.size_le_size hb.le
    omega
  · have hE := decoded_middle_list_length_le hx
    simp only [List.length_map, smul_eq_mul, hlen, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hE)).trans (by nlinarith)

/-- **INDUCED SUBGRAPH ISOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem inducedSubgraphIsomorphism_mem_NP :
    inducedSubgraphIsomorphismDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 18 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := InducedSubgraphIsomorphismInstance) x with
  | none => simp [inducedSubgraphIsomorphismDec, hx, verify]
  | some i =>
    obtain ⟨n, E, k, F⟩ := i
    simp only [inducedSubgraphIsomorphismDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, hlen, ht⟩ := valid_complete hw hf
      exact ⟨bitEncode T, table_length hx hlen ht, by simp [bitDecode_bitEncode],
        (checkTable_iff hx (bitDecode_bitEncode T)).mpr ⟨hw, ht⟩⟩
    · rintro ⟨w, -, hd, hcheck⟩
      obtain ⟨T, ht⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hw, hv⟩ := (checkTable_iff hx ht).mp hcheck
      exact ⟨hw, valid_sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism
