/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationDefs
public import CSLibExt.Databases.RelationalAlgebra
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.FinCases

/-!
# Side-effect-free deletion propagation for a project-join view

The view is the fixed project-join query `V = Π_{A,C}(R₁ ⋈ R₂)` over two binary relations
`R₁(A, B)` and `R₂(B, C)`.
INSTANCE: a source database, that is, relations `R₁` over `(A, B)` and `R₂` over `(B, C)`, and a
tuple `t` of the view `V(R₁, R₂)`.
QUESTION: is there a set of source tuples `T₁ ⊆ R₁`, `T₂ ⊆ R₂` whose deletion is
side-effect-free: it removes `t` from the view and no other view tuple, i.e.
`V(R₁ \ T₁, R₂ \ T₂) = V(R₁, R₂) \ {t}`?

Representation: the relational algebra of `CSLibExt.Databases.RelationalAlgebra` (named model,
tuples `Fin 3 → Option ℕ`, `join` the natural join, `project` the projection), with attributes
`A = 0`, `B = 1`, `C = 2` and values in `ℕ`. A relation is given as a list of pairs without
repetitions: `(a, b)` in `R₁` is the tuple with `A = a`, `B = b`, and `(b, c)` in `R₂` the tuple
with `B = b`, `C = c`; the view tuple `t = (a, c)` is the tuple with `A = a`, `C = c`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source: P. Buneman, S. Khanna and W.-C. Tan, "On propagation of deletions and annotations through
views", PODS 2002, §2.1.1, Theorem 2.1 (not read; unverified), for the NP-hardness problem.
-/

/-! ## NP membership

The certificate lists the source tuples retained after deletion.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation

open Cslib.Databases MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open BanksWinner (arcEqRaw nodupRaw nodupRaw_pair polyNodupRaw)

private abbrev Rows := List (ℕ × ℕ)
private abbrev Bits := List Bool
private abbrev Row := Tuple (Fin 3) ℕ

private def table (x y : Fin 3) (l : Rows) : Finset Row :=
  (l.map fun p => pairTuple x y p.1 p.2).toFinset

private def output (l r : Rows) := view (table 0 1 l) (table 1 2 r)
private def ac (p : ℕ × ℕ) := pairTuple 0 2 p.1 p.2

private theorem ac_inj : Function.Injective ac := by
  intro p q h
  exact Prod.ext (Option.some.inj (congrFun h 0)) (Option.some.inj (congrFun h 2))

private theorem mem_output {l r : Rows} {t : Row} :
    t ∈ output l r ↔ ∃ p ∈ l, ∃ q ∈ r, p.2 = q.1 ∧ ac (p.1, q.2) = t := by
  have compat (p q : ℕ × ℕ) :
      (pairTuple 0 1 p.1 p.2).Compatible (pairTuple 1 2 q.1 q.2) ↔ p.2 = q.1 := by
    constructor
    · intro h
      simpa [pairTuple] using h 1
    · intro h k
      fin_cases k <;> simp [pairTuple, h]
  have proj (p q : ℕ × ℕ) :
      Tuple.restrict {0, 2} ((pairTuple 0 1 p.1 p.2).merge (pairTuple 1 2 q.1 q.2)) =
        ac (p.1, q.2) := by
    funext k
    fin_cases k <;> rfl
  rw [output, view, project, Finset.mem_image]
  simp only [mem_join, table, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, h, rfl⟩, rfl⟩
    exact ⟨p, hp, q, hq, (compat p q).mp h, (proj p q).symm⟩
  · rintro ⟨p, hp, q, hq, h, rfl⟩
    exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, (compat p q).mpr h, rfl⟩, proj p q⟩

private def has (l r : Rows) (t : ℕ × ℕ) :=
  l.any fun p => r.any fun q => decide (p.2 = q.1) && decide ((p.1, q.2) = t)

private theorem has_iff (l r : Rows) (t : ℕ × ℕ) : has l r t = true ↔ ac t ∈ output l r := by
  simp only [has, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_output, ac_inj.eq_iff]

private def covers (l r u v : Rows) (t : ℕ × ℕ) :=
  l.all fun p => r.all fun q =>
    !decide (p.2 = q.1) || decide ((p.1, q.2) = t) || has u v (p.1, q.2)

private theorem covers_iff (l r u v : Rows) (t : ℕ × ℕ) :
    covers l r u v t = true ↔ (output l r).erase (ac t) ⊆ output u v := by
  simp only [covers, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, has_iff]
  constructor
  · intro h z hz
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
    obtain ⟨p, hp, q, hq, hjoin, rfl⟩ := mem_output.mp hm
    exact (h p hp q hq).resolve_left fun bad =>
      bad.elim (fun hn => hn hjoin) (fun he => hne (congrArg ac he))
  · intro h p hp q hq
    by_cases hj : p.2 = q.1
    · by_cases he : (p.1, q.2) = t
      · exact Or.inl (Or.inr he)
      · exact Or.inr (h (Finset.mem_erase.mpr ⟨fun e => he (ac_inj e),
          mem_output.mpr ⟨p, hp, q, hq, hj, rfl⟩⟩))
    · exact Or.inl (Or.inl hj)

private def included (u l : Rows) := u.all fun p => l.any fun q => decide (q = p)

private theorem included_iff (u l : Rows) : included u l = true ↔ u ⊆ l := by
  simp [included, List.all_eq_true, List.any_eq_true, List.subset_def]

private def check (i : SideEffectFreeDeletionPropagationInstance) (w : Rows × Rows) :=
  decide i.1.Nodup && decide i.2.1.Nodup && has i.1 i.2.1 i.2.2 &&
    included w.1 i.1 && included w.2 i.2.1 && !has w.1 w.2 i.2.2 &&
    covers i.1 i.2.1 w.1 w.2 i.2.2

private theorem check_iff (i : SideEffectFreeDeletionPropagationInstance) (w : Rows × Rows) :
    check i w = true ↔ WellFormed i ∧ w.1 ⊆ i.1 ∧ w.2 ⊆ i.2.1 ∧
      output w.1 w.2 = (output i.1 i.2.1).erase (target i) := by
  change _ ↔ (i.1.Nodup ∧ i.2.1.Nodup ∧ ac i.2.2 ∈ output i.1 i.2.1) ∧
    w.1 ⊆ i.1 ∧ w.2 ⊆ i.2.1 ∧ output w.1 w.2 = (output i.1 i.2.1).erase (ac i.2.2)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, included_iff, covers_iff,
    Bool.not_eq_true', ← Bool.not_eq_true, has_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hl, hr⟩, ht⟩, hu⟩, hv⟩, hn⟩, hc⟩
    refine ⟨⟨hl, hr, ht⟩, hu, hv, Finset.Subset.antisymm ?_ hc⟩
    intro z hz
    refine Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hz), ?_⟩
    obtain ⟨p, hp, q, hq, h⟩ := mem_output.mp hz
    exact mem_output.mpr ⟨p, hu hp, q, hv hq, h⟩
  · rintro ⟨⟨hl, hr, ht⟩, hu, hv, he⟩
    rw [he]
    exact ⟨⟨⟨⟨⟨⟨hl, hr⟩, ht⟩, hu⟩, hv⟩, Finset.notMem_erase _ _⟩, Finset.Subset.refl _⟩

private theorem sound {i : SideEffectFreeDeletionPropagationInstance} {w : Rows × Rows}
    (h : check i w = true) : WellFormed i ∧ SideEffectFreeDeletionPropagationFeasible i := by
  obtain ⟨hw, hu, hv, he⟩ := (check_iff _ _).mp h
  have sub {a b : Rows} (x y : Fin 3) (hs : a ⊆ b) : table x y a ⊆ table x y b := by
    simp only [table, Finset.subset_iff, List.mem_toFinset, List.mem_map]
    rintro z ⟨p, hp, rfl⟩
    exact ⟨p, hs hp, rfl⟩
  have h₁ : table 0 1 w.1 ⊆ rel₁ i := sub 0 1 hu
  have h₂ : table 1 2 w.2 ⊆ rel₂ i := sub 1 2 hv
  refine ⟨hw, rel₁ i \ table 0 1 w.1, Finset.sdiff_subset, rel₂ i \ table 1 2 w.2,
    Finset.sdiff_subset, ?_⟩
  rw [Finset.sdiff_sdiff_eq_self h₁, Finset.sdiff_sdiff_eq_self h₂]
  exact he

private theorem table_filter (x y : Fin 3) (l : Rows) (s : Finset Row) :
    table x y (l.filter fun p => decide (pairTuple x y p.1 p.2 ∉ s)) = table x y l \ s := by
  ext z
  simp only [table, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, hn⟩
  · rintro ⟨⟨p, hp, rfl⟩, hn⟩
    exact ⟨p, ⟨hp, hn⟩, rfl⟩

-- Retain the original frames, including any noncanonical numeral encodings.
private theorem short_filter {x : Bits} {l : Rows} (hx : bitDecode x = some l)
    (f : ℕ × ℕ → Bool) : ∃ w : Bits, w.length ≤ x.length ∧ bitDecode w = some (l.filter f) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hb]
  have h := List.mapM_eq_some_iff_forall₂.mp hm
  clear hb hx hm
  induction h with
  | nil => exact ⟨[], le_rfl, rfl⟩
  | @cons b p bs ps hp _ ih =>
    obtain ⟨w, hw, hd⟩ := ih
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.filter_cons]
    split
    · exact ⟨delimit b ++ w, by rw [List.length_append]; omega, by
        rw [decode_list_delimit, hp, Option.bind_some, hd]; rfl⟩
    · exact ⟨w, by omega, hd⟩

private theorem complete {x : Bits} {i : SideEffectFreeDeletionPropagationInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : SideEffectFreeDeletionPropagationFeasible i) :
    ∃ w : Bits, w.length ≤ x.length ∧
      ∃ c : Rows × Rows, bitDecode w = some c ∧ check i c = true := by
  obtain ⟨s, -, t, -, he⟩ := hf
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
  obtain ⟨d, e, rfl, hd, -⟩ := decoded_pair_parts hb
  let f := fun p : ℕ × ℕ => decide (pairTuple 0 1 p.1 p.2 ∉ s)
  let g := fun p : ℕ × ℕ => decide (pairTuple 1 2 p.1 p.2 ∉ t)
  obtain ⟨u, hu, hdu⟩ := short_filter ha f
  obtain ⟨v, hv, hdv⟩ := short_filter hd g
  refine ⟨delimit u ++ v, ?_, (i.1.filter f, i.2.1.filter g), ?_, (check_iff _ _).mpr
    ⟨hw, List.filter_sublist.subset, List.filter_sublist.subset, ?_⟩⟩
  · simp only [List.length_append, length_delimit]; omega
  · rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hdu, Option.bind_some, hdv]
    rfl
  · dsimp only [output]
    rw [table_filter, table_filter]
    exact he

/-! ### Verification on arbitrary bit strings -/

private abbrev F := firstFrame
private abbrev A := afterFrame

private def includedRaw (u l : Bits) := allF (fun c p => anyF arcEqRaw p c) l u

private def joined (p q : Bits) := decide (decodeNat (A p) = decodeNat (F q))
private def endpoints (p q : Bits) := delimit (F p) ++ A q

-- Each inner loop receives its outer context paired with the current left row.
private def hit (d q : Bits) := joined (A d) q && arcEqRaw (F d) (endpoints (A d) q)

private def hasRaw (l r t : Bits) :=
  anyF (fun c p => anyF hit (delimit (A c) ++ p) (F c)) (delimit r ++ t) l

private def covered (d q : Bits) :=
  let w := A (F d)
  let z := endpoints (A d) q
  !joined (A d) q || arcEqRaw (F (F d)) z || hasRaw (F w) (A w) z

private def coversRaw (l r w t : Bits) :=
  allF (fun c p => allF covered (delimit (A c) ++ p) (F c)) (delimit r ++ (delimit t ++ w)) l

private def verify (z : Bits × Bits) :=
  let x := z.1
  let w := z.2
  let l := F x
  let r := F (A x)
  let t := A (A x)
  (bitDecode (α := SideEffectFreeDeletionPropagationInstance) x).isSome &&
    (bitDecode (α := Rows × Rows) w).isSome &&
    (nodupRaw false l && nodupRaw false r && hasRaw l r t &&
      includedRaw (F w) l && includedRaw (A w) r && !hasRaw (F w) (A w) t && coversRaw l r w t)

private theorem arc_eq {p q : Bits} {a b : ℕ × ℕ} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) : arcEqRaw p q = decide (b = a) := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  obtain ⟨hc, hd⟩ := decode_pair_fields hq
  simp only [arcEqRaw, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc,
    Option.some.inj hd, Prod.ext_iff, Bool.decide_and]

private theorem includedRaw_eq {u l : Bits} {s t : Rows} (hu : bitDecode u = some s)
    (hl : bitDecode l = some t) : includedRaw u l = included s t := by
  unfold includedRaw included
  exact allF_decode hu fun _ _ hp => anyF_decode hl fun _ _ hq => arc_eq hp hq

private theorem joined_eq {p q : Bits} {a b : ℕ × ℕ} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) : joined p q = decide (a.2 = b.1) := by
  simp only [joined, F, A, Option.some.inj (decode_pair_fields hp).2,
    Option.some.inj (decode_pair_fields hq).1]

private theorem endpoints_eq {p q : Bits} {a b : ℕ × ℕ} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) : bitDecode (endpoints p q) = some (a.1, b.2) := by
  simp only [endpoints, F, A, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, (decode_pair_fields hp).1, (decode_pair_fields hq).2,
    Option.map_some]

private theorem hasRaw_eq {l r t : Bits} {s u : Rows} {z : ℕ × ℕ} (hl : bitDecode l = some s)
    (hr : bitDecode r = some u) (ht : bitDecode t = some z) : hasRaw l r t = has s u z := by
  unfold hasRaw has
  refine anyF_decode hl fun p a hp => ?_
  simp only [F, A, firstFrame_delimit, afterFrame_delimit]
  refine anyF_decode hr fun q b hq => ?_
  simp only [hit, F, A, firstFrame_delimit, afterFrame_delimit, joined_eq hp hq,
    arc_eq ht (endpoints_eq hp hq)]

private theorem coversRaw_eq {l r w t : Bits} {s u : Rows} {c : Rows × Rows} {z : ℕ × ℕ}
    (hl : bitDecode l = some s) (hr : bitDecode r = some u) (hw : bitDecode w = some c)
    (ht : bitDecode t = some z) : coversRaw l r w t = covers s u c.1 c.2 z := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hw
  unfold coversRaw covers
  refine allF_decode hl fun p a hp => ?_
  simp only [F, A, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hr fun q b hq => ?_
  simp only [covered, F, A, firstFrame_delimit, afterFrame_delimit, joined_eq hp hq,
    arc_eq ht (endpoints_eq hp hq), hasRaw_eq ha hb (endpoints_eq hp hq)]

private theorem verify_eq {x w : Bits} {i : SideEffectFreeDeletionPropagationInstance}
    {c : Rows × Rows} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  obtain ⟨hl, hrt⟩ := decode_pair_fields hx
  obtain ⟨hr, ht⟩ := decode_pair_fields hrt
  obtain ⟨hu, hv⟩ := decode_pair_fields hw
  simp only [verify, F, A, hx, hw, Option.isSome_some, Bool.true_and, nodupRaw_pair hl,
    nodupRaw_pair hr, hasRaw_eq hl hr ht, includedRaw_eq hu hl, includedRaw_eq hv hr,
    hasRaw_eq hu hv ht, coversRaw_eq hl hr hw ht, check]

/-! ### Polynomial time -/

private theorem polyArc {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun x => arcEqRaw (p x) (q x) :=
  combine Bool.and (polyNatEq (hq.comp polyFirstFrame) (hp.comp polyFirstFrame))
    (polyNatEq (hq.comp polyAfterFrame) (hp.comp polyAfterFrame))

private theorem polyIncluded {u l : Bits → Bits} (hu : IsPolyTime u) (hl : IsPolyTime l) :
    IsPolyTime fun x => includedRaw (u x) (l x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact polyAllF (P := fun c p => anyF arcEqRaw p c) (polyAnyF (polyArc f a) a f) hl hu

private theorem polyHas {l r t : Bits → Bits} (hl : IsPolyTime l) (hr : IsPolyTime r)
    (ht : IsPolyTime t) : IsPolyTime fun x => hasRaw (l x) (r x) (t x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := f.comp a
  have h : IsPolyTime fun x => hit (F x) (A x) :=
    combine Bool.and (polyNatEq (p.comp a) (a.comp f))
      (polyArc (f.comp f) (polyPack (p.comp f) (a.comp a)))
  unfold hasRaw
  exact polyAnyF (P := fun c p => anyF hit (delimit (A c) ++ p) (F c))
    (polyAnyF (P := hit) h (polyPack p a) (f.comp f)) (polyPack hr ht) hl

private theorem polyCovers {l r w t : Bits → Bits} (hl : IsPolyTime l) (hr : IsPolyTime r)
    (hw : IsPolyTime w) (ht : IsPolyTime t) :
    IsPolyTime fun x => coversRaw (l x) (r x) (w x) (t x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := f.comp a
  have z := polyPack (p.comp f) (a.comp a)
  have c := (f.comp f).comp a
  have h : IsPolyTime fun x => covered (F x) (A x) :=
    combine Bool.or (combine Bool.or (polyNotB (polyNatEq (p.comp a) (a.comp f)))
      (polyArc ((f.comp f).comp f) z)) (polyHas (c.comp f) (c.comp a) z)
  unfold coversRaw
  exact polyAllF (P := fun c p => allF covered (delimit (A c) ++ p) (F c))
    (polyAllF (P := covered) h (polyPack p a) (f.comp f)) (polyPack hr (polyPack ht hw)) hl

open StreamScan in
private theorem polyVerify : IsPolyTime verify := by
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have w := polyAfterFrame.comp un
  have l := x.comp polyFirstFrame
  have r := (x.comp polyAfterFrame).comp polyFirstFrame
  have t := (x.comp polyAfterFrame).comp polyAfterFrame
  have u := w.comp polyFirstFrame
  have v := w.comp polyAfterFrame
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have rows := polyDecodable_list pair
  have inst := polyDecodable_prod rows (polyDecodable_prod rows pair)
  have valid := combine Bool.and (inst _ x) (polyDecodable_prod rows rows _ w)
  have wf := combine Bool.and (combine Bool.and (polyNodupRaw false l) (polyNodupRaw false r))
    (polyHas l r t)
  have sub := combine Bool.and (combine Bool.and wf (polyIncluded u l)) (polyIncluded v r)
  have ok := combine Bool.and (combine Bool.and sub (polyNotB (polyHas u v t))) (polyCovers l r w t)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and valid ok) fun ⟨s, y⟩ => ?_
  rw [show bitEncode (s, y) = delimit (bitEncode s) ++ bitEncode y from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, F, A]

/-- **SIDE-EFFECT-FREE DELETION PROPAGATION for the project-join view `Π_{A,C}(R₁ ⋈ R₂)` belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem sideEffectFreeDeletionPropagation_mem_NP :
    sideEffectFreeDeletionPropagationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SideEffectFreeDeletionPropagationInstance) x with
  | none => simp [sideEffectFreeDeletionPropagationDec, hx, verify]
  | some i =>
    simp only [sideEffectFreeDeletionPropagationDec, hx, decide_eq_true_eq, Polynomial.eval_X]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hl, c, hc, h⟩ := complete hx hw hf
      exact ⟨w, hl, (verify_eq hx hc).trans h⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Rows × Rows) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation
