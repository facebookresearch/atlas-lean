/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SIMPLE MAX CUT on co-bipartite graphs belongs to NP

A cut of size at least `K` exists exactly when some `K` distinct edges form a bipartite
subgraph. The GRAPH COLORING verifier checks both that subgraph (with two colors) and the
input graph (with `n` colors, to check its edge list). A separate table assigns a color to
every vertex of the complement. Distinct vertices of the same color must be joined in the
input. At most two vertices can be absent from the edge list, so the table is short even
though `n` is binary. The verifier iterates over supplied lists, never up to a binary bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaxCut (MaxCutInstance)
open GraphColoring.Verification (ok gcCheck sound complete witness_length_le isPolyTime_gcCheck)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := Pairs × Pairs × Pairs × Pairs

/-- Two records can share a color only if they name the same vertex or adjacent vertices. -/
private def compatible (E : Pairs) (a b : ℕ × ℕ) : Bool :=
  decide (a.1 = b.1) || !decide (a.2 = b.2) || decide ((a.1, b.1) ∈ E) ||
    decide ((b.1, a.1) ∈ E)

/-- `C` certifies the input, `T` is the selected edge list, `W` certifies its bipartiteness,
and `V` lists the vertices with their colors in the complement. -/
private def accepts (n : ℕ) (E : Pairs) (K : ℕ) (C T W V : Pairs) : Bool :=
  decide (0 < K) && ok n n E C && ok n 2 T W && decide (T.length = K) &&
    T.all (fun e => decide (e ∈ E)) && (decide (0 < n) && decide (V.map Prod.fst = List.range n)) &&
    V.all fun a => decide (a.2 < 2) && V.all (compatible E a)

private theorem complement_of_table {n : ℕ} {E V : Pairs}
    (hs : V.map Prod.fst = List.range n)
    (hv : ∀ a ∈ V, a.2 < 2 ∧ ∀ b ∈ V, compatible E a b = true) :
    (edgeGraph n E)ᶜ.IsBipartite := by
  have hcov (u : Fin n) : ∃ a ∈ V, a.1 = u.val := by
    apply List.mem_map.mp
    rw [hs]
    exact List.mem_range.mpr u.isLt
  choose row hrow hkey using hcov
  refine ⟨SimpleGraph.Coloring.mk (fun u => ⟨(row u).2, (hv _ (hrow u)).1⟩) ?_⟩
  intro u v h huv
  have hc := (hv _ (hrow u)).2 _ (hrow v)
  have he : (row u).2 = (row v).2 := congrArg Fin.val huv
  have hd : u.val ≠ v.val := fun h' => h.1 (Fin.ext h')
  apply h.2
  refine ⟨h.1, ?_⟩
  simpa [compatible, hkey, hd, he] using hc

/-- A list of `K` distinct edges of a duplicate-free list `E` witnesses a cut of size at
least `K` if it is a simple edge list on `Fin n` and its graph is two-colorable. -/
public theorem cut_of_bipartite {n K : ℕ} {E T : List (ℕ × ℕ)} (he : E.Nodup)
    (ht : MaxCut.WellFormed (n, T, K)) (hb : (edgeGraph n T).Colorable 2)
    (hl : T.length = K) (hsub : ∀ e ∈ T, e ∈ E) : MaxCut.MaxCutFeasible (n, E, K) := by
  obtain ⟨col⟩ := hb
  let S := (Finset.range n).filter fun v => ∃ h : v < n, col ⟨v, h⟩ = 0
  let cut := E.filter fun e => decide (e ∈ T)
  have hperm : T.Perm cut := by
    apply (List.perm_ext_iff_of_nodup ht.1 (he.filter _)).mpr
    intro e
    simp [and_iff_right_of_imp (hsub e)]
  refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
    cut, List.filter_sublist, hl.symm.le.trans hperm.length_eq.le, ?_⟩
  rintro ⟨u, v⟩ he'
  have hm := hperm.mem_iff.mpr he'
  obtain ⟨hu, hv', hne, -⟩ := ht.2 (u, v) hm
  let a : Fin n := ⟨u, hu⟩
  let b : Fin n := ⟨v, hv'⟩
  have hdiff : col a ≠ col b := col.valid ⟨fun h => hne (congrArg Fin.val h), Or.inl hm⟩
  have mem (i : Fin n) : i.val ∈ S ↔ col i = 0 := by simp [S, i.isLt]
  change (a.val ∈ S ∧ b.val ∉ S) ∨ (a.val ∉ S ∧ b.val ∈ S)
  rw [mem a, mem b]
  exact (show ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) by decide)
    (col a) (col b) hdiff

private theorem accepts_sound {n K : ℕ} {E C T W V : Pairs} (h : accepts n E K C T W V) :
    WellFormed (n, E, K) ∧ SimpleMaxCutCoBipartiteFeasible (n, E, K) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hk, hc⟩, hw⟩, hl⟩, hsub⟩, -, hs⟩, hv⟩ := h
  obtain ⟨ht, hb⟩ := sound hw
  have he := (sound hc).1
  exact ⟨⟨he, complement_of_table hs hv, hk⟩, cut_of_bipartite he.1 ht hb hl hsub⟩

/-- Outside the endpoints the complement is complete, so its coloring is injective there. -/
private theorem vertex_bound {n : ℕ} {E : Pairs} (h : (edgeGraph n E)ᶜ.IsBipartite) :
    n ≤ 2 * E.length + 2 := by
  obtain ⟨c⟩ := h
  let ends := (E.map Prod.fst).toFinset ∪ (E.map Prod.snd).toFinset
  let rest := Finset.range n \ ends
  let f (u : ℕ) : Fin 2 := if hu : u < n then c ⟨u, hu⟩ else 0
  have hsmall : rest.card ≤ (Finset.univ : Finset (Fin 2)).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
    intro u hu v hv heq
    obtain ⟨hu', hout⟩ := Finset.mem_sdiff.mp hu
    have hu₀ := Finset.mem_range.mp hu'
    have hv₀ := Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1
    simp only [f, hu₀, hv₀, ↓reduceDIte] at heq
    by_contra hne
    apply c.valid _ heq
    refine ⟨fun h => hne (congrArg Fin.val h), fun h => hout ?_⟩
    rcases h.2 with h | h
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩))
  have hends : ends.card ≤ E.length + E.length := by
    apply (Finset.card_union_le _ _).trans
    simpa using Nat.add_le_add (List.toFinset_card_le (E.map Prod.fst))
      (List.toFinset_card_le (E.map Prod.snd))
  have htot : (Finset.range n).card ≤ rest.card + ends.card := Finset.card_le_card_sdiff_add_card
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at hsmall htot
  omega

/-- From a cut of size at least `K` in a simple edge list `E` on `Fin n`, one can select a
simple sublist of length `K` whose graph is two-colorable. -/
public theorem bipartite_of_cut {n K : ℕ} {E : List (ℕ × ℕ)}
    (he : MaxCut.WellFormed (n, E, K)) (hf : MaxCut.MaxCutFeasible (n, E, K)) :
    ∃ T, T.Sublist E ∧ T.length = K ∧ MaxCut.WellFormed (n, T, K) ∧
      (edgeGraph n T).Colorable 2 := by
  obtain ⟨S, -, cut, hcut, hlen, hcross⟩ := hf
  change K ≤ cut.length at hlen
  let T := cut.take K
  have ht : T.Sublist E := (List.take_sublist _ _).trans hcut
  have htw : GraphColoring.WellFormed (n, T, 2) := by
    refine ⟨he.1.sublist ht, fun e h => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := he.2 e (ht.subset h)
    exact ⟨h₁, h₂, h₃, fun hrev => h₄ (ht.subset hrev)⟩
  have htf : GraphColoring.GraphColoringFeasible (n, T, 2) := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val ∈ S then 0 else 1) ?_⟩
    intro u v h
    rcases h.2 with h | h <;>
      rcases hcross _ ((List.take_sublist K cut).subset h) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      simp only at hu hv <;> simp [hu, hv]
  exact ⟨T, ht, List.length_take_of_le hlen, htw, htf⟩

private theorem accepts_complete {x : List Bool} {n K : ℕ} {E : Pairs}
    (hx : bitDecode x = some ((n, E, K) : MaxCutInstance)) (hw : WellFormed (n, E, K))
    (hf : SimpleMaxCutCoBipartiteFeasible (n, E, K)) :
    ∃ C T W V : Pairs, accepts n E K C T W V = true ∧
      (bitEncode (C, T, W, V)).length ≤ 213 * (x.length + 1) ^ 2 := by
  obtain ⟨he, hb, hk⟩ := hw
  obtain ⟨T, ht, hl, htw, htf⟩ := bipartite_of_cut he hf
  change 0 < K at hk
  have hn : 0 < n := by
    obtain ⟨e, h⟩ := List.exists_mem_of_length_pos (hk.trans_le hl.symm.le)
    exact Nat.zero_lt_of_lt (he.2 _ (ht.subset h)).1
  obtain ⟨W, hW, hWl, hWb⟩ := complete (n := n) (K := 2) (es := T) htw htf
  have hcolor : GraphColoring.GraphColoringFeasible (n, E, n) :=
    ⟨SimpleGraph.Coloring.mk id fun {_ _} h => h.ne⟩
  obtain ⟨C, hC, hCl, hCb⟩ := complete (show GraphColoring.WellFormed (n, E, n) from he) hcolor
  have hnb : n ≤ 2 * E.length + 2 := vertex_bound hb
  obtain ⟨col⟩ := hb
  let V : Pairs := (List.finRange n).map fun v => (v.val, (col v).val)
  have hVl : V.length = n := by simp [V]
  refine ⟨C, T, W, V, ?_, ?_⟩
  · simp only [accepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨hk, hC⟩, hW⟩, hl⟩, fun _ h => ht.subset h⟩,
      hn, ?_⟩, ?_⟩
    · simp only [V, List.map_map, Function.comp_def, List.map_coe_finRange_eq_range]
    · intro a ha
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
      refine ⟨(col u).isLt, fun b hb => ?_⟩
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
      simp only [compatible, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      by_cases huv : u.val = v.val
      · exact Or.inl (Or.inl (Or.inl huv))
      by_cases hcol : (col u).val = (col v).val
      · have hadj : (edgeGraph n E).Adj u v := by
          by_contra h
          exact col.valid ⟨fun h => huv (congrArg Fin.val h), h⟩ (Fin.ext hcol)
        exact hadj.2.imp_left (fun h => Or.inr h)
      · exact Or.inl (Or.inl (Or.inr hcol))
  · have hel : E.length ≤ x.length := decoded_middle_list_length_le hx
    have htl := ht.length_le
    have bound (L : Pairs) (hl : L.length ≤ 2 * (x.length + 1))
        (hb : ∀ p ∈ L, p.1 < 2 * (x.length + 1) ∧ p.2 < 2 * (x.length + 1)) :
        (bitEncode L).length ≤ 30 * (x.length + 1) ^ 2 := by
      apply (witness_length_le L _ hb).trans
      apply (Nat.mul_le_mul_right _ hl).trans
      nlinarith
    have bC := bound C (by omega) fun p h => by have := hCb p h; omega
    have bW := bound W (by omega) fun p h => by have := hWb p h; omega
    have bT := bound T (by omega) fun p h => by
      have hp := he.2 _ (ht.subset h)
      exact ⟨hp.1.trans_le (by change n ≤ _; omega), hp.2.1.trans_le (by change n ≤ _; omega)⟩
    have bV := bound V (by omega) fun p h => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
      exact ⟨v.isLt.trans_le (by omega), (col v).isLt.trans_le (by omega)⟩
    change (delimit (bitEncode C) ++ (delimit (bitEncode T) ++
      (delimit (bitEncode W) ++ bitEncode V))).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith

/-! ### Reading the certificate on arbitrary encodings -/

private abbrev Word := List Bool

/-- Read the first frame and the remaining suffix of a bit string as binary naturals. -/
@[expose] public def coords (p : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

/-- When a bit string decodes to a pair of naturals, `coords` returns that pair. -/
public theorem coords_eq {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) : coords p = a :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

/-- Search the frames of `E` for a payload with the same ordered coordinates as `p`. -/
@[expose] public def occurs (E p : List Bool) : Bool :=
  anyF (fun t e => decide (coords t = coords e)) p E

/-- If `E` decodes to a list of pairs, `occurs E p` tests membership of `coords p` in it. -/
public theorem occurs_eq {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (p : List Bool) :
    occurs E p = decide (coords p ∈ es) := by
  unfold occurs
  rw [anyF_decode (Q := fun e => decide (coords p = e)) hE
    (fun _ _ h => by rw [coords_eq h])]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

private def compatibleRaw (ctx b : Word) : Bool :=
  let a := firstFrame ctx
  let E := afterFrame ctx
  decide ((coords a).1 = (coords b).1) || !decide ((coords a).2 = (coords b).2) ||
    occurs E (delimit (firstFrame a) ++ firstFrame b) ||
    occurs E (delimit (firstFrame b) ++ firstFrame a)

private def rowRaw (ctx a : Word) : Bool :=
  decide ((coords a).2 < 2) && allF compatibleRaw (delimit a ++ firstFrame ctx) (afterFrame ctx)

private theorem rows_eq {E V : Word} {es vs : Pairs} (he : bitDecode E = some es)
    (hv : bitDecode V = some vs) : allF rowRaw (delimit E ++ V) V =
      vs.all fun a => decide (a.2 < 2) && vs.all (compatible es a) := by
  refine allF_decode hv fun a u ha => ?_
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, coords_eq ha]
  congr 1
  refine allF_decode hv fun b v hb => ?_
  rw [← coords_eq ha, ← coords_eq hb]
  simp only [compatibleRaw, compatible, firstFrame_delimit, afterFrame_delimit, occurs_eq he,
    coords]
  rfl

/-- Concatenate two decoded lists, optionally skipping the first record of the left one. -/
private theorem splice {α : Type} [BitstringEncoding α] {x y : Word} {xs ys : List α}
    (hx : bitDecode x = some xs) (hy : bitDecode y = some ys) :
    bitDecode (x ++ y) = some (xs ++ ys) ∧
      bitDecode (afterFrame x ++ y) = some (xs.tail ++ ys) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hxb : x = (bs.map delimit).flatten := blocks_decode_sound hb
  rw [hxb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hx hb hxb hm
  induction hf with
  | nil => simpa using hy
  | cons h _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit,
      decode_list_delimit, h, Option.bind_some, List.tail_cons, List.cons_append]
    simp [ih.1]

private def ordered (N V : Word) : Bool :=
  all2 (fun _ a b => decide ((coords a).1 < (coords b).1)) [] V
    (afterFrame V ++ delimit (delimit N))

private theorem ordered_eq {N V : Word} {n : ℕ} {vs : Pairs}
    (hn : bitDecode N = some n) (hv : bitDecode V = some vs) :
    (frameCountEq N V && ordered N V) =
      (decide (0 < n) && decide (vs.map Prod.fst = List.range n)) := by
  have hs : bitDecode (α := Pairs) (delimit (delimit N)) = some [(n, 0)] := by
    have h : bitDecode (α := ℕ × ℕ) (delimit N ++ []) = some (n, 0) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
        Option.bind_some, hn]
      rfl
    rw [List.append_nil] at h
    rw [← List.append_nil (delimit (delimit N)), decode_list_delimit, h]
    rfl
  unfold ordered
  rw [frameCountEq_decode hv, Option.some.inj hn,
    all2_decode (Q := fun a b => decide (a.1 < b.1)) hv (splice hv hs).2
      (fun _ _ _ _ ha hb => by simp only [coords_eq ha, coords_eq hb]), Bool.eq_iff_iff]
  -- The terminal row bounds all keys. With the length test this forces the exact range.
  cases vs with
  | nil => simp; omega
  | cons a as' =>
    let keys := (a :: as').map Prod.fst
    have chain : (keys ++ [n]).IsChain (· < ·) ↔
        ((a :: as').zip (as' ++ [(n, 0)])).all (fun p => decide (p.1.1 < p.2.1)) = true := by
      have hm : ((a :: as') ++ [(n, 0)]).map Prod.fst = keys ++ [n] := by simp [keys]
      rw [← hm, List.isChain_map, List.isChain_cons_append_singleton_iff_forall₂,
        List.forall₂_iff_zip]
      simp
    simp only [List.tail_cons, Bool.and_eq_true, decide_eq_true_eq, ← chain]
    have hl : keys.length = (a :: as').length := List.length_map Prod.fst
    constructor
    · rintro ⟨hlen, -, hchain⟩
      obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp (List.isChain_iff_pairwise.mp hchain)
      have heq : keys.toFinset = Finset.range n := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          exact Finset.mem_range.mpr (hb u (List.mem_toFinset.mp hu) n (by simp))
        · rw [List.toFinset_card_of_nodup (hp.imp ne_of_lt), Finset.card_range, hl, hlen]
      refine ⟨by simp at hlen; omega, hp.eq_of_mem_iff List.pairwise_lt_range ?_⟩
      intro u
      rw [← List.mem_toFinset, heq, Finset.mem_range, List.mem_range]
    · rintro ⟨-, hkeys⟩
      change keys = List.range n at hkeys
      refine ⟨by rw [← hl, hkeys, List.length_range], by simp, ?_⟩
      rw [hkeys, ← List.range_succ]
      exact List.pairwise_lt_range.isChain

private def fields (N E K C T W V : Word) : Bool :=
  decide (decodeNat [] < decodeNat K) && gcCheck (delimit N ++ (delimit E ++ N)) C &&
    gcCheck (delimit N ++ (delimit T ++ bitEncode (2 : ℕ))) W && frameCountEq K T &&
    allF occurs E T && (frameCountEq N V && ordered N V) && allF rowRaw (delimit E ++ V) V

private def verify (q : Word × Word) : Bool :=
  let x := q.1
  let w := q.2
  let r := afterFrame w
  let s := afterFrame r
  (bitDecode (α := MaxCutInstance) x).isSome && (bitDecode (α := Certificate) w).isSome &&
    fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame r) (firstFrame s) (afterFrame s)

private theorem verify_eq {x w : Word} {n K : ℕ} {es cs ts ws vs : Pairs}
    (hx : bitDecode x = some (n, es, K)) (hw : bitDecode w = some (cs, ts, ws, vs)) :
    verify (x, w) = accepts n es K cs ts ws vs := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hc, hs⟩ := decode_pair_fields hw
  obtain ⟨ht, hu⟩ := decode_pair_fields hs
  obtain ⟨hw', hv⟩ := decode_pair_fields hu
  have hsub : allF occurs (firstFrame (afterFrame x)) (firstFrame (afterFrame w)) =
      ts.all (fun e => decide (e ∈ es)) :=
    allF_decode ht fun _ _ h => by rw [occurs_eq he, coords_eq h]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, gcCheck,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, hn, he, ht,
    bitDecode_bitEncode, Option.bind_some, Option.map_some, hc, hw', frameCountEq_decode ht,
    hsub, ordered_eq hn hv, rows_eq he hv, Option.some.inj hk, accepts]
  rfl

/-! ### Polynomial time on the actual bit strings -/

/-- Searching for an ordered pair with `occurs` takes polynomial time when both bit-string
arguments are computed in polynomial time from the same bit string. -/
public theorem polyOccurs {E p : List Bool → List Bool} (he : IsPolyTime E) (hp : IsPolyTime p) :
    IsPolyTime fun z => occurs (E z) (p z) := by
  unfold occurs
  refine polyAnyF ?_ hp he
  simp only [coords, Prod.ext_iff, Bool.decide_and]
  exact combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))

private theorem polyRow : IsPolyTime fun z => rowRaw (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have a := f.comp f
  have b := r.comp f
  have e := f.comp r
  have hc : IsPolyTime fun z => compatibleRaw (firstFrame z) (afterFrame z) :=
    combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq (a.comp f) b)
      (polyNotB (polyNatEq (a.comp r) (r.comp r)))) (polyOccurs e (polyPack (a.comp f) b)))
      (polyOccurs e (polyPack b (a.comp f)))
  exact combine Bool.and (polyNatLt (r.comp r) (polyConst (bitEncode (2 : ℕ))))
    (polyAllF hc (polyPack r a) e)

private theorem polyFields {N E K C T W V : Word → Word} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hk : IsPolyTime K) (hc : IsPolyTime C) (ht : IsPolyTime T)
    (hw : IsPolyTime W) (hv : IsPolyTime V) :
    IsPolyTime fun z => fields (N z) (E z) (K z) (C z) (T z) (W z) (V z) := by
  have g := (polyPair (polyPack hn (polyPack he hn)) hc).comp isPolyTime_gcCheck
  have t := (polyPair (polyPack hn (polyPack ht (polyConst (bitEncode (2 : ℕ))))) hw).comp
    isPolyTime_gcCheck
  have sub := polyAllF (P := occurs) (polyOccurs polyFirstFrame polyAfterFrame) he ht
  have ord : IsPolyTime fun z => ordered (N z) (V z) := by
    refine polyAll2 ?_ (polyConst []) hv (polyAppend (hv.comp polyAfterFrame)
      ((hn.comp polyDelimit).comp polyDelimit))
    exact polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have edges := combine Bool.and (combine Bool.and (polyNatLt (polyConst []) hk) g) t
  have selected := combine Bool.and (combine Bool.and edges (polyFrameCountEq hk ht)) sub
  exact combine Bool.and (combine Bool.and selected
    (combine Bool.and (polyFrameCountEq hn hv) ord)) (polyAllF polyRow (polyPack he hv) hv)

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have r := w.comp polyAfterFrame
  have s := r.comp polyAfterFrame
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have cert := polyDecodable_prod pairs (polyDecodable_prod pairs (polyDecodable_prod pairs pairs))
  have body := polyFields (x.comp polyFirstFrame) ((x.comp polyAfterFrame).comp polyFirstFrame)
    ((x.comp polyAfterFrame).comp polyAfterFrame) (w.comp polyFirstFrame) (r.comp polyFirstFrame)
    (s.comp polyFirstFrame) (s.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) body) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **SIMPLE MAX CUT on co-bipartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutCoBipartite_mem_NP :
    simpleMaxCutCoBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 213 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [simpleMaxCutCoBipartiteDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [simpleMaxCutCoBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, T, W, V, h, hl⟩ := accepts_complete hx hw hf
      exact ⟨bitEncode (C, T, W, V), by simpa using hl,
        (verify_eq hx (bitDecode_bitEncode (C, T, W, V))).trans h⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        obtain ⟨C, T, W, V⟩ := c
        exact accepts_sound ((verify_eq hx hw).symm.trans h)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite
