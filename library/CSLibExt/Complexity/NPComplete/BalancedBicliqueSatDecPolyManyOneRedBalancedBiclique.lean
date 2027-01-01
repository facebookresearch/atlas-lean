/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BalancedBicliqueDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Fin

/-!
# SAT reduces to BALANCED BICLIQUE

`satDec_polyManyOneRed_balancedBiclique` uses CLIQUE. For a clique of size `k` on
`n` vertices, set the common size to `n + 1 + k²`. The left part has `k` extra
vertices. On the right, one row of `n + 1` universal vertices supplements the
ordered pairs of original vertices. A pair avoids its two endpoints on the left,
and increasing pairs require an edge. Thus all ordered pairs of the omitted
vertices must be present to fill the right side.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BalancedBiclique

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

section Helpers

private abbrev Word := List Bool
private abbrev Links := List (ℕ × ℕ)

private def code (p : ℕ) (e : ℕ × ℕ) := p + ((p + 1) * e.1 + e.2)

private def count (p : ℕ) := p + (p + 1) * (p + 1)

private def test (p n : ℕ) (es : Links) (a u v : ℕ) : Bool :=
  (decide (p ≤ u) && decide (v ≤ n)) ||
    (decide (u + 1 ≤ n) && decide (v + 1 ≤ n) && !decide (a = u) && !decide (a = v) &&
      (decide (v ≤ u) || decide ((u, v) ∈ es)))

private def links (p n : ℕ) (es : Links) : Links :=
  let r := List.range (p + 1)
  (((List.range p) ×ˢ (r ×ˢ r)).filter fun t => test p n es t.1 t.2.1 t.2.2).map
    fun t => (t.1, code p t.2)

private def build (p n K : ℕ) (es : Links) : BalancedBicliqueInstance :=
  (count p, links p n es, K)

variable {p n k K : ℕ}

private theorem uniqueCode {e f : ℕ × ℕ} (he : e.2 ≤ p) (hf : f.2 ≤ p)
    (h : code p e = code p f) : e = f := by
  have eq := Nat.add_left_cancel h
  have hd := (Nat.div_mod_unique (Nat.succ_pos p)).mpr
    (And.intro (Nat.add_comm e.2 ((p + 1) * e.1)) (Nat.lt_succ_of_le he))
  rw [eq] at hd
  have hf' := (Nat.div_mod_unique (Nat.succ_pos p)).mpr
    (And.intro (Nat.add_comm f.2 ((p + 1) * f.1)) (Nat.lt_succ_of_le hf))
  exact Prod.ext (hd.1.symm.trans hf'.1) (hd.2.symm.trans hf'.2)

private theorem link_iff {es : Links} {a b : ℕ} :
    (a, b) ∈ links p n es ↔ a < p ∧ ∃ e : ℕ × ℕ, e.1 ≤ p ∧ e.2 ≤ p ∧
      code p e = b ∧ test p n es a e.1 e.2 := by
  simp only [links, List.mem_map, List.mem_filter, List.mem_product, List.mem_range,
    Nat.lt_succ_iff, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, u, v, ⟨⟨hx, hu, hv⟩, ht⟩, rfl, rfl⟩
    exact ⟨hx, u, v, hu, hv, rfl, ht⟩
  · rintro ⟨ha, u, v, hu, hv, rfl, ht⟩
    exact ⟨a, u, v, ⟨⟨ha, hu, hv⟩, ht⟩, rfl, rfl⟩

private theorem bounds {es : Links} {a b : ℕ} (h : (a, b) ∈ links p n es) :
    a < p ∧ p ≤ b ∧ b < count p := by
  obtain ⟨ha, e, hu, hv, rfl, _⟩ := link_iff.mp h
  have : (p + 1) * (e.1 + 1) ≤ (p + 1) * (p + 1) :=
    Nat.mul_le_mul_left (p + 1) (Nat.succ_le_succ hu)
  rw [Nat.mul_succ] at this
  unfold count code
  omega

private theorem valid {es : Links} : WellFormed (build p n K es) := by
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map_on _ ((List.nodup_range.product
      (List.nodup_range.product List.nodup_range)).filter _)
    rintro ⟨a, u, v⟩ hx ⟨b, w, z⟩ hy h
    simp only [List.mem_filter, List.mem_product, List.mem_range, Nat.lt_succ_iff] at hx hy
    exact Prod.ext (Prod.mk.inj h).1 (uniqueCode hx.1.2.2 hy.1.2.2 (Prod.mk.inj h).2)
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hc⟩ := bounds (show (a, b) ∈ links p n es from hab)
    exact ⟨(ha.trans_le hb).trans hc, hc, (ha.trans_le hb).ne,
      fun h => hb.not_gt (bounds (show (b, a) ∈ links p n es from h)).1⟩

private theorem oriented {es : Links} (h : BalancedBicliqueFeasible (build p n K es)) (hK : 0 < K) :
    ∃ A B : Finset ℕ, A.card = K ∧ B.card = K ∧ ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ links p n es := by
  obtain ⟨X, Y, hx, hy, _, hxy⟩ := h
  let A := X.map Fin.valEmbedding
  let B := Y.map Fin.valEmbedding
  have ha : A.card = K := (Finset.card_map _).trans hx
  have hb : B.card = K := (Finset.card_map _).trans hy
  have cross (a) (h₁ : a ∈ A) (b) (h₂ : b ∈ B) :
      (a, b) ∈ links p n es ∨ (b, a) ∈ links p n es := by
    obtain ⟨x, h₃, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨y, h₄, rfl⟩ := Finset.mem_map.mp h₂
    exact (hxy x h₃ y h₄).2
  obtain ⟨x, hx'⟩ := Finset.card_pos.mp (ha.symm ▸ hK : 0 < A.card)
  by_cases hl : x < p
  · refine ⟨A, B, ha, hb, fun a h₁ b h₂ => ?_⟩
    have h := (cross x hx' b h₂).resolve_right fun e => hl.not_ge (bounds e).2.1
    exact (cross a h₁ b h₂).resolve_right fun e => (bounds e).1.not_ge (bounds h).2.1
  · refine ⟨B, A, hb, ha, fun b h₂ a h₁ => ?_⟩
    have h := (cross x hx' b h₂).resolve_left fun e => hl (bounds e).1
    exact (cross a h₁ b h₂).resolve_left fun e => (bounds h).1.not_ge (bounds e).2.1

private def pool (p n : ℕ) (S : Finset ℕ) :=
  (S ×ˢ S) ∪ ({p} ×ˢ Finset.range (n + 1) : Finset (ℕ × ℕ))

private theorem poolFacts {S : Finset ℕ} (hs : S ⊆ Finset.range p) (hn : n ≤ p) :
    ((pool p n S).image (code p)).card = n + 1 + S.card * S.card ∧
    ∀ e ∈ pool p n S, e.1 ≤ p ∧ e.2 ≤ p := by
  have aux (e) (he : e ∈ pool p n S) : e.1 ≤ p ∧ e.2 ≤ p := by
    simp only [pool, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range] at he
    rcases he with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨(Finset.mem_range.mp (hs h)).le, (Finset.mem_range.mp (hs h')).le⟩
    · omega
  refine ⟨?_, aux⟩
  rw [Finset.card_image_of_injOn (fun e he f hf => uniqueCode (aux e he).2 (aux f hf).2)]
  unfold pool
  rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
    Finset.card_singleton, Finset.card_range, one_mul, Nat.add_comm]
  apply Finset.disjoint_left.mpr
  intro e h h'
  exact (Finset.mem_range.mp (hs (Finset.mem_product.mp h).1)).ne
    (Finset.mem_singleton.mp (Finset.mem_product.mp h').1)

private theorem test_iff {es : Links} {a u v : ℕ} :
    test p n es a u v ↔ (p ≤ u ∧ v ≤ n) ∨
      (u < n ∧ v < n ∧ a ≠ u ∧ a ≠ v ∧ (v ≤ u ∨ (u, v) ∈ es)) := by
  simp [test, and_assoc]

private theorem forward {es : Links} (hn : n ≤ p) (hp : p = K + k)
    (hK : K = n + 1 + k * k) (S : Finset ℕ) (hs : ∀ i ∈ S, i < n) (hc : S.card = k)
    (he : ∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ es) :
    BalancedBicliqueFeasible (build p n K es) := by
  have sub : S ⊆ Finset.range p := fun i hi => Finset.mem_range.mpr ((hs i hi).trans_le hn)
  obtain ⟨size, small⟩ := poolFacts sub hn
  let A := Finset.range p \ S
  let B := (pool p n S).image (code p)
  have left (a) (ha : a ∈ A) : a < p :=
    Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
  have cross (a) (ha : a ∈ A) (b) (hb : b ∈ B) : (a, b) ∈ links p n es := by
    obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hu, hv⟩ := small _ h
    refine link_iff.mpr ⟨left a ha, (u, v), hu, hv, rfl, test_iff.mpr ?_⟩
    simp only [pool, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨rfl, h₂⟩
    · have out := (Finset.mem_sdiff.mp ha).2
      exact Or.inr ⟨hs u h₁, hs v h₂, fun h => out (h.symm ▸ h₁),
        fun h => out (h.symm ▸ h₂), or_iff_not_imp_left.mpr fun h =>
          he u h₁ v h₂ (lt_of_not_ge h)⟩
    · exact Or.inl ⟨le_rfl, Nat.le_of_lt_succ h₂⟩
  have ca : A.card = K := by
    unfold A
    rw [Finset.card_sdiff_of_subset sub, Finset.card_range, hc, hp,
      Nat.add_sub_cancel]
  have cb : B.card = K := by simpa only [hc, ← hK] using size
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have la (a) (ha : a ∈ A) : a < count p := (left a ha).trans_le (Nat.le_add_right _ _)
  have lb (b) (hb : b ∈ B) : b < count p := (bounds (cross x hx b hb)).2.2
  refine ⟨A.attachFin la, B.attachFin lb, (Finset.card_attachFin _ _).trans ca,
    (Finset.card_attachFin _ _).trans cb, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro a ha hb
    have h := cross a.val ((Finset.mem_attachFin la).mp ha) a.val ((Finset.mem_attachFin lb).mp hb)
    exact (bounds h).1.not_ge (bounds h).2.1
  · intro a ha b hb
    have h := cross a.val ((Finset.mem_attachFin la).mp ha) b.val ((Finset.mem_attachFin lb).mp hb)
    exact ⟨fun e => (lt_of_lt_of_le (bounds h).1 (bounds h).2.1).ne (congrArg Fin.val e),
      Or.inl h⟩

private theorem backward {es : Links} (hn : n ≤ p) (hp : p = K + k)
    (hK : K = n + 1 + k * k) (h : BalancedBicliqueFeasible (build p n K es)) :
    ∃ S : Finset ℕ, (∀ i ∈ S, i < n) ∧ S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ es := by
  obtain ⟨A, B, ha, hb, cross⟩ := oriented h (by omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have sub : A ⊆ Finset.range p :=
    fun a h₁ => Finset.mem_range.mpr (bounds (cross a h₁ y hy)).1
  let S := Finset.range p \ A
  have sc : S.card = k := by
    unfold S
    rw [Finset.card_sdiff_of_subset sub, Finset.card_range, ha, hp, Nat.add_sub_cancel_left]
  have ss : S ⊆ Finset.range p := Finset.sdiff_subset
  obtain ⟨size, small⟩ := poolFacts ss hn
  have full : B = (pool p n S).image (code p) := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [size, sc, hb, hK])
    intro b h₁
    obtain ⟨_, e, hu, hv, eq, ht⟩ := link_iff.mp (cross x hx b h₁)
    refine Finset.mem_image.mpr ⟨e, ?_, eq⟩
    by_cases hl : p ≤ e.1
    · have hvn : e.2 ≤ n := by
        rcases test_iff.mp ht with h' | h'
        · exact h'.2
        · exact h'.2.1.le
      exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr (le_antisymm hu hl), Finset.mem_range.mpr (by omega)⟩)
    · have avoid (a) (ha' : a ∈ A) : a ≠ e.1 ∧ a ≠ e.2 := by
        obtain ⟨_, f, _, hf, eq', ht'⟩ := link_iff.mp (cross a ha' b h₁)
        obtain rfl := uniqueCode hf hv (eq'.trans eq.symm)
        have h' := (test_iff.mp ht').resolve_left (fun h'' => hl h''.1)
        exact ⟨h'.2.2.1, h'.2.2.2.1⟩
      have h' := (test_iff.mp ht).resolve_left (fun h'' => hl h''.1)
      exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge hl),
          fun hm => (avoid _ hm).1 rfl⟩, Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (h'.2.1.trans_le hn), fun hm => (avoid _ hm).2 rfl⟩⟩)
  have pair (u) (hu : u ∈ S) (v) (hv : v ∈ S) : u < n ∧ (v ≤ u ∨ (u, v) ∈ es) := by
    have hm : (u, v) ∈ pool p n S :=
      Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hu, hv⟩)
    have mem : code p (u, v) ∈ B := full.symm ▸ Finset.mem_image_of_mem _ hm
    obtain ⟨_, e, _, he, eq, ht⟩ := link_iff.mp (cross x hx _ mem)
    have eq' := uniqueCode he (small _ hm).2 eq
    subst e
    have ht' := (test_iff.mp ht).resolve_left fun h' =>
      (Finset.mem_range.mp (ss hu)).not_ge h'.1
    exact ⟨ht'.1, ht'.2.2.2.2⟩
  exact ⟨S, fun i hi => (pair i hi i hi).1, sc, fun u hu v hv hlt =>
    (pair u hu v hv).2.resolve_left hlt.not_ge⟩

private theorem graph_correct {bits : Word} (h : bits.length = (pairs n).length)
    (hp : p = K + k) (hK : K = n + 1 + k * k) :
    cliqueDec (encodeKG k n bits) =
      balancedBicliqueDec (bitEncode (build p n K (edgesOfBits n bits))) := by
  have hn : n ≤ p := by omega
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right h, exists_natClique_iff]
  simp only [balancedBicliqueDec, bitDecode_bitEncode, decide_eq_true_eq, valid, true_and]
  constructor
  · rintro ⟨s, hs, hc, adj⟩
    exact forward hn hp hK s hs hc fun u hu v hv lt =>
      (mem_edges h lt (hs v hv)).mpr (adj u hu v hv lt)
  · intro hb
    obtain ⟨s, hs, hc, adj⟩ := backward hn hp hK hb
    exact ⟨s, hs, hc, fun u hu v hv lt => (mem_edges h lt (hs v hv)).mp (adj u hu v hv lt)⟩

-- Polynomial-time counters are represented by strings of zeroes.
private def Tally (f : Word → ℕ) := IsPolyTime fun x => List.replicate (f x) false


private theorem Tally.plus {f g : Word → ℕ} (hf : Tally f) (hg : Tally g) :
    Tally fun x => f x + g x := by
  simpa only [Tally, List.replicate_add] using polyAppend hf hg

private theorem Tally.next {f : Word → ℕ} (hf : Tally f) : Tally fun x => f x + 1 :=
  hf.plus (g := fun _ => 1) (polyConst [false])

private theorem Tally.shift {f : Word → ℕ} (hf : Tally f) : Tally fun x => f (afterFrame x) :=
  polyAfterFrame.comp hf

private theorem Tally.times {f g : Word → ℕ} (hf : Tally f) (hg : Tally g) :
    Tally fun x => f x * g x := by
  have aux (a b : ℕ) : (List.range a).flatMap (fun _ => List.replicate b false) =
      List.replicate (a * b) false := by
    induction a with
    | zero => simp
    | succ i ih => simp [List.range_succ, ih, Nat.succ_mul]
  simpa only [Tally, aux] using polyFlatMapRange (n := f)
    (f := fun x _ => List.replicate (g x) false) hf hg.shift

private theorem Tally.cmp {f g : Word → ℕ} (hf : Tally f) (hg : Tally g) :
    IsPolyTime fun x => decide (f x ≤ g x) := by
  have h := (polyPair hg hf).comp polyLengthLe
  simpa only [Function.comp_def, List.length_replicate] using h

private theorem indexTime : Tally fun x => (firstFrame x).length := by
  simpa only [Tally, Polynomial.eval_X, Function.comp_def] using
    polyFirstFrame.comp (polySize Polynomial.X)

-- The CLIQUE converter exposes both the edge list and the binary threshold.
private theorem splitFields (a : ℕ) (es : Links) (b c : ℕ) :
    let y := afterFrame (bitEncode (a, es, b, c))
    firstFrame y = bitEncode es ∧ firstFrame (afterFrame y) = bitEncode b := by
  change let y := afterFrame (delimit (bitEncode a) ++
    (delimit (bitEncode es) ++ (delimit (bitEncode b) ++ bitEncode c)))
         firstFrame y = bitEncode es ∧ firstFrame (afterFrame y) = bitEncode b
  simp

private theorem Tally.encode {f : Word → ℕ} (hf : Tally f) :
    IsPolyTime fun x => bitEncode (f x) := by
  have ones : IsPolyTime fun x => List.replicate (f x) true := by
    have h := polyFlatMapRange (n := f) (f := fun _ _ => [true]) hf (polyConst [true])
    have aux (i : ℕ) : (List.range i).flatMap (fun _ => [true]) = List.replicate i true := by
      induction i with
      | zero => rfl
      | succ i ih => simp [List.range_succ, ih, List.replicate_succ']
    simpa only [aux] using h
  have emptyGraph : IsPolyTime fun x => encodeKG (f x) 0 [] :=
    polyAppend ones (polyConst [false, false])
  have output := (emptyGraph.comp isPolyTime_cliqueToDensest).comp polyAfterFrame
  convert output.comp (polyAfterFrame.comp polyFirstFrame) using 2 with x
  simp only [Function.comp_apply, cliqueToDensest, decodeKG_encodeKG, show pairs 0 = [] from rfl,
    List.length_nil, ↓reduceIte]
  exact (splitFields 0 (edgesOfBits 0 []) (f x) _).2.symm

private theorem Tally.neq {f g : Word → ℕ} (hf : Tally f) (hg : Tally g) :
    IsPolyTime fun x => !decide (f x = g x) := by
  have h := polyNotB (polyNatEq hf.encode hg.encode)
  simpa only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat] using h

private def readEdge (x : Word) :=
  (Computability.decodeNat (firstFrame x), Computability.decodeNat (afterFrame x))

private theorem readEdge_spec {x : Word} {e : ℕ × ℕ} (h : bitDecode x = some e) :
    readEdge x = e := by
  obtain ⟨hl, hr⟩ := decode_pair_fields (a := e.1) (b := e.2) h
  exact Prod.ext (Option.some.inj hl) (Option.some.inj hr)

private theorem lookupTime {f g : Word → ℕ} {es : Word → Links}
    (he : IsPolyTime fun x => bitEncode (es x))
    (hf : Tally f) (hg : Tally g) : IsPolyTime fun x => decide ((f x, g x) ∈ es x) := by
  let matchEdge (x y : Word) := decide ((readEdge x).1 = (readEdge y).1) &&
    decide ((readEdge x).2 = (readEdge y).2)
  have cmp : IsPolyTime fun x => matchEdge (firstFrame x) (afterFrame x) := by
    apply IsPolyTime.combine (· && ·)
    · exact polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)
    · exact polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)
  have key : IsPolyTime fun x => bitEncode (f x, g x) := polyPack hf.encode hg.encode
  convert polyAnyF cmp key he using 2 with x
  have eq := anyF_decode (P := matchEdge) (c := bitEncode (f x, g x))
    (Q := fun e => decide ((f x, g x) = e)) (bitDecode_bitEncode (es x))
    (fun _ _ h => by
      apply Bool.eq_iff_iff.mpr
      simp [matchEdge, readEdge_spec h, readEdge_spec (bitDecode_bitEncode _), Prod.ext_iff])
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem testTime {es : Word → Links} {m r a u v : Word → ℕ}
    (he : IsPolyTime fun x => bitEncode (es x)) (hm : Tally m) (hr : Tally r)
    (ha : Tally a) (hu : Tally u) (hv : Tally v) :
    IsPolyTime fun x => test (m x) (r x) (es x) (a x) (u x) (v x) := by
  have row := IsPolyTime.combine (· && ·) (hm.cmp hu) (hv.cmp hr)
  have real := IsPolyTime.combine (· && ·) (hu.next.cmp hr) (hv.next.cmp hr)
  have avoid := IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (· && ·) real (ha.neq hu)) (ha.neq hv)
  have allowed := IsPolyTime.combine (· || ·) (hv.cmp hu) (lookupTime he hu hv)
  exact IsPolyTime.combine (· || ·) row (IsPolyTime.combine (· && ·) avoid allowed)

private theorem emitList {α : Type} (l : List α) (keep : α → Bool) (edge : α → ℕ × ℕ) :
    bitEncode ((l.filter keep).map edge) =
      l.flatMap fun i => if keep i then delimit (bitEncode (edge i)) else [] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : keep i <;> simp only [List.filter_cons, h, List.flatMap_cons, Bool.false_eq_true,
      ↓reduceIte, List.nil_append, List.map_cons]
    · exact ih
    · exact congrArg (delimit (bitEncode (edge i)) ++ ·) ih

private theorem linksTime {f g : Word → ℕ} {es : Word → Links}
    (he : IsPolyTime fun x => bitEncode (es x))
    (hf : Tally f) (hg : Tally g) :
    IsPolyTime fun x => bitEncode (links (f x) (g x) (es x)) := by
  simp only [links, emitList, SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]
  apply polyFlatMapRange hf
  apply polyFlatMapRange hf.next.shift
  apply polyFlatMapRange hf.next.shift.shift
  have hp := hf.shift.shift.shift
  have hq := hg.shift.shift.shift
  have h := testTime (es := fun x => es (afterFrame (afterFrame (afterFrame x))))
    (polyAfterFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp he))) hp hq
    indexTime.shift.shift indexTime.shift indexTime
  have label := hp.plus ((hp.next.times indexTime.shift).plus indexTime)
  exact polyIte h ((polyPack indexTime.shift.shift.encode label.encode).comp polyDelimit)
    (polyConst [])

private def extract (x : Word) : Links :=
  match decodeKG x with
  | none => []
  | some (_, r, bs) => if bs.length = (pairs r).length then edgesOfBits r bs else []

private theorem extractTime : IsPolyTime fun x => bitEncode (extract x) := by
  have eq (x : Word) : firstFrame (afterFrame (cliqueToDensest x)) = bitEncode (extract x) := by
    unfold cliqueToDensest extract
    cases decodeKG x with
    | none => rfl
    | some t =>
      obtain ⟨i, j, bs⟩ := t
      dsimp only
      split
      · exact (splitFields j _ i _).1
      · rfl
  simpa only [Function.comp_def, eq] using
    (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame

-- Split a unary header into a zero counter and the remaining input.
private def parse (keep : Bool) := scan (fun (q b : Bool) =>
  (q && b, if q then (if keep && b then [false] else []) else if keep then [] else [b]))
  (fun _ => []) true

private theorem parse_spec (keep : Bool) (i : ℕ) (bs : Word) :
    parse keep (List.replicate i true ++ false :: bs) =
      if keep then List.replicate i false else bs := by
  unfold parse
  induction i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan, Bool.and_false,
      List.nil_append, Bool.false_eq_true, ↓reduceIte]
    induction bs with
    | nil => cases keep <;> rfl
    | cons b bs ih => cases keep <;> simp only [scan, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq, true_and] at ih ⊢ <;>
        exact ih
  | succ i ih =>
    cases keep <;> simp only [List.replicate_succ, List.cons_append, scan, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons.injEq, true_and] at ih ⊢ <;>
      exact ih

private def transform (x : Word) : Word :=
  let i := (parse true x).length
  let j := (parse true (parse false x)).length
  let size := j + 1 + i * i
  bitEncode (build (size + i) j size (extract x))

private theorem transformTime : IsPolyTime transform := by
  have len {z : Word → Word} (hz : IsPolyTime z) : Tally fun x => (z x).length := by
    simpa only [Tally, Function.comp_def, Polynomial.eval_X] using hz.comp (polySize Polynomial.X)
  have parseTime (b) : IsPolyTime (parse b) := polyScan _ _ _
  have hi := len (parseTime true)
  have hj := len ((parseTime false).comp (parseTime true))
  have hs := hj.next.plus (hi.times hi)
  have hl := hs.plus hi
  have total := hl.plus (hl.next.times hl.next)
  exact polyPack total.encode (polyPack (linksTime extractTime hl hj) hs.encode)

private theorem transform_spec (i j : ℕ) (bs : Word) (h : bs.length = (pairs j).length) :
    cliqueDec (encodeKG i j bs) = balancedBicliqueDec (transform (encodeKG i j bs)) := by
  unfold transform extract
  rw [decodeKG_encodeKG]
  simp only [h, ↓reduceIte, encodeKG, parse_spec, Bool.false_eq_true, List.length_replicate]
  exact graph_correct h rfl rfl

end Helpers

/-- **SAT reduces to BALANCED BICLIQUE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), BALANCED COMPLETE BIPARTITE SUBGRAPH; D. S. Johnson, "The NP- completeness
column" (1987). -/
public theorem satDec_polyManyOneRed_balancedBiclique :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec balancedBicliqueDec
    := by
  refine ⟨transform ∘ reduceClique, isPolyTime_reduceClique.comp transformTime, ?_⟩
  intro x
  rw [satDec_eq_cliqueDec_reduceClique]
  change cliqueDec (reduceClique x) = balancedBicliqueDec (transform (reduceClique x))
  unfold reduceClique
  split
  · exact transform_spec _ _ _ (by simp [cliqueBits])
  · exact transform_spec 1 0 [] rfl

end MetaMathlibExt.Complexity.NPComplete.BalancedBiclique
