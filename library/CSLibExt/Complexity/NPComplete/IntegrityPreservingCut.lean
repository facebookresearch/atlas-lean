/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegrityPreservingCutDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# 3SAT reduces to INTEGRITY PRESERVING CUT

INSTANCE: a graph `G = (V, E)` and disjoint subsets `U₁, U₂ ⊆ V`.
QUESTION: is there a partition of `V` into disjoint sets `V₁` and `V₂` such that, for each
`i ∈ {1, 2}`, `Uᵢ ⊆ Vᵢ` and the subgraph of `G` induced by `Vᵢ` is connected?

The instance encoding and `integrityPreservingCutDec` are in
`CSLibExt.Complexity.NPComplete.IntegrityPreservingCutDefs`; membership in NP is in
`CSLibExt.Complexity.NPComplete.IntegrityPreservingCutMemNP`.

`sat3Dec_polyManyOneRed_integrityPreservingCut` goes through 3-coloring. A free vertex
represents a choice of color. Red terminals require some choice at each vertex, and blue
terminals forbid a common choice across an edge. Each side has a hub joined to all choices.
Luby's transformation from 3SAT, which Johnson cites as a private communication, was not
available, so this reduction does not follow it.

## References

* D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982),
  182-195, doi:10.1016/0196-6774(82)90018-9, problem [5] INTEGRITY PRESERVING CUT (reference:
  M. Luby, private communication; transformation from 3SAT).
* P. van 't Hof, D. Paulusma and G. J. Woeginger, "Partitioning graphs into connected parts",
  Theoretical Computer Science 410 (2009), 4834-4843, doi:10.1016/j.tcs.2009.06.028. They study
  the problem as 2-DISJOINT CONNECTED SUBGRAPHS and prove it NP-complete, even when `|U₁| = 2`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut

section Helpers

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory

private abbrev Edge := ℕ × ℕ

private def star (t : ℕ) (xs : List ℕ) := xs.map (Prod.mk t)

private def cut (f N : ℕ) (r b : List ℕ) (a : ℕ → List ℕ) : IntegrityPreservingCutInstance :=
  (N, (f :: (f + 1) :: (r ++ b)).flatMap (fun t => star t (a t)), f :: r, (f + 1) :: b)

private structure Layout (f N : ℕ) (r b : List ℕ) (a : ℕ → List ℕ) : Prop where
  size : f + 1 < N
  unique : (r ++ b).Nodup
  cover : ∀ t, t ∈ r ++ b ↔ f + 2 ≤ t ∧ t < N
  rows : ∀ t, f ≤ t → t < N → (a t).Nodup ∧ ∀ x ∈ a t, x < f
  hubs : a f = List.range f ∧ a (f + 1) = List.range f

variable {f N : ℕ} {r b : List ℕ} {a : ℕ → List ℕ}

private theorem terminals (h : Layout f N r b a) (t : ℕ) :
    t ∈ f :: (f + 1) :: (r ++ b) ↔ f ≤ t ∧ t < N := by
  have := h.size
  simp only [List.mem_cons, h.cover]
  omega

private theorem edges (h : Layout f N r b a) (t x : ℕ) :
    (t, x) ∈ (cut f N r b a).2.1 ↔ (f ≤ t ∧ t < N) ∧ x ∈ a t := by
  simp only [cut, List.mem_flatMap, terminals h, star, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ht, _, hx, rfl, rfl⟩
    exact ⟨ht, hx⟩
  · exact fun ⟨ht, hx⟩ => ⟨t, ht, x, hx, rfl, rfl⟩

private theorem valid (h : Layout f N r b a) : WellFormed (cut f N r b a) := by
  have hs := h.size
  have hd : (f :: (f + 1) :: (r ++ b)).Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons, h.cover, h.cover]
    exact ⟨by omega, by omega, h.unique⟩
  have hr (t) (ht : t ∈ r) := (h.cover t).mp (List.mem_append_left _ ht)
  have hb (t) (ht : t ∈ b) := (h.cover t).mp (List.mem_append_right _ ht)
  refine ⟨List.nodup_flatMap.mpr ⟨?_, hd.imp ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hl, hu⟩ := (terminals h t).mp ht
    exact (h.rows t hl hu).1.map (by simp [Function.Injective])
  · intro t u htu
    simp [List.disjoint_left, star, Ne.symm htu]
  · rintro ⟨t, x⟩ he
    obtain ⟨⟨hl, hu⟩, hx⟩ := (edges h t x).mp he
    have := (h.rows t hl hu).2 x hx
    exact ⟨hu, by change x < N; omega, by change t ≠ x; omega,
      fun e => (Nat.not_le_of_lt this) ((edges h x t).mp e).1.1⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.lt_trans (Nat.lt_succ_self _) hs
    · exact (hr t ht).2
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hs
    · exact (hb t ht).2
  · intro t ht hu
    rcases List.mem_cons.mp ht with ht | ht <;> rcases List.mem_cons.mp hu with hu | hu
    · omega
    · have := hb t hu
      omega
    · have := hr t ht
      omega
    · exact (List.nodup_append.mp h.unique).2.2 t ht t hu rfl

private theorem adjacent (h : Layout f N r b a) (t x : Fin N) (ht : f ≤ t.val) :
    (Graph (cut f N r b a)).Adj t x ↔ x.val ∈ a t.val := by
  change (t ≠ x ∧ ((t.val, x.val) ∈ (cut f N r b a).2.1 ∨
    (x.val, t.val) ∈ (cut f N r b a).2.1)) ↔ _
  rw [edges h, edges h]
  constructor
  · rintro ⟨_, ⟨_, hx⟩ | ⟨⟨hx, hu⟩, he⟩⟩
    · exact hx
    · exact False.elim ((Nat.not_le_of_lt ((h.rows _ hx hu).2 _ he)) ht)
  · intro hx
    have := (h.rows _ ht t.isLt).2 _ hx
    exact ⟨fun e => by subst x; omega, .inl ⟨⟨ht, t.isLt⟩, hx⟩⟩

private theorem sideConnected (h : Layout f N r b a) (s : Set (Fin N)) (u : Fin N)
    (hu : u ∈ s) (hf : f ≤ u.val) (ha : a u.val = List.range f)
    (hit : ∀ t ∈ s, f ≤ t.val → t ≠ u → ∃ x : Fin N, x ∈ s ∧ x.val ∈ a t.val) :
    ((Graph (cut f N r b a)).induce s).Connected := by
  let G := (Graph (cut f N r b a)).induce s
  let root : s := ⟨u, hu⟩
  have spoke (x : s) (hx : x.val.val < f) : G.Adj root x :=
    (adjacent h u x.val hf).mpr (ha.symm ▸ List.mem_range.mpr hx)
  have reach (t : s) : G.Reachable root t := by
    by_cases ht : f ≤ t.val.val
    · by_cases e : t.val = u
      · exact (show t = root from Subtype.ext e) ▸ SimpleGraph.Reachable.rfl
      obtain ⟨x, hx, he⟩ := hit t.val t.property ht e
      have had : G.Adj t ⟨x, hx⟩ := (adjacent h _ x ht).mpr he
      exact (spoke ⟨x, hx⟩ ((h.rows _ ht t.val.isLt).2 _ he)).reachable.trans had.symm.reachable
    · exact (spoke t (by omega)).reachable
  have : Nonempty s := ⟨root⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

private theorem sideHit (h : Layout f N r b a) (s : Set (Fin N))
    (hc : ((Graph (cut f N r b a)).induce s).Connected)
    (u t : Fin N) (hu : u ∈ s) (ht : t ∈ s) (hne : u ≠ t) (hf : f ≤ t.val) :
    ∃ x : Fin N, x ∈ s ∧ x.val ∈ a t.val := by
  have : Nontrivial s := ⟨⟨⟨u, hu⟩, ⟨t, ht⟩, fun e => hne (congrArg Subtype.val e)⟩⟩
  obtain ⟨x, hx⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨t, ht⟩
  exact ⟨x.val, x.property, (adjacent h t x.val hf).mp hx⟩

private theorem feasible (h : Layout f N r b a) :
    IntegrityPreservingCutFeasible (cut f N r b a) ↔
      ∃ P : ℕ → Prop, (∀ t ∈ r, ∃ x ∈ a t, P x) ∧ ∀ t ∈ b, ∃ x ∈ a t, ¬ P x := by
  classical
  have hs := h.size
  let u : Fin N := ⟨f, by omega⟩
  let v : Fin N := ⟨f + 1, hs⟩
  have hr (t) (ht : t ∈ r) := (h.cover t).mp (List.mem_append_left _ ht)
  have hb (t) (ht : t ∈ b) := (h.cover t).mp (List.mem_append_right _ ht)
  constructor
  · rintro ⟨s, sr, sb, cr, cb⟩
    refine ⟨fun x => ∃ y : Fin N, y ∈ s ∧ y.val = x, ?_, ?_⟩
    · intro t ht
      obtain ⟨hl, hu⟩ := hr t ht
      obtain ⟨x, hx, he⟩ := sideHit h _ cr u ⟨t, hu⟩ (sr u (.head _))
        (sr _ (.tail _ ht)) (fun e => by have : f = t := congrArg Fin.val e; omega)
        (by change f ≤ t; omega)
      exact ⟨_, he, x, hx, rfl⟩
    · intro t ht
      obtain ⟨hl, hu⟩ := hb t ht
      obtain ⟨x, hx, he⟩ := sideHit h _ cb v ⟨t, hu⟩ (Finset.mem_compl.mpr (sb v (.head _)))
        (Finset.mem_compl.mpr (sb _ (.tail _ ht)))
        (fun e => by have : f + 1 = t := congrArg Fin.val e; omega) (by change f ≤ t; omega)
      refine ⟨_, he, ?_⟩
      rintro ⟨y, hy, e⟩
      exact Finset.mem_compl.mp hx (Fin.ext e ▸ hy)
  · rintro ⟨P, pr, pb⟩
    let s := Finset.univ.filter fun x : Fin N => x.val ∈ f :: r ∨ x.val < f ∧ P x.val
    have mem (x : Fin N) : x ∈ s ↔ x.val ∈ f :: r ∨ x.val < f ∧ P x.val := by simp [s]
    have blue (x : Fin N) (hx : x.val ∈ (f + 1) :: b) : x ∉ s := by
      have hd := (valid h).2.2.2.2
      have hf : f ≤ x.val := by
        rcases List.mem_cons.mp hx with e | e
        · omega
        · have := hb _ e
          omega
      exact fun e => ((mem x).mp e).elim (fun z => hd _ z hx) (fun z => by omega)
    refine ⟨s, fun x hx => (mem x).mpr (.inl hx), blue, ?_, ?_⟩
    · apply sideConnected h _ u ((mem u).mpr (.inl (.head _))) le_rfl h.hubs.1
      intro t ht hl ne
      have tr := ((mem t).mp ht).resolve_right (fun e => by omega)
      obtain ⟨x, hx, px⟩ := pr _ ((List.mem_cons.mp tr).resolve_left (fun e => ne (Fin.ext e)))
      have xf := (h.rows _ hl t.isLt).2 _ hx
      exact ⟨⟨x, by omega⟩, (mem _).mpr (.inr ⟨xf, px⟩), hx⟩
    · apply sideConnected h _ v (Finset.mem_compl.mpr (blue v (.head _))) (Nat.le_succ _) h.hubs.2
      intro t ht hl ne
      have tn := Finset.mem_compl.mp ht
      have tr : t.val ∉ f :: r := fun e => tn ((mem t).mpr (.inl e))
      rw [List.mem_cons, not_or] at tr
      have tv : t.val ≠ f + 1 := fun e => ne (Fin.ext e)
      have tb := (List.mem_append.mp ((h.cover t.val).mpr ⟨by omega, t.isLt⟩)).resolve_left tr.2
      obtain ⟨x, hx, px⟩ := pb _ tb
      have xf := (h.rows _ hl t.isLt).2 _ hx
      refine ⟨⟨x, by omega⟩, Finset.mem_compl.mpr fun e => ?_, hx⟩
      have z : x ∈ f :: r ∨ x < f ∧ P x := (mem _).mp e
      rcases z with z | z
      · rcases List.mem_cons.mp z with z | z
        · omega
        · have := hr _ z
          omega
      · exact px z.2

private def red (n : ℕ) := (List.range n).map fun i => 3 * n + 2 + i

private def blue (n m : ℕ) := (List.range m).flatMap fun j =>
  (List.range 3).map fun k => 4 * n + 2 + (3 * j + k)

private def row (n : ℕ) (e : ℕ → Edge) (t : ℕ) : List ℕ :=
  if t < 3 * n + 2 then List.range (3 * n)
  else if t < 4 * n + 2 then (List.range 3).map fun k => 3 * (t - (3 * n + 2)) + k
  else
    let d := t - (4 * n + 2)
    [3 * (e (d / 3)).1 + d % 3, 3 * (e (d / 3)).2 + d % 3]

private theorem redRow (n : ℕ) (e : ℕ → Edge) {i : ℕ} (hi : i < n) :
    row n e (3 * n + 2 + i) = (List.range 3).map fun k => 3 * i + k := by
  simp [row, show 3 * n + 2 + i < 4 * n + 2 by omega]

private theorem blueRow (n : ℕ) (e : ℕ → Edge) (j : ℕ) {k : ℕ} (hk : k < 3) :
    row n e (4 * n + 2 + (3 * j + k)) = [3 * (e j).1 + k, 3 * (e j).2 + k] := by
  simp [row, show ¬ 4 * n + 2 + (3 * j + k) < 3 * n + 2 by omega,
    show (3 * j + k) / 3 = j by omega, show (3 * j + k) % 3 = k by omega]

private def gadget (n m : ℕ) (e : ℕ → Edge) :=
  cut (3 * n) (4 * n + 2 + 3 * m) (red n) (blue n m) (row n e)

private theorem layout (n m : ℕ) (e : ℕ → Edge)
    (he : ∀ j < m, (e j).1 < n ∧ (e j).2 < n ∧ (e j).1 ≠ (e j).2) :
    Layout (3 * n) (4 * n + 2 + 3 * m) (red n) (blue n m) (row n e) := by
  have cover (t : ℕ) : t ∈ red n ++ blue n m ↔
      3 * n + 2 ≤ t ∧ t < 4 * n + 2 + 3 * m := by
    simp only [red, blue, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, k, hk, rfl⟩) <;> omega
    · intro ht
      by_cases h : t < 4 * n + 2
      · exact .inl ⟨t - (3 * n + 2), by omega, by omega⟩
      · exact .inr ⟨(t - (4 * n + 2)) / 3, by omega, (t - (4 * n + 2)) % 3,
          by omega, by omega⟩
  refine ⟨by omega, ?_, cover, ?_, by simp [row]⟩
  · refine List.nodup_append.mpr ⟨List.nodup_range.map (by simp [Function.Injective]),
      List.nodup_flatMap.mpr ⟨fun _ _ => List.nodup_range.map (by simp [Function.Injective]),
        List.nodup_range.imp ?_⟩, ?_⟩
    · intro i j hij
      simp only [List.disjoint_left, List.mem_map, List.mem_range]
      rintro x ⟨k, hk, rfl⟩ ⟨l, hl, eq⟩
      omega
    · simp only [red, blue, List.mem_flatMap, List.mem_map, List.mem_range]
      rintro x ⟨i, hi, rfl⟩ y ⟨j, hj, k, hk, rfl⟩
      omega
  · intro t ht hu
    by_cases h : t < 3 * n + 2
    · simp [row, h, List.nodup_range]
    have z := (cover t).mpr ⟨by omega, hu⟩
    simp only [red, blue, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at z
    rcases z with ⟨i, hi, rfl⟩ | ⟨j, hj, k, hk, rfl⟩
    · rw [redRow n e hi]
      refine ⟨List.nodup_range.map (by simp [Function.Injective]), ?_⟩
      simp only [List.mem_map, List.mem_range]
      rintro x ⟨k, hk, rfl⟩
      omega
    · rw [blueRow n e j hk]
      have := he j hj
      simp
      omega

private theorem correct (n m : ℕ) (e : ℕ → Edge)
    (he : ∀ j < m, (e j).1 < n ∧ (e j).2 < n ∧ (e j).1 ≠ (e j).2) :
    IntegrityPreservingCutFeasible (gadget n m e) ↔
      ∃ c : ℕ → Fin 3, ∀ j < m, c (e j).1 ≠ c (e j).2 := by
  rw [gadget, feasible (layout n m e he)]
  simp only [red, blue, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨P, hr, hb⟩
    have pick (i : ℕ) : ∃ k : Fin 3, i < n → P (3 * i + k.val) := by
      by_cases hi : i < n
      · have z := hr i hi
        rw [redRow n e hi] at z
        obtain ⟨x, hx, hp⟩ := z
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact ⟨⟨k, List.mem_range.mp hk⟩, fun _ => hp⟩
      · exact ⟨0, fun h => False.elim (hi h)⟩
    choose c hc using pick
    refine ⟨c, fun j hj eq => ?_⟩
    have z := hb j hj _ (c (e j).1).isLt
    rw [blueRow n e j (c (e j).1).isLt] at z
    obtain ⟨x, hx, hp⟩ := z
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hp (hc _ (he j hj).1)
    · rw [eq] at hp
      exact hp (hc _ (he j hj).2.1)
  · rintro ⟨c, hc⟩
    refine ⟨fun x => (c (x / 3)).val = x % 3, ?_, ?_⟩
    · intro i hi
      rw [redRow n e hi]
      refine ⟨_, List.mem_map.mpr ⟨(c i).val, List.mem_range.mpr (c i).isLt, rfl⟩, ?_⟩
      dsimp only
      rw [show (3 * i + (c i).val) / 3 = i by omega]
      omega
    · intro j hj k hk
      rw [blueRow n e j hk]
      have h (u : ℕ) : (c ((3 * u + k) / 3)).val = (3 * u + k) % 3 ↔ (c u).val = k := by
        rw [show (3 * u + k) / 3 = u by omega, show (3 * u + k) % 3 = k by omega]
      by_cases eq : (c (e j).1).val = k
      · exact ⟨_, .tail _ (.head _), fun z => hc j hj (Fin.ext (eq.trans ((h _).mp z).symm))⟩
      · exact ⟨_, .head _, fun z => eq ((h _).mp z)⟩

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Computability (encodeNat decodeNat)

private abbrev Bits := List Bool
private abbrev Unary (n : Bits → ℕ) := IsPolyTime fun s => List.replicate (n s) false

private theorem count {g : Bits → Bits} (hg : IsPolyTime g) : Unary fun s => (g s).length := by
  simpa [Function.comp_def] using hg.comp (polySize Polynomial.X)

private theorem fixed (k : ℕ) : Unary fun _ => k := polyConst _

private theorem plus {u v : Bits → ℕ} (hu : Unary u) (hv : Unary v) :
    Unary fun s => u s + v s := by
  unfold Unary
  simp only [List.replicate_add]
  exact polyAppend hu hv

private theorem triple {u : Bits → ℕ} (hu : Unary u) : Unary fun s => 3 * u s := by
  convert plus (plus hu hu) hu using 2 with s
  rw [show 3 * u s = u s + u s + u s by omega]

private theorem binary {u : Bits → ℕ} (hu : Unary u) :
    IsPolyTime fun s => bitEncode (u s) := by
  have h := (IsPolyTime.comp hu CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  change IsPolyTime fun s => encodeNat (u s)
  simpa only [Function.comp_def, List.length_replicate,
    show ∀ w, firstFrame (delimit w) = w from fun w => by simpa using firstFrame_delimit w []]
    using h

private theorem pairCode {u v : Bits → ℕ} (hu : Unary u) (hv : Unary v) :
    IsPolyTime fun s => bitEncode (u s, v s) := polyPack (binary hu) (binary hv)

private theorem listCode {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = xs.flatMap (fun x => delimit (bitEncode x)) := by
  change ((xs.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem catCode {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  simp only [listCode, List.flatMap_append]

private theorem loop {α : Type} [BitstringEncoding α] {n : Bits → ℕ}
    {g : Bits → ℕ → List α} (hn : Unary n)
    (hg : IsPolyTime fun s => bitEncode (g (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun s => bitEncode ((List.range (n s)).flatMap (g s)) := by
  simp only [listCode, List.flatMap_assoc]
  apply polyFlatMapRange hn
  simpa only [listCode] using hg

private theorem tabulate {α : Type} [BitstringEncoding α] {n : Bits → ℕ}
    {g : Bits → ℕ → α} (hn : Unary n)
    (hg : IsPolyTime fun s => bitEncode (g (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun s => bitEncode ((List.range (n s)).map (g s)) := by
  simp only [listCode, List.flatMap_map]
  apply polyFlatMapRange hn
  exact hg.comp polyDelimit

-- A three-state scan reads the header, then alternates between the two endpoints.
private def parseStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [true, true])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, true])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, true])
  | 2, false => (1, [false])

private def parse := scan parseStep (fun _ => [])

private def record (e : Edge) :=
  delimit (List.replicate e.1 true) ++ List.replicate e.2 true

private theorem parse_eq (n : ℕ) (es : List Edge) :
    parse 0 (encodeE n es) =
      delimit (List.replicate n true) ++ ((es.map record).map delimit).flatten := by
  have right (v : ℕ) (w : Bits) : parse 2 (List.replicate v true ++ false :: w) =
      delimit (List.replicate v true) ++ parse 1 w := by
    induction v with
    | zero => rfl
    | succ v ih => exact congrArg (fun l => true :: true :: l) ih
  have both (u v : ℕ) (w : Bits) :
      parse 1 (List.replicate u true ++ false :: (List.replicate v true ++ false :: w)) =
        delimit (record (u, v)) ++ parse 1 w := by
    induction u with
    | zero => exact congrArg (fun l => true :: false :: l) (right v w)
    | succ u ih => exact congrArg (fun l => true :: true :: true :: true :: l) ih
  induction n with
  | succ n ih => exact congrArg (fun l => true :: true :: l) ih
  | zero =>
    let raw (e : Edge) := List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])
    suffices parse 1 (es.flatMap raw) = ((es.map record).map delimit).flatten from
      congrArg (List.cons false) this
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, raw, List.append_assoc, List.cons_append, List.nil_append,
        both, List.map_cons, List.flatten_cons]
      rw [← ih]

private def readEdge (s : Bits) (i : ℕ) : Edge :=
  let w := frameAt (encodeNat i) (afterFrame s)
  ((firstFrame w).length, (afterFrame w).length)

private theorem read_eq (n : ℕ) (es : List Edge) (i : ℕ) (hi : i < es.length) :
    readEdge (parse 0 (encodeE n es)) i = es[i] := by
  simp only [readEdge, parse_eq, afterFrame_delimit, frameAt,
    undelimitBlocks_flatten_delimit, Computability.decode_encodeNat]
  simp [List.getD, List.getElem?_eq_getElem hi, record]

private def links (n m : ℕ) (e : ℕ → Edge) : List Edge :=
  star (3 * n) (List.range (3 * n)) ++
  (star (3 * n + 1) (List.range (3 * n)) ++
  (((List.range n).flatMap fun i =>
    (List.range 3).map fun k => (3 * n + 2 + i, 3 * i + k)) ++
  ((List.range m).flatMap fun j => (List.range 3).flatMap fun k =>
    let t := 4 * n + 2 + (3 * j + k)
    [(t, 3 * (e j).1 + k), (t, 3 * (e j).2 + k)])))

private theorem links_eq (n m : ℕ) (e : ℕ → Edge) :
    (gadget n m e).2.1 = links n m e := by
  have hh : row n e (3 * n) = List.range (3 * n) := by simp [row]
  have hv : row n e (3 * n + 1) = List.range (3 * n) := by simp [row]
  simp only [gadget, cut, List.flatMap_cons, List.flatMap_append, hh, hv, links,
    red, blue, List.flatMap_map, List.flatMap_assoc]
  congr 1
  congr 1
  congr 1
  · apply List.flatMap_congr
    intro i hi
    rw [redRow n e (List.mem_range.mp hi), star, List.map_map]
    rfl
  · apply List.flatMap_congr
    intro j _
    apply List.flatMap_congr
    intro k hk
    rw [blueRow n e j (List.mem_range.mp hk)]
    rfl

private theorem four {u : Bits → ℕ} (hu : Unary u) : Unary fun s => 4 * u s := by
  convert plus (triple hu) hu using 2 with s
  rw [show 4 * u s = 3 * u s + u s by omega]

private theorem doubleCode {p q : Bits → Edge}
    (hp : IsPolyTime fun s => bitEncode (p s)) (hq : IsPolyTime fun s => bitEncode (q s)) :
    IsPolyTime fun s => bitEncode [p s, q s] := by
  simp only [listCode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (hp.comp polyDelimit) (hq.comp polyDelimit)

private def nodes (s : Bits) := (firstFrame s).length
private def numEdges (s : Bits) := (frameMarks (afterFrame s)).length

private theorem polyNodes : Unary nodes := count polyFirstFrame
private theorem polyEdges : Unary numEdges :=
  count (polyAfterFrame.comp (polyScan marksStep _ false))

private theorem polyLinks :
    IsPolyTime fun s => bitEncode (links (nodes s) (numEdges s) (readEdge s)) := by
  have i := count polyFirstFrame
  have j := count (polyAfterFrame.comp polyFirstFrame)
  have n := count ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have t := plus (plus (four n) (fixed 2)) (plus (triple j) i)
  have w := polyFrameAt (binary j) ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  simp only [links, catCode, star]
  refine polyAppend ?_ (polyAppend ?_ (polyAppend ?_ ?_))
  · apply tabulate (triple polyNodes)
    exact pairCode (triple j) i
  · apply tabulate (triple polyNodes)
    exact pairCode (plus (triple j) (fixed 1)) i
  · apply loop polyNodes
    apply tabulate (fixed 3)
    exact pairCode (plus (plus (triple n) (fixed 2)) j) (plus (triple j) i)
  · apply loop polyEdges
    apply loop (fixed 3)
    exact doubleCode (pairCode t (plus (triple (count (w.comp polyFirstFrame))) i))
      (pairCode t (plus (triple (count (w.comp polyAfterFrame))) i))

private theorem pins {n : Bits → ℕ} {ts : Bits → List ℕ} (hn : Unary n)
    (ht : IsPolyTime fun s => bitEncode (ts s)) :
    IsPolyTime fun s => bitEncode (n s :: ts s) := by
  simp only [listCode, List.flatMap_cons] at ht ⊢
  exact polyPack (binary hn) ht

private def build (s : Bits) := bitEncode (gadget (nodes s) (numEdges s) (readEdge s))

private theorem polyBuild : IsPolyTime build := by
  have i := count polyFirstFrame
  have j := count (polyAfterFrame.comp polyFirstFrame)
  have n := count ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hr : IsPolyTime fun s => bitEncode (red (nodes s)) := by
    unfold red
    apply tabulate polyNodes
    exact binary (plus (plus (triple j) (fixed 2)) i)
  have hb : IsPolyTime fun s => bitEncode (blue (nodes s) (numEdges s)) := by
    unfold blue
    apply loop polyEdges
    apply tabulate (fixed 3)
    exact binary (plus (plus (four n) (fixed 2)) (plus (triple j) i))
  have he : IsPolyTime fun s =>
      bitEncode (gadget (nodes s) (numEdges s) (readEdge s)).2.1 := by
    simp only [links_eq]
    exact polyLinks
  exact polyPack (binary (plus (plus (four polyNodes) (fixed 2)) (triple polyEdges)))
    (polyPack he (polyPack (pins (triple polyNodes) hr)
      (pins (plus (triple polyNodes) (fixed 1)) hb)))

private theorem decision (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = integrityPreservingCutDec (build (parse 0 (encodeE n es))) := by
  classical
  let e := readEdge (parse 0 (encodeE n es))
  have eq (j : ℕ) (hj : j < es.length) : e j = es[j] := read_eq n es j hj
  have he (j : ℕ) (hj : j < es.length) :
      (e j).1 < n ∧ (e j).2 < n ∧ (e j).1 ≠ (e j).2 := by
    rw [eq j hj]
    exact hb _ (List.getElem_mem hj)
  have hn : nodes (parse 0 (encodeE n es)) = n := by simp [nodes, parse_eq]
  have hm : numEdges (parse 0 (encodeE n es)) = es.length := by
    simp only [numEdges, parse_eq, afterFrame_delimit, frameMarks_frames,
      List.length_replicate, List.length_map]
  have bounds : ∀ p ∈ es, p.1 < n ∧ p.2 < n := fun p hp => ⟨(hb p hp).1, (hb p hp).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right bounds,
    colorable_iff_exists_colProper hb, build, hn, hm, integrityPreservingCutDec,
    bitDecode_bitEncode]
  have hw : WellFormed (gadget n es.length e) := valid (layout n es.length e he)
  simp only [decide_eq_true_eq]
  rw [and_iff_right hw, correct n es.length e he]
  apply exists_congr
  intro c
  constructor
  · intro hc j hj
    rw [eq j hj]
    exact hc _ (List.getElem_mem hj)
  · intro hc p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    simpa only [eq j hj] using hc j hj

private theorem fromSat :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec integrityPreservingCutDec := by
  have hp : IsPolyTime (parse 0) := polyScan _ _ _
  refine ⟨_, (isPolyTime_reduceCol.comp hp).comp polyBuild, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  simp only [Function.comp_apply, satDec_eq_col3Dec_reduceCol, he]
  exact decision n es hb

end Helpers

/-- **3SAT reduces to INTEGRITY PRESERVING CUT.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Johnson (1982), problem [5]; van 't Hof, Paulusma and
Woeginger (2009). -/
public theorem sat3Dec_polyManyOneRed_integrityPreservingCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec integrityPreservingCutDec
    :=
  (Cslib.Complexity.CookLevin.Hardness.satDec_npHard _
    Cslib.Complexity.Karp.sat3Dec_npComplete.1).trans fromSat

end MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut
