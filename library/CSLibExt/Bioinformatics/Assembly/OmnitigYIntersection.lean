/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.OmnitigExtension
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup

/-!
# The Y-intersection property of omnitigs

Let `G` be a multigraph in which every node reaches every node by a walk. An arc is a *join arc*
when another arc has the same head, and a *split arc* when another arc has the same tail. Cairo,
Rizzi, Tomescu and Zirondelli show that an omnitig `fWg` from a join arc `f` to a split arc `g`
keeps both end arcs: when `W` is a join-free path, no other arc `g'` with the tail of `g` makes
`fWg'` an omnitig, and when `W` is a split-free path, no other arc `f'` with the head of `f` makes
`f'Wg` an omnitig (their Corollary 17, the Y-intersection Property).

## Main results

* `isOmnitig_yIntersection`: the Y-intersection Property, with the source's hypotheses.

## Implementation notes

* In a strongly connected multigraph, both items hold for every walk `W`, and the exclusion of
  a single closed path is not needed:
  - `not_isOmnitig_append_of_ne`: if `fWg` is an omnitig and `f` is a join arc, then `fWg'` is
    an omnitig for no arc `g' ≠ g`. Part 2 of `isOmnitig_extension_property`, applied to the
    prefix `fW` (an omnitig by `IsOmnitig.of_append`), gives it.
  - `not_isOmnitig_cons_of_ne`: if `fWg` is an omnitig and `g` is a split arc, then `f'Wg` is an
    omnitig for no arc `f' ≠ f`. This is the previous item for the reverse multigraph, which
    swaps the tail and head of every arc: reversing a walk gives a walk, a path a path and an
    omnitig an omnitig, and strong connectivity carries over (the source's Section 3 notes the
    omnitig case).
  - `not_exists_isPath_isCircularCovering`: no path traverses two arcs with the same head, so a
    multigraph with a join arc is not a single closed path.

  `isOmnitig_yIntersection` keeps the source's conditions on `W` and its standing assumption that
  `G` is not a single closed path, which the proof does not use.
* The source's graphs are finite, and its Section 4, where Corollary 17 is stated, also assumes
  them compressed: no node or arc is biunivocal, that is, both join-free and split-free. Nothing
  here needs either assumption.

## References

* M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice to
  theory: safe, complete and linear-time*, arXiv:2002.10498v3, whose numbering is used here
  (published in ICALP 2021, LIPIcs 198, 43:1–43:18, whose numbering differs): Section 3 (paths,
  the reverse graph, and the exclusion of a graph that is a closed path), Theorem 6 (the
  Extension Property), and Lemma 16 and Corollary 17 (Section 4, which assumes the graph
  compressed). The source derives Corollary 17 from Lemma 16, a weak
  form of Theorem 6 for a join-free path `W`; here part 2 of `isOmnitig_extension_property` takes
  its place, which is why no condition on `W` is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.Omnitig

variable {V E : Type*}

/-! ## Prefixes and the reverse multigraph -/

section Auxiliary

variable {G : Multigraph V E}

-- A nonempty prefix of an omnitig is an omnitig.
theorem IsOmnitig.of_append {w u : List E} (h : IsOmnitig G (w ++ u)) (hw : w ≠ []) :
    IsOmnitig G w := by
  refine ⟨hw, h.2.1.left_of_append, ?_⟩
  intro i j hi hij hj p hp f hf l hl hsrc htgt hfne hlne
  have hj' : j < (w ++ u).length := by simp only [List.length_append]; omega
  refine h.2.2 i j hi hij hj' p hp f hf l hl ?_ ?_ ?_ ?_
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left (show i < w.length by omega)]
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left (show i - 1 < w.length by omega)]

-- The reverse multigraph swaps the tail and head of every arc.
private def Multigraph.reverse (G : Multigraph V E) : Multigraph V E := ⟨G.tgt, G.src⟩

private theorem isWalk_reverse {w : List E} (hw : IsWalk G w) : IsWalk G.reverse w.reverse := by
  rw [IsWalk, List.isChain_reverse]
  exact hw.imp fun _ _ h => h.symm

private theorem walkFrom_reverse {u v : V} {p : List E} (h : WalkFrom G u v p) :
    WalkFrom G.reverse v u p.reverse := by
  induction p generalizing u with
  | nil => exact h.symm
  | cons e es ih =>
    obtain ⟨he, hes⟩ := h
    rw [List.reverse_cons]
    exact (ih hes).append ⟨rfl, he⟩

-- Along a walk, the tails of the arcs are the tail of the first arc followed by the heads of all
-- arcs but the last.
private theorem map_src_of_isWalk {e : E} {es : List E} (h : IsWalk G (e :: es)) :
    (e :: es).map G.src = G.src e :: ((e :: es).map G.tgt).dropLast := by
  induction es generalizing e with
  | nil => simp
  | cons e' es ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp h
    have hne : (e' :: es).map G.tgt ≠ [] := by simp
    calc (e :: e' :: es).map G.src = G.src e :: (e' :: es).map G.src := rfl
      _ = G.src e :: G.src e' :: ((e' :: es).map G.tgt).dropLast := by rw [ih h2]
      _ = G.src e :: (G.tgt e :: (e' :: es).map G.tgt).dropLast := by
          rw [List.dropLast_cons_of_ne_nil hne, h1]
      _ = G.src e :: ((e :: e' :: es).map G.tgt).dropLast := rfl

private theorem getLast_notMem_dropLast {α : Type*} {l : List α} (hl : l ≠ []) (hnd : l.Nodup) :
    l.getLast hl ∉ l.dropLast := by
  intro hmem
  rw [← List.dropLast_append_getLast hl, List.nodup_append] at hnd
  exact hnd.2.2 _ hmem _ (List.mem_singleton_self _) rfl

private theorem isPath_reverse {p : List E} (hp : IsPath G p) : IsPath G.reverse p.reverse := by
  obtain ⟨hne, hw, hnd, hhead⟩ := hp
  obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hsrc := map_src_of_isWalk hw
  refine ⟨by simp, isWalk_reverse hw, ?_, ?_⟩
  · change (List.map G.src (e :: es).reverse).Nodup
    rw [List.map_reverse, List.nodup_reverse, hsrc, List.nodup_cons]
    exact ⟨hhead e rfl, hnd.sublist (List.dropLast_sublist _)⟩
  · intro e₀ he₀
    change G.tgt e₀ ∉ (List.map G.src (e :: es).reverse).dropLast
    rw [List.head?_reverse] at he₀
    obtain ⟨hl, rfl⟩ := List.mem_getLast?_eq_getLast he₀
    rw [List.map_reverse, List.dropLast_reverse, hsrc, List.tail_cons, List.mem_reverse,
      ← List.getLast_map (f := G.tgt) (by simp)]
    exact getLast_notMem_dropLast _ hnd

private theorem isOmnitig_reverse {w : List E} (hw : IsOmnitig G w) :
    IsOmnitig G.reverse w.reverse := by
  obtain ⟨hne, hwalk, hforb⟩ := hw
  refine ⟨by simpa using hne, isWalk_reverse hwalk, ?_⟩
  intro i j hi hij hj p hp f hf l hl hsrc htgt hfne hlne
  have hn : j < w.length := by simpa using hj
  have hq : IsPath G p.reverse := isPath_reverse (G := G.reverse) hp
  have hchain := List.isChain_iff_getElem.mp hwalk
  have hidx : ∀ a b (ha : a < w.length) (hb : b < w.length), a = b → w[a] = w[b] := by
    rintro a b ha hb rfl
    rfl
  simp only [List.getElem_reverse] at hsrc htgt hfne hlne
  refine hforb (w.length - j) (w.length - i) (by omega) (by omega) (by omega) p.reverse hq l
    (by simpa [List.head?_reverse] using hl) f (by simpa [List.getLast?_reverse] using hf)
    ?_ ?_ ?_ ?_
  · change G.src l = G.tgt _ at htgt
    rw [htgt, hchain (w.length - 1 - i) (by omega)]
    exact congrArg G.src (hidx _ _ _ _ (by omega))
  · change G.tgt f = G.tgt _ at hsrc
    rw [hsrc, hchain (w.length - 1 - j) (by omega)]
    exact congrArg G.src (hidx _ _ _ _ (by omega))
  · rwa [hidx _ (w.length - 1 - (i - 1)) _ (by omega) (by omega)]
  · rwa [hidx _ (w.length - 1 - j) _ (by omega) (by omega)]

end Auxiliary

/-! ## The Y-intersection property -/

variable (G : Multigraph V E)

-- If `fWg` is an omnitig and `f` is a join arc, then `fWg'` is an omnitig for no arc `g' ≠ g`,
-- whatever the walk `W`: the prefix `fW` is an omnitig, which at most one arc extends.
theorem not_isOmnitig_append_of_ne (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f g g' : E}
    {W : List E} (hf : ∃ f', f' ≠ f ∧ G.tgt f' = G.tgt f) (hw : IsOmnitig G (f :: W ++ [g]))
    (hg' : g' ≠ g) : ¬ IsOmnitig G (f :: W ++ [g']) := fun h' =>
  hg' ((isOmnitig_extension_property G hG hf (hw.of_append (List.cons_ne_nil f W))).2.2.1
    g' g h' hw)

-- If `fWg` is an omnitig and `g` is a split arc, then `f'Wg` is an omnitig for no arc `f' ≠ f`,
-- whatever the walk `W`: the previous result for the reverse multigraph.
theorem not_isOmnitig_cons_of_ne (hG : ∀ u v : V, ∃ p, WalkFrom G u v p) {f f' g : E}
    {W : List E} (hg : ∃ g', g' ≠ g ∧ G.src g' = G.src g) (hw : IsOmnitig G (f :: W ++ [g]))
    (hf' : f' ≠ f) : ¬ IsOmnitig G (f' :: W ++ [g]) := by
  intro h'
  have hG' : ∀ u v : V, ∃ p, WalkFrom G.reverse u v p := fun u v =>
    let ⟨p, hp⟩ := hG v u
    ⟨p.reverse, walkFrom_reverse hp⟩
  have hrev : ∀ a : E, (a :: W ++ [g]).reverse = g :: W.reverse ++ [a] := fun a => by simp
  have hw' := isOmnitig_reverse hw
  have h'' := isOmnitig_reverse h'
  rw [hrev] at hw' h''
  exact not_isOmnitig_append_of_ne G.reverse hG' hg hw' hf' h''

-- No path traverses two arcs with the same head, so a multigraph with a join arc is not a single
-- closed path.
theorem not_exists_isPath_isCircularCovering {f : E} (hf : ∃ f', f' ≠ f ∧ G.tgt f' = G.tgt f) :
    ¬ ∃ C, IsPath G C ∧ IsCircularCovering G C := by
  rintro ⟨C, hC, hcov⟩
  obtain ⟨f', hne, ht⟩ := hf
  exact hne (List.inj_on_of_nodup_map hC.2.2.1 (hcov.2.2.2 f') (hcov.2.2.2 f) ht)

/-- **No sibling can replace an end arc of an omnitig from a join arc to a split arc.** Let $G$
be a multigraph in which every node reaches every node by a walk, and which is not a single
closed path: no path of $G$ ends where it starts and traverses every arc. Call an arc a join arc
when another arc has the same head, and a split arc when another arc has the same tail. Let
$fWg$ be an omnitig in which $f$ is a join arc and $g$ is a split arc.

1. If $W$ is empty or a path, and none of its arcs is a join arc, then $fWg'$ is not an omnitig
   for any arc $g' \ne g$ with the same tail as $g$.
2. If $W$ is empty or a path, and none of its arcs is a split arc, then $f'Wg$ is not an omnitig
   for any arc $f' \ne f$ with the same head as $f$.

The conditions on $W$ and the assumption that $G$ is not a single closed path are the source's,
and the proof does not use them: both items hold for every walk $W$, and a multigraph with a
join arc is never a single closed path.

Source: derived here, for Corollary 17 (the Y-intersection Property, Section 4) of M. Cairo,
R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice to theory: safe,
complete and linear-time*, arXiv:2002.10498v3 (the version read; published in ICALP 2021,
LIPIcs 198, 43:1–43:18), which is stated there for finite strongly connected graphs that are not
a closed path (Section 3) and have no biunivocal nodes or arcs (Section 4). -/
theorem isOmnitig_yIntersection (hG : ∀ u v : V, ∃ p, WalkFrom G u v p)
    (_hcycle : ¬ ∃ C, IsPath G C ∧ IsCircularCovering G C) {f g : E} {W : List E}
    (hf : ∃ f', f' ≠ f ∧ G.tgt f' = G.tgt f) (hg : ∃ g', g' ≠ g ∧ G.src g' = G.src g)
    (hw : IsOmnitig G (f :: W ++ [g])) :
    ((W = [] ∨ IsPath G W) → (∀ e ∈ W, ∀ e', G.tgt e' = G.tgt e → e' = e) →
      ∀ g', G.src g' = G.src g → g' ≠ g → ¬ IsOmnitig G (f :: W ++ [g'])) ∧
    ((W = [] ∨ IsPath G W) → (∀ e ∈ W, ∀ e', G.src e' = G.src e → e' = e) →
      ∀ f', G.tgt f' = G.tgt f → f' ≠ f → ¬ IsOmnitig G (f' :: W ++ [g])) :=
  ⟨fun _ _ _ _ hg' => not_isOmnitig_append_of_ne G hG hf hw hg',
    fun _ _ _ _ hf' => not_isOmnitig_cons_of_ne G hG hg hw hf'⟩

end Cslib.Bioinformatics.Assembly.Omnitig
