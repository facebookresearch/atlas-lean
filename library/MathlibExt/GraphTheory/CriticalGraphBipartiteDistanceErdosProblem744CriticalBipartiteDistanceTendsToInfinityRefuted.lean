/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.CriticalGraphBipartiteDistanceErdosProblem744
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Order.Preorder.Finite

/-!
# Critical graphs need not be far from bipartite (Erdős Problem 744)

This module proves `criticalBipartiteDistanceTendsToInfinity_refuted`: there is no threshold `K`
such that for every `k ≥ K` the number of edge deletions needed to make a `k`-critical graph on `n`
vertices bipartite tends to infinity with `n`.

For every `j` and every `m` we build a host graph from a clique on `j + 2` vertices, `j` further
vertices, and an odd cycle of length `2 m + 3`. The `i`-th further vertex is joined to every clique
vertex except the `i`-th one, so in a `(j + 2)`-colouring it repeats the colour of the `i`-th clique
vertex. The first `j` clique vertices are joined to the even cycle positions and the further
vertices to the odd ones, so the cycle would have to be properly coloured with the two remaining
colours, which is impossible. Deleting any cycle vertex makes the host `(j + 2)`-colourable, so a
minimal non-`(j + 2)`-colourable subgraph is `(j + 3)`-critical and keeps all `2 m + 3` cycle
vertices. A fixed two-part partition of the host has monochromatic edges only inside the gadget or
on one cycle edge, a number bounded independently of `m`.

The sharp eventual value `C(k - 1, 2)` of the bipartite distance is due to Rödl and Tuza; it is not
needed here.

## References

* V. Rödl and Z. Tuza, *On color critical graphs*, Journal of Combinatorial Theory, Series B 38
  (1985), 204-213 (not read; unverified).
* T. F. Bloom, Erdős Problems, Problem #744, https://www.erdosproblems.com/744.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted

section Helpers

open SimpleGraph

/-- From a non-`k`-colourable host graph that becomes `k`-colourable after deleting any vertex of
`R`, extract a `(k + 1)`-critical graph on at least `|R|` vertices, together with a two-colouring
whose monochromatic ordered pairs all come from `bad`. -/
private theorem exists_critical_of_host {V : Type*} [Finite V] (H : SimpleGraph V) (k : ℕ)
    (R : Finset V) (hRne : R.Nonempty)
    (hR : ∀ r ∈ R, ∃ f : V → Fin k, ∀ v w, H.Adj v w → v ≠ r → w ≠ r → f v ≠ f w)
    (hnot : ¬ H.Colorable k) (side : V → Bool) (bad : Finset (V × V))
    (hbad : ∀ v w, H.Adj v w → side v = side w → (v, w) ∈ bad) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), R.card ≤ n ∧ IsCritical G (k + 1) ∧
      ∃ c, monochromaticPairs G c ≤ bad.card := by
  classical
  have hcol : H.Colorable (k + 1) := by
    obtain ⟨r, hr⟩ := hRne
    obtain ⟨f, hf⟩ := hR r hr
    refine ⟨Coloring.mk (fun v ↦ if v = r then Fin.last k else (f v).castSucc) ?_⟩
    intro v w hvw
    split_ifs with hv hw hw
    · exact (H.ne_of_adj hvw (hv.trans hw.symm)).elim
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · exact fun h ↦ hf v w hvw hv hw (Fin.castSucc_injective _ h)
  let s : Set H.Subgraph := {S | ¬ S.coe.Colorable k}
  have htop : (⊤ : H.Subgraph) ∈ s := fun hc ↦ hnot (hc.of_hom Subgraph.topIso.symm.toHom)
  obtain ⟨S, hS⟩ := s.toFinite.exists_minimal ⟨⊤, htop⟩
  have hRS : ∀ r ∈ R, r ∈ S.verts := by
    intro r hr
    by_contra hrS
    obtain ⟨f, hf⟩ := hR r hr
    exact hS.1 ⟨Coloring.mk (fun v ↦ f v.val) fun {v w} hvw ↦ hf _ _ (S.adj_sub hvw)
      (fun h ↦ hrS (h ▸ v.prop)) (fun h ↦ hrS (h ▸ w.prop))⟩
  let e : Fin (Nat.card S.verts) ≃ S.verts := (Finite.equivFin S.verts).symm
  let G := S.coe.comap e
  let iso : G ≃g S.coe := Iso.comap e S.coe
  let φ : G →g H := S.hom.comp iso.toHom
  have hφ : Function.Injective φ := Subgraph.hom_injective.comp iso.injective
  refine ⟨Nat.card S.verts, G, ?_, ⟨?_, ?_⟩, side ∘ φ, ?_⟩
  · have hle := Nat.card_le_card_of_injective (fun r : R ↦ (⟨r.1, hRS r.1 r.2⟩ : S.verts))
      (fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab))
    simpa using hle
  · rw [chromaticNumber_congr iso, Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨hcol.of_hom S.hom, hS.1⟩
  · intro T hT
    let W : H.Subgraph := T.map φ
    have hWS : W ≤ S := by
      have h1 : T.map (S.hom.comp iso.toHom) ≤ ((⊤ : G.Subgraph).map iso.toHom).map S.hom := by
        rw [← Subgraph.map_comp]
        exact Subgraph.map_mono le_top
      rwa [Subgraph.map_iso_top, Subgraph.map_hom_top] at h1
    have hWne : W ≠ S := by
      intro hWeq
      apply hT
      refine top_le_iff.mp ⟨fun x _ ↦ ?_, fun x y hxy ↦ ?_⟩
      · have hx : φ x ∈ W.verts := by
          rw [hWeq]
          exact (iso x).prop
        obtain ⟨x', hx', hxx'⟩ := hx
        rwa [← hφ hxx']
      · have hW : W.Adj (φ x) (φ y) := by
          rw [hWeq]
          exact Iso.map_adj_iff iso |>.mpr hxy
        obtain ⟨x', y', h', hx, hy⟩ := hW
        rwa [← hφ hx, ← hφ hy]
    have hW : W.coe.Colorable k := by
      by_contra h
      exact hWne (le_antisymm hWS (hS.2 h hWS))
    let f : T.coe →g W.coe :=
      { toFun := fun x ↦ ⟨φ x.val, x.val, x.prop, rfl⟩
        map_rel' := fun {x y} h ↦ ⟨x.val, y.val, h, rfl, rfl⟩ }
    exact lt_of_le_of_lt (hW.of_hom f).chromaticNumber_le
      (by exact_mod_cast Nat.lt_succ_self k)
  · unfold monochromaticPairs
    refine le_trans (Finset.card_le_card_of_injOn (fun p ↦ (φ p.1, φ p.2)) ?_ ?_) le_rfl
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      exact Finset.mem_coe.mpr (hbad _ _ (φ.map_adj hp.2.1) hp.2.2)
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (hφ hpq.1) (hφ hpq.2)

/-- The colour-forcing gadget: a clique on `j + 2` vertices and `j` shadow vertices. -/
private abbrev Gadget (j : ℕ) := Fin (j + 2) ⊕ Fin j

/-- Vertices of the host graph: the gadget and an odd cycle of length `2 m + 3`. -/
private abbrev HostVertex (j m : ℕ) := Gadget j ⊕ Fin (2 * m + 3)

/-- Adjacency of the host graph. The `i`-th shadow vertex sees every clique vertex but the `i`-th;
the first `j` clique vertices see the even cycle positions and the shadow vertices the odd ones. -/
private def hostAdj {j m : ℕ} : HostVertex j m → HostVertex j m → Prop
  | .inl (.inl x), .inl (.inl y) => x ≠ y
  | .inl (.inl x), .inl (.inr i) => x.val ≠ i.val
  | .inl (.inr i), .inl (.inl x) => x.val ≠ i.val
  | .inl (.inr _), .inl (.inr _) => False
  | .inl (.inl x), .inr s => x.val < j ∧ s.val % 2 = 0
  | .inr s, .inl (.inl x) => x.val < j ∧ s.val % 2 = 0
  | .inl (.inr _), .inr s => s.val % 2 = 1
  | .inr s, .inl (.inr _) => s.val % 2 = 1
  | .inr s, .inr t => (cycleGraph (2 * m + 3)).Adj s t

/-- The host graph. -/
private def host (j m : ℕ) : SimpleGraph (HostVertex j m) where
  Adj := hostAdj
  symm.symm := by
    rintro ((x | i) | s) ((y | i') | t) h <;>
      first | exact h | exact Ne.symm h | exact (cycleGraph _).adj_symm h
  loopless.irrefl := by
    rintro ((x | i) | s) h
    · exact h rfl
    · exact h
    · exact (cycleGraph (2 * m + 3)).loopless.irrefl s h

private theorem cycle_adj_val {m : ℕ} {s t : Fin (2 * m + 3)}
    (h : (cycleGraph (2 * m + 3)).Adj s t) :
    s.val + 1 = t.val ∨ t.val + 1 = s.val ∨ (s.val = 0 ∧ t.val = 2 * m + 2) ∨
      (t.val = 0 ∧ s.val = 2 * m + 2) := by
  have key (u v : Fin (2 * m + 3)) (huv : (u - v).val = 1) :
      u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = 2 * m + 2) := by
    have hu := u.isLt
    have hv := v.isLt
    rcases le_or_gt v u with hle | hlt
    · rw [Fin.sub_val_of_le hle] at huv
      omega
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at huv
      change u.val < v.val at hlt
      omega
  rcases cycleGraph_adj'.mp h with h1 | h1
  · have := key s t h1
    omega
  · have := key t s h1
    omega

private theorem host_not_colorable (j m : ℕ) : ¬ (host j m).Colorable (j + 2) := by
  rintro ⟨c⟩
  let b : Fin (j + 2) → Fin (j + 2) := fun y ↦ c (.inl (.inl y))
  have hb : Function.Injective b := fun x y hxy ↦ by
    by_contra hne
    exact c.valid (show (host j m).Adj (.inl (.inl x)) (.inl (.inl y)) from hne) hxy
  have hbs : Function.Surjective b := Finite.surjective_of_injective hb
  have hcyc (s : Fin (2 * m + 3)) : ∃ y : Fin (j + 2), j ≤ y.val ∧ c (.inr s) = b y := by
    obtain ⟨y, hy⟩ := hbs (c (.inr s))
    refine ⟨y, ?_, hy.symm⟩
    by_contra hlt
    rw [not_le] at hlt
    rcases Nat.mod_two_eq_zero_or_one s.val with hs | hs
    · exact c.valid (show (host j m).Adj (.inr s) (.inl (.inl y)) from ⟨hlt, hs⟩) hy.symm
    · let i : Fin j := ⟨y.val, hlt⟩
      obtain ⟨y', hy'⟩ := hbs (c (.inl (.inr i)))
      have hyy : y' = y := by
        by_contra hne
        exact c.valid (show (host j m).Adj (.inl (.inl y')) (.inl (.inr i)) from
          fun h ↦ hne (Fin.ext h)) hy'
      rw [hyy] at hy'
      exact c.valid (show (host j m).Adj (.inr s) (.inl (.inr i)) from hs) (hy.symm.trans hy')
  let J : Fin (j + 2) := ⟨j, by omega⟩
  let d : (cycleGraph (2 * m + 3)).Coloring Bool :=
    Coloring.mk (fun s ↦ decide (c (.inr s) = b J)) fun {s t} hst heq ↦ by
      have hne : c (.inr s) ≠ c (.inr t) :=
        c.valid (show (host j m).Adj (.inr s) (.inr t) from hst)
      obtain ⟨ys, hys, hs⟩ := hcyc s
      obtain ⟨yt, hyt, ht⟩ := hcyc t
      rw [hs, ht] at hne heq
      have hne' : ys.val ≠ yt.val := fun h ↦ hne (congrArg b (Fin.ext h))
      simp only [decide_eq_decide, hb.eq_iff, Fin.ext_iff, J] at heq
      have := ys.isLt
      have := yt.isLt
      omega
  have hle := d.colorable.chromaticNumber_le
  rw [Fintype.card_bool, chromaticNumber_cycleGraph_of_odd _ (by omega) ⟨m + 1, by omega⟩] at hle
  exact absurd hle (by decide)

/-- A proper `(j + 2)`-colouring of the host graph with the cycle vertex `r` deleted. -/
private def cutColor {j m : ℕ} (r : Fin (2 * m + 3)) : HostVertex j m → Fin (j + 2)
  | .inl (.inl x) => x
  | .inl (.inr i) => ⟨i.val, by have := i.isLt; omega⟩
  | .inr s => ⟨j + (if s.val < r.val then s.val else s.val + 1) % 2, by omega⟩

private theorem cutColor_valid {j m : ℕ} (r : Fin (2 * m + 3)) {v w : HostVertex j m}
    (h : (host j m).Adj v w) (hv : v ≠ .inr r) (hw : w ≠ .inr r) :
    cutColor r v ≠ cutColor r w := by
  rcases v with (x | i) | s <;> rcases w with (y | i') | t
  · exact h
  · exact fun he ↦ h (congrArg Fin.val he)
  · have hx : x.val < j ∧ t.val % 2 = 0 := h
    simp only [cutColor, ne_eq, Fin.ext_iff]
    omega
  · exact fun he ↦ h (congrArg Fin.val he).symm
  · exact h.elim
  · have := i.isLt
    simp only [cutColor, ne_eq, Fin.ext_iff]
    omega
  · have hy : y.val < j ∧ s.val % 2 = 0 := h
    simp only [cutColor, ne_eq, Fin.ext_iff]
    omega
  · have := i'.isLt
    simp only [cutColor, ne_eq, Fin.ext_iff]
    omega
  · have hst := cycle_adj_val h
    have hs : s.val ≠ r.val := fun e ↦ hv (congrArg Sum.inr (Fin.ext e))
    have ht : t.val ≠ r.val := fun e ↦ hw (congrArg Sum.inr (Fin.ext e))
    simp only [cutColor, ne_eq, Fin.ext_iff]
    split_ifs <;> omega

/-- The two-part partition of the host graph. -/
private def side {j m : ℕ} : HostVertex j m → Bool
  | .inl (.inl x) => decide (x.val < j)
  | .inl (.inr _) => false
  | .inr s => decide (s.val % 2 = 1)

/-- Ordered pairs allowed to be monochromatic: pairs inside the gadget and the closing cycle
edge. -/
private def badPairs (j m : ℕ) : Finset (HostVertex j m × HostVertex j m) :=
  (Finset.univ : Finset (Gadget j × Gadget j)).image (fun p ↦ (.inl p.1, .inl p.2)) ∪
    {(.inr 0, .inr (Fin.last (2 * m + 2))), (.inr (Fin.last (2 * m + 2)), .inr 0)}

private theorem badPairs_card (j m : ℕ) :
    (badPairs j m).card ≤ Fintype.card (Gadget j × Gadget j) + 2 :=
  (Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_image_le.trans Finset.card_univ.le) Finset.card_le_two)

private theorem mem_badPairs {j m : ℕ} {v w : HostVertex j m} (h : (host j m).Adj v w)
    (hs : side v = side w) : (v, w) ∈ badPairs j m := by
  unfold badPairs
  rcases v with g | s <;> rcases w with g' | t
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(g, g'), Finset.mem_univ _, rfl⟩)
  · exfalso
    rcases g with x | i
    · have hxt : x.val < j ∧ t.val % 2 = 0 := h
      simp [side, hxt.1, hxt.2] at hs
    · have ht : t.val % 2 = 1 := h
      simp [side, ht] at hs
  · exfalso
    rcases g' with x | i
    · have hxs : x.val < j ∧ s.val % 2 = 0 := h
      simp [side, hxs.1, hxs.2] at hs
    · have ht : s.val % 2 = 1 := h
      simp [side, ht] at hs
  · have hst := cycle_adj_val h
    simp only [side, decide_eq_decide] at hs
    apply Finset.mem_union_right
    have hwrap : (s.val = 0 ∧ t.val = 2 * m + 2) ∨ (t.val = 0 ∧ s.val = 2 * m + 2) := by omega
    rcases hwrap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show s = 0 from Fin.ext h1, show t = Fin.last (2 * m + 2) from Fin.ext h2]
      exact Finset.mem_insert_self _ _
    · rw [show t = 0 from Fin.ext h1, show s = Fin.last (2 * m + 2) from Fin.ext h2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- For every `j` and `m` there is a `(j + 3)`-critical graph on at least `2 m + 3` vertices that
some two-colouring leaves with a number of monochromatic ordered pairs bounded in terms of `j`. -/
private theorem large_critical (j m : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    2 * m + 3 ≤ n ∧ IsCritical G (j + 3) ∧
      ∃ c, monochromaticPairs G c ≤ Fintype.card (Gadget j × Gadget j) + 2 := by
  obtain ⟨n, G, hn, hG, c, hc⟩ := exists_critical_of_host (host j m) (j + 2)
    (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) (Finset.map_nonempty.mpr Finset.univ_nonempty)
    (fun r hr ↦ by
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hr
      exact ⟨cutColor s, fun _ _ h hv hw ↦ cutColor_valid s h hv hw⟩)
    (host_not_colorable j m) side (badPairs j m) (fun _ _ h hs ↦ mem_badPairs h hs)
  refine ⟨n, G, ?_, hG, c, hc.trans (badPairs_card j m)⟩
  simpa using hn

end Helpers

/--
Resolved false: Rödl and Tuza proved that `f_k(n) = C(k - 1, 2)` for every `k ≥ 4` and all
sufficiently large `n`, so `f_k(n)` is eventually constant; erdosproblems.com/744 lists the problem
as disproved. Source: T. F. Bloom, Erdős Problems, Problem #744, https://www.erdosproblems.com/744
(status DISPROVED); resolution: V. Rödl and Z. Tuza, On color critical graphs, J. Combin. Theory
Ser. B 38 (1985), 204-213, erdosproblems.com/744: Rödl and Tuza proved f_k(n) = C(k-1, 2) for all
sufficiently large n; A. V. Kostochka and B. M. Reiniger, European J. Combin. 46 (2015), 89-94,
Section 1: Rödl and Tuza showed that for all sufficiently large n there are n-vertex (k +
1)-critical graphs that are bipartite plus C(k, 2) edges, and that this is best possible: for n
large enough no n-vertex (k + 1)-critical graph is bipartite plus fewer than C(k, 2) edges,
https://doi.org/10.1016/j.ejc.2014.12.002.
-/
public theorem criticalBipartiteDistanceTendsToInfinity_refuted :
    ¬ criticalBipartiteDistanceTendsToInfinity := by
  rintro ⟨K, hK⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hK (K + 3) (Nat.le_add_right K 3) (Fintype.card (Gadget K × Gadget K) + 2))
  obtain ⟨n, G, hn, hG, c, hc⟩ := large_critical K N
  have := hN n (by omega) G hG c
  omega

end MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted
