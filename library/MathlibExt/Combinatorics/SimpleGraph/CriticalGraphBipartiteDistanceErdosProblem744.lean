/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Preorder.Finite

/-!
# No logarithmic bipartite-distance lower bound for 4-critical graphs

For arbitrarily large orders there is a 4-critical graph with a two-part partition having at
most three internal edges. We attach a diamond to an odd cycle by joining the even and odd
positions to different tips of the diamond. A proper 3-colouring would give the tips the same
colour, leaving only two colours for the odd cycle. Taking a minimal non-3-colourable subgraph
preserves every cycle vertex, since deleting any one of them makes the graph 3-colourable.
Unbounded order suffices to refute the logarithmic lower bound; the exact eventual values of
`f_k(n)` are not needed.

## References

* Vojtěch Rödl and Zsolt Tuza, *On color critical graphs*, Journal of Combinatorial Theory,
  Series B **38** (1985), 204–213, https://doi.org/10.1016/0095-8956(85)90066-8.
* A. V. Kostochka and B. M. Reiniger, *The minimum number of edges in a 4-critical graph that is
  bipartite plus 3 edges*, European Journal of Combinatorics **46** (2015), 89–94, Section 1,
  https://doi.org/10.1016/j.ejc.2014.12.002, describes the sharp eventual bound of Rödl and Tuza.
* T. F. Bloom, Erdős Problems, Problem #744, https://www.erdosproblems.com/744.
* A prior formalization of the broader result appears in `plby/lean-proofs`,
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos744.lean.
-/

@[expose] public section

namespace SimpleGraph

open Classical in
/-- Let $H$ be a finite simple graph on $V$ with no proper $k$-colouring, where $k \in \mathbb{N}$.
Suppose $R$ is a nonempty set of vertices and for each $r \in R$ some assignment of $k$ colours
to $V$ is proper on all edges not incident to $r$. For a given two-colouring of $V$, let
$B \subseteq V \times V$ contain every ordered pair of adjacent vertices of the same colour.

Then there is a graph $G$ on $n \ge |R|$ vertices with chromatic number $k+1$ such that every
proper subgraph has smaller chromatic number. Some two-colouring of $G$ has at most $|B|$
ordered pairs of adjacent vertices of the same colour.

Source: Adapted from the proof of `criticalBipartiteDistanceTendsToInfinity_refuted` in the
GraphTheory module on Erdős Problem 744. -/
theorem exists_critical_of_host {V : Type*} [fin : Finite V] (H : SimpleGraph V) (k : ℕ)
    (R : Finset V) (hRne : R.Nonempty)
    (hR : ∀ r ∈ R, ∃ f : V → Fin k, ∀ v w, H.Adj v w → v ≠ r → w ≠ r → f v ≠ f w)
    (hnot : ¬ H.Colorable k) (side : V → Bool) (bad : Finset (V × V))
    (hbad : ∀ v w, H.Adj v w → side v = side w → (v, w) ∈ bad) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), R.card ≤ n ∧
      (G.chromaticNumber = (k + 1 : ℕ) ∧
        ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.chromaticNumber < (k + 1 : ℕ)) ∧
      ∃ c : Fin n → Bool, (Finset.univ.offDiag.filter fun p : Fin n × Fin n ↦
        G.Adj p.1 p.2 ∧ c p.1 = c p.2).card ≤ bad.card := by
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
    have hmap : W = S.coeSubgraph (T.map iso.toHom) := Subgraph.map_comp T iso.toHom S.hom
    have hWS : W ≤ S := hmap.le.trans (Subgraph.coeSubgraph_le _)
    have hW : W.coe.Colorable k := by
      by_contra h
      have heq : W = S := le_antisymm hWS (hS.2 h hWS)
      have ht : T.map iso.toHom = ⊤ :=
        S.coeSubgraph_injective (hmap.symm.trans (heq.trans S.map_hom_top.symm))
      apply hT
      have ht' := congrArg (Subgraph.map iso.symm.toHom) ht
      rwa [← Subgraph.map_comp, Iso.symm_toHom_comp_toHom, Subgraph.map_id,
        Subgraph.map_iso_top] at ht'
    let f : T.coe →g W.coe :=
      { toFun := fun x ↦ ⟨φ x.val, x.val, x.prop, rfl⟩
        map_rel' := fun {x y} h ↦ ⟨x.val, y.val, h, rfl, rfl⟩ }
    exact lt_of_le_of_lt (hW.of_hom f).chromaticNumber_le
      (by exact_mod_cast Nat.lt_succ_self k)
  · refine Finset.card_le_card_of_injOn (Prod.map φ φ) ?_ (hφ.prodMap hφ).injOn
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    exact Finset.mem_coe.mpr (hbad _ _ (φ.map_adj hp.2.1) hp.2.2)

end SimpleGraph

namespace MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted

/-- `G` is `k`-critical: it has chromatic number `k` and every proper subgraph has chromatic
number less than `k`. (MathlibExt's `SimpleGraph.IsCritical` is the weaker vertex-critical notion,
deleting any vertex lowers the chromatic number, so it is not used here.) -/
def IsCritical {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  G.chromaticNumber = k ∧ ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.chromaticNumber < k

open Classical in
/-- The number of ordered pairs of adjacent vertices of `G` with the same colour under the
`2`-colouring `c`, i.e. twice the number of monochromatic edges; `G` can be made bipartite by
deleting `m` edges iff some `c` makes this at most `2 m`. -/
noncomputable def monochromaticPairs {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Bool) : ℕ :=
  (Finset.univ.offDiag.filter fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ c p.1 = c p.2).card

/-- Erdős Problem 744, "in particular": `f_4(n) ≫ log n`. -/
def fourCriticalBipartiteDistanceLogLower : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n), IsCritical G 4 →
    ∀ c : Fin n → Bool, C * Real.log n ≤ (monochromaticPairs G c : ℝ) / 2

open SimpleGraph

private abbrev CycleVertex (m : ℕ) := Fin (2 * m + 3)

private abbrev Vertex (m : ℕ) := Fin 4 ⊕ CycleVertex m

private def anchor {m : ℕ} (i : CycleVertex m) : Fin 4 :=
  if i.val % 2 = 0 then 0 else 1

-- Vertices 0 and 1 are the tips of the diamond; vertices 2 and 3 are its common neighbours.
private abbrev diamondAdj (a b : Fin 4) : Prop :=
  a ≠ b ∧ (2 ≤ a.val ∨ 2 ≤ b.val)

private def familyAdj {m : ℕ} : Vertex m → Vertex m → Prop
  | .inl a, .inl b => diamondAdj a b
  | .inl a, .inr i => a = anchor i
  | .inr i, .inl a => a = anchor i
  | .inr i, .inr j => (cycleGraph (2 * m + 3)).Adj i j

private def family (m : ℕ) : SimpleGraph (Vertex m) where
  Adj := familyAdj
  symm.symm := by
    intro v w h
    cases v <;> cases w
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact (cycleGraph (2 * m + 3)).adj_symm h
  loopless.irrefl := by
    intro v
    cases v with
    | inl a => exact fun h ↦ h.1 rfl
    | inr i => exact (cycleGraph (2 * m + 3)).loopless.irrefl i

private theorem cycleAdj_iff {m : ℕ} {i j : CycleVertex m} :
    (cycleGraph (2 * m + 3)).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val = 2 * m + 2) ∨ (j.val = 0 ∧ i.val = 2 * m + 2) := by
  have sub_eq_one (u v : CycleVertex m) :
      (u - v).val = 1 ↔ u.val = v.val + 1 ∨ u.val = 0 ∧ v.val = 2 * m + 2 := by
    have hu := u.isLt
    have hv := v.isLt
    by_cases h : v ≤ u
    · rw [Fin.sub_val_of_le h]
      change v.val ≤ u.val at h
      omega
    · have h' : u < v := lt_of_not_ge h
      rw [Fin.coe_sub_iff_lt.mpr h']
      change u.val < v.val at h'
      omega
  rw [cycleGraph_adj', sub_eq_one, sub_eq_one]
  tauto

private theorem family_not_colorable (m : ℕ) : ¬ (family m).Colorable 3 := by
  rintro ⟨c⟩
  have h02 : c (.inl 0) ≠ c (.inl 2) := c.valid (show diamondAdj 0 2 by decide)
  have h03 : c (.inl 0) ≠ c (.inl 3) := c.valid (show diamondAdj 0 3 by decide)
  have h12 : c (.inl 1) ≠ c (.inl 2) := c.valid (show diamondAdj 1 2 by decide)
  have h13 : c (.inl 1) ≠ c (.inl 3) := c.valid (show diamondAdj 1 3 by decide)
  have h23 : c (.inl 2) ≠ c (.inl 3) := c.valid (show diamondAdj 2 3 by decide)
  have htips : c (.inl 0) = c (.inl 1) := by
    simp only [ne_eq, Fin.ext_iff] at h02 h03 h12 h13 h23 ⊢
    omega
  have havoid (i : CycleVertex m) : c (.inr i) ≠ c (.inl 0) := by
    have h := c.valid (v := .inr i) (w := .inl (anchor i)) rfl
    unfold anchor at h
    split_ifs at h
    · exact h
    · rwa [← htips] at h
  let d : (cycleGraph (2 * m + 3)).Coloring Bool :=
    Coloring.mk (fun i ↦ decide (c (.inr i) = c (.inl 2))) fun {i j} hij heq ↦ by
      have hne := c.valid (v := .inr i) (w := .inr j) hij
      have hi := havoid i
      have hj := havoid j
      simp only [decide_eq_decide, Fin.ext_iff] at heq
      simp only [ne_eq, Fin.ext_iff] at hne hi hj h02
      omega
  have hle := d.colorable.chromaticNumber_le
  have hOdd : Odd (2 * m + 3) := ⟨m + 1, by omega⟩
  rw [Fintype.card_bool, chromaticNumber_cycleGraph_of_odd _ (by omega) hOdd] at hle
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hle

private def diamondColor (a : Fin 4) : Fin 3 := ![2, 2, 0, 1] a

-- Removing r cuts the cycle to a path. Flip the parity on the far side of the cut so the
-- colours differ across the edge from the last vertex to the first.
private def cutColor {m : ℕ} (r : CycleVertex m) : Vertex m → Fin 3
  | .inl a => diamondColor a
  | .inr i => ⟨(if i.val < r.val then i.val else i.val + 1) % 2, by omega⟩

private theorem cutColor_valid {m : ℕ} (r : CycleVertex m) {v w : Vertex m}
    (h : (family m).Adj v w) (hv : v ≠ .inr r) (hw : w ≠ .inr r) :
    cutColor r v ≠ cutColor r w := by
  have cross (i : CycleVertex m) : cutColor r (.inl (anchor i)) ≠ cutColor r (.inr i) := by
    simp only [cutColor, ne_eq, Fin.ext_iff]
    have ha : (diamondColor (anchor i)).val = 2 := by
      unfold anchor
      split <;> rfl
    omega
  cases v with
  | inl a =>
    cases w with
    | inl b =>
      exact (by decide : ∀ a b, diamondAdj a b → diamondColor a ≠ diamondColor b) a b h
    | inr j =>
      change a = anchor j at h
      subst a
      exact cross j
  | inr i =>
    cases w with
    | inl b =>
      change b = anchor i at h
      subst b
      exact (cross i).symm
    | inr j =>
      have hcycle := cycleAdj_iff.mp h
      simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff] at hv hw
      simp only [cutColor, ne_eq, Fin.ext_iff]
      split_ifs <;> omega

-- Only the wraparound edge of the cycle and two diamond edges lie inside the parts.
private def side {m : ℕ} : Vertex m → Bool
  | .inl a => decide (a = 0 ∨ a = 3)
  | .inr i => decide (i.val % 2 = 1)

private def badPair (m : ℕ) : Fin 6 → Vertex m × Vertex m :=
  let last : CycleVertex m := Fin.last (2 * m + 2)
  ![(.inl 0, .inl 3), (.inl 3, .inl 0), (.inl 1, .inl 2), (.inl 2, .inl 1),
    (.inr 0, .inr last), (.inr last, .inr 0)]

private theorem badPair_mem {m : ℕ} {v w : Vertex m}
    (h : (family m).Adj v w) (heq : side v = side w) :
    (v, w) ∈ Finset.univ.image (badPair m) := by
  have cross (i : CycleVertex m) : side (m := m) (.inl (anchor i)) ≠ side (.inr i) := by
    simp only [side, ne_eq, decide_eq_decide]
    unfold anchor
    split_ifs with hi
    · simp [hi]
    · have hi' : i.val % 2 = 1 := by omega
      simp [hi']
  cases v with
  | inl a =>
    cases w with
    | inl b =>
      have hcases : ∀ a b : Fin 4, diamondAdj a b →
          decide (a = 0 ∨ a = 3) = decide (b = 0 ∨ b = 3) →
          (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
        decide
      rcases hcases a b h heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    | inr j =>
      change a = anchor j at h
      exact (cross j (h ▸ heq)).elim
  | inr i =>
    cases w with
    | inl b =>
      change b = anchor i at h
      exact (cross i (h ▸ heq.symm)).elim
    | inr j =>
      have hij := cycleAdj_iff.mp h
      simp only [side, decide_eq_decide] at heq
      have hwrap : (i.val = 0 ∧ j.val = 2 * m + 2) ∨
          (j.val = 0 ∧ i.val = 2 * m + 2) := by omega
      rcases hwrap with ⟨hi, hj⟩ | ⟨hj, hi⟩
      · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _,
          Prod.ext (congrArg Sum.inr (Fin.ext hi).symm) (congrArg Sum.inr (Fin.ext hj).symm)⟩
      · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _,
          Prod.ext (congrArg Sum.inr (Fin.ext hi).symm) (congrArg Sum.inr (Fin.ext hj).symm)⟩

private theorem large_critical (m : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    2 * m + 3 ≤ n ∧ IsCritical G 4 ∧ ∃ c, monochromaticPairs G c ≤ 6 := by
  obtain ⟨n, G, hn, hG, c, hc⟩ := exists_critical_of_host (family m) 3
    (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) (Finset.map_nonempty.mpr Finset.univ_nonempty)
    (fun r hr ↦ by
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hr
      exact ⟨cutColor s, fun _ _ h hv hw ↦ cutColor_valid s h hv hw⟩)
    (family_not_colorable m) side (Finset.univ.image (badPair m)) (fun _ _ h hs ↦ badPair_mem h hs)
  refine ⟨n, G, ?_, hG, c, hc.trans ?_⟩
  · simpa using hn
  · simpa using Finset.card_image_le (s := Finset.univ) (f := badPair m)

/--
There is no positive constant `C` such that, for all sufficiently large `n`, every 4-critical
graph on `n` vertices requires at least `C * log n` edge deletions to become bipartite.
-/
theorem fourCriticalBipartiteDistanceLogLower_refuted :
    ¬ fourCriticalBipartiteDistanceLogLower := by
  intro ⟨C, hC, hlower⟩
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, 3 / C < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlower.and hlog)
  obtain ⟨n, G, hn, hG, c, hc⟩ := large_critical N
  obtain ⟨hbound, hbig⟩ := hN n (by omega)
  have hgt : 3 < C * Real.log n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hC).mp hbig
  have hc' : (monochromaticPairs G c : ℝ) ≤ 6 := by exact_mod_cast hc
  linarith [hbound G hG c]

end MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted
