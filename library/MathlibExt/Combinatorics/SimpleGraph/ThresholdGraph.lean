/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Structural characterizations of finite threshold graphs

An alternating square is exactly a failure of pairwise neighborhood comparison away from the
compared vertices. In its absence, a maximum-degree vertex in each induced graph dominates the
neighborhood of every other vertex away from itself. It is either universal or has an isolated
nonneighbor. Removing an isolated or universal vertex recursively gives signed integer weights.
-/

namespace SimpleGraph

open Finset

variable {V : Type*}

/-- **Threshold graph.** A simple graph has a threshold representation if its vertices can be
assigned real weights and a real cutoff such that two distinct vertices are adjacent exactly
when their weights sum to more than the cutoff. On finite labelled graphs this is equivalent
to the Chvátal–Hammer (1977) clique-weight definition `ThresholdNumber.IsThresholdGraph` by
`MetaMathlibExt.Complexity.NPComplete.ThresholdNumber.isThresholdGraph_iff`.

Sources:
- P. Diaconis, S. Holmes and S. Janson, *Threshold graph limits and random threshold graphs*,
  [§1, (1.1), p. 1](https://arxiv.org/pdf/0908.2448v1#page=1), for the pairwise definition.
- M. C. Francis, A. Majumder and R. Mathew, *Bounding threshold dimension*,
  [§1, “Threshold graphs,” p. 2](https://arxiv.org/pdf/2202.12325v1#page=2), for the clique-weight
  definition. -/
@[expose] public def IsThresholdGraph (G : SimpleGraph V) : Prop :=
  ∃ (w : V → ℝ) (t : ℝ), ∀ u v, u ≠ v → (G.Adj u v ↔ t < w u + w v)

private def NoAlt (G : SimpleGraph V) : Prop :=
  ∀ a b x y, x ≠ b → y ≠ a → G.Adj a x → G.Adj b y → ¬ G.Adj b x → G.Adj a y

private lemma noAlt_of_weights {G : SimpleGraph V} (h : G.IsThresholdGraph) : NoAlt G := by
  obtain ⟨w, t, ht⟩ := h
  intro a b x y hxb hya hax hby hbx
  apply (ht a y hya.symm).mpr
  have := (ht a x hax.ne).mp hax
  have := (ht b y hby.ne).mp hby
  have := not_lt.mp (mt (ht b x hxb.symm).mpr hbx)
  linarith

private lemma noAlt_induce {G : SimpleGraph V} (h : NoAlt G) (S : Set V) : NoAlt (G.induce S) :=
  fun _ _ _ _ hxb hya hax hby hbx => h _ _ _ _ (Subtype.coe_ne_coe.mpr hxb)
    (Subtype.coe_ne_coe.mpr hya) hax hby hbx

private lemma peel [Finite V] [Nonempty V] (G : SimpleGraph V) (h : NoAlt G) :
    ∃ v, G.IsIsolated v ∨ G.IsUniversal v := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨b, _, hmax⟩ := (univ : Finset V).exists_max_image (fun v => G.degree v) univ_nonempty
  have dom (a : V) : (G.neighborFinset a).erase b ⊆ (G.neighborFinset b).erase a := by
    let A := (G.neighborFinset a).erase b
    let B := (G.neighborFinset b).erase a
    have size : A.card ≤ B.card := by
      simp only [A, B, card_erase_eq_ite, mem_neighborFinset, card_neighborFinset_eq_degree]
      rw [G.adj_comm b a]; split <;> have := hmax a (mem_univ _) <;> omega
    change A ⊆ B
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := not_subset.mp hn
    have hrev : ¬B ⊆ A := fun sub => hn (eq_of_subset_of_card_le sub size ▸ Subset.rfl)
    obtain ⟨y, hy, hy'⟩ := not_subset.mp hrev
    have ax := (G.mem_neighborFinset ..).mp (mem_erase.mp hx).2
    have by' := (G.mem_neighborFinset ..).mp (mem_erase.mp hy).2
    have bx : ¬G.Adj b x := fun e =>
      hx' (mem_erase.mpr ⟨ax.ne.symm, (G.mem_neighborFinset ..).mpr e⟩)
    have ay := h a b x y (mem_erase.mp hx).1 (mem_erase.mp hy).1 ax by' bx
    exact hy' (mem_erase.mpr ⟨by'.ne.symm, (G.mem_neighborFinset ..).mpr ay⟩)
  by_cases univ : G.IsUniversal b
  · exact ⟨b, Or.inr univ⟩
  · obtain ⟨u, hbu, hn⟩ : ∃ u, b ≠ u ∧ ¬G.Adj b u := by simpa [IsUniversal] using univ
    refine ⟨u, Or.inl fun v huv => ?_⟩
    have hm := dom v (mem_erase.mpr ⟨hbu.symm, (G.mem_neighborFinset ..).mpr huv.symm⟩)
    exact hn ((G.mem_neighborFinset ..).mp (mem_erase.mp hm).2)

private lemma peel_weights (G : SimpleGraph V)
    (h : ∀ S : Finset V, S.Nonempty → ∃ x : S,
      (G.induce (S : Set V)).IsIsolated x ∨ (G.induce (S : Set V)).IsUniversal x) (S : Finset V) :
    ∃ w : V → ℤ, (∀ a ∈ S, -(S.card : ℤ) ≤ w a ∧ w a ≤ S.card) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (G.Adj a b ↔ 0 < w a + w b) := by
  classical
  induction S using Finset.eraseInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨⟨v, hv⟩, side⟩ := h S hs
    obtain ⟨w, bound, repr⟩ := ih v hv
    have sz := card_erase_add_one hv
    let z : ℤ := if (G.induce (S : Set V)).IsUniversal ⟨v,hv⟩ then S.card else -(S.card : ℤ)
    let w' := Function.update w v z
    have row (u) (hu : u ∈ S) (hne : u ≠ v) : G.Adj v u ↔ 0 < z + w u := by
      have b := bound u (mem_erase.mpr ⟨hne, hu⟩)
      have ne : (⟨v,hv⟩ : S) ≠ ⟨u,hu⟩ := fun e => hne (congrArg Subtype.val e).symm
      unfold z; split_ifs with hall
      · exact iff_of_true (hall ne) (by omega)
      · have iso := side.resolve_right hall
        exact iff_of_false (iso ⟨u,hu⟩) (by omega)
    refine ⟨w', ?_, ?_⟩
    · intro u hu; by_cases eq : u = v
      · subst u; simp only [w', Function.update_self, z]; split <;> omega
      · rw [show w' u = w u from Function.update_of_ne eq ..]
        have := bound u (mem_erase.mpr ⟨eq, hu⟩); omega
    · intro a ha b hb hab
      by_cases av : a = v
      · subst a; simpa [w', hab.symm] using row b hb hab.symm
      by_cases bv : b = v
      · subst b; simpa [w', av, G.adj_comm v a, add_comm z] using row a ha av
      · simpa [w', av, bv] using repr a (mem_erase.mpr ⟨av, ha⟩) b (mem_erase.mpr ⟨bv, hb⟩) hab

/-- **Isolated or dominating vertex characterization of threshold graphs.** A finite simple
graph is a threshold graph exactly when every nonempty induced subgraph contains a vertex
adjacent either to none of the other vertices or to all of them.

Source: P. Diaconis, S. Holmes and S. Janson, *Threshold graph limits and random threshold
graphs*, [§1, (1.1) and (1.4), p. 1](https://arxiv.org/pdf/0908.2448v1#page=1). -/
public theorem isThresholdGraph_iff_peel [Finite V] (G : SimpleGraph V) :
    G.IsThresholdGraph ↔ ∀ S : Set V, S.Nonempty → ∃ x : S,
      (G.induce S).IsIsolated x ∨ (G.induce S).IsUniversal x := by
  classical
  let := Fintype.ofFinite V
  constructor
  · intro h S hs; let := hs.to_subtype
    exact peel _ (noAlt_induce (noAlt_of_weights h) S)
  · intro h
    obtain ⟨w, _, hw⟩ := peel_weights G (fun S hs => h S hs) univ
    refine ⟨fun v => (w v : ℝ), 0, fun a b hab => ?_⟩
    rw [hw a (mem_univ _) b (mem_univ _) hab]
    change (0 < w a + w b) ↔ (0 : ℝ) < (w a : ℝ) + (w b : ℝ)
    rw [← Int.cast_add, Int.cast_pos]

/-- **Bounded integer labels for a threshold graph.** A threshold graph on $n$ vertices has
integer vertex labels in $[-n,n]$ such that two distinct vertices are adjacent exactly when
the sum of their labels is positive. The cutoff is zero regardless of the graph.

Source: P. Diaconis, S. Holmes and S. Janson, *Threshold graph limits and random threshold
graphs*, [§1, (1.1)–(1.2), p. 1](https://arxiv.org/pdf/0908.2448v1#page=1), for real weights
and the isolated-or-dominating construction. The integer labels in $[-n,n]$ with cutoff zero
are not stated in the source and are proved here. -/
public theorem IsThresholdGraph.exists_bounded_int_weights [Fintype V] {G : SimpleGraph V}
    (h : G.IsThresholdGraph) : ∃ w : V → ℤ,
      (∀ a, -(Fintype.card V : ℤ) ≤ w a ∧ w a ≤ Fintype.card V) ∧
      ∀ a b, a ≠ b → (G.Adj a b ↔ 0 < w a + w b) := by
  classical
  have hp := G.isThresholdGraph_iff_peel.mp h
  simpa using peel_weights G (fun S hs => hp S hs) univ

private abbrev model : Bool → Bool → SimpleGraph (Fin 4)
  | true, true => cycleGraph 4
  | false, false => (cycleGraph 4)ᶜ
  | _, _ => pathGraph 4

private def mask (p q : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false, true, p, false], ![true, false, false, q],
    ![p, false, false, true], ![false, q, true, false]]

private def order (p q : Bool) : Fin 4 → Fin 4 :=
  if p && !q then ![1, 0, 2, 3] else if p || q then ![0, 1, 3, 2] else ![0, 2, 1, 3]

private lemma order_inj (p q : Bool) : Function.Injective (order p q) := by
  change ∀ ⦃i j : Fin 4⦄, order p q i = order p q j → i = j
  exact (by decide : ∀ p q i j, order p q i = order p q j → i = j) p q

private lemma order_adj (p q : Bool) (i j : Fin 4) :
    (model p q).Adj i j ↔ mask p q (order p q i) (order p q j) = true := by
  cases p <;> cases q <;> unfold model <;> decide +revert

private lemma alt_obstruction (G : SimpleGraph V) (h : ¬ NoAlt G) :
    (pathGraph 4) ⊴ G ∨ (cycleGraph 4) ⊴ G ∨ (cycleGraph 4)ᶜ ⊴ G := by
  classical
  unfold NoAlt at h; push Not at h
  obtain ⟨a, b, x, y, hxb, hya, ax, by', bx, ay⟩ := h
  have ab : a ≠ b := fun eq => bx (eq ▸ ax)
  have xy : x ≠ y := fun eq => ay (eq ▸ ax)
  let g : Fin 4 → V := ![a, x, b, y]
  have gi : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g, ax.ne, by'.ne, ne_comm]
  let p := decide (G.Adj a b)
  let q := decide (G.Adj x y)
  have edge (i j : Fin 4) : G.Adj (g i) (g j) ↔ mask p q i j = true := by
    fin_cases i <;> fin_cases j <;>
      simp [g, mask, p, q, ax, by', bx, ay, G.adj_comm x a, G.adj_comm y b,
        G.adj_comm x b, G.adj_comm y a, G.adj_comm b a, G.adj_comm y x]
  have copy : (model p q) ⊴ G := ⟨{
    toFun := g ∘ order p q
    inj' := gi.comp (order_inj p q)
    map_rel_iff' := fun {i j} => (edge _ _).trans (order_adj p q i j).symm }⟩
  cases hp : p <;> cases hq : q <;> simp only [hp, hq, model] at copy <;> tauto

private lemma restrict_weights {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (h : G.IsThresholdGraph) : H.IsThresholdGraph := by
  obtain ⟨w, t, ht⟩ := h
  exact ⟨w ∘ f, t, fun a b hab => f.map_rel_iff.symm.trans (ht _ _ (f.injective.ne hab))⟩

/-- **Forbidden induced subgraphs for threshold graphs.** A finite simple graph is a threshold
graph if and only if it contains no induced four-vertex path, four-cycle, or pair of disjoint
edges. The complement of the four-cycle represents the last obstruction.

Source: P. Diaconis, S. Holmes and S. Janson, *Threshold graph limits and random threshold
graphs*, [§1, (1.1) and (1.5), pp. 1–2](https://arxiv.org/pdf/0908.2448v1#page=1). -/
public theorem isThresholdGraph_iff_forbidden [Finite V] (G : SimpleGraph V) :
    G.IsThresholdGraph ↔ ¬ (pathGraph 4) ⊴ G ∧ ¬ (cycleGraph 4) ⊴ G ∧ ¬ (cycleGraph 4)ᶜ ⊴ G := by
  constructor
  · intro h
    have bad {H : SimpleGraph (Fin 4)} (hn : ¬ NoAlt H) : ¬ H ⊴ G :=
      fun ⟨f⟩ => hn (noAlt_of_weights (restrict_weights f h))
    exact ⟨bad (by unfold NoAlt; decide +kernel), bad (by unfold NoAlt; decide +kernel),
      bad (by unfold NoAlt; decide +kernel)⟩
  · rintro ⟨hp, hc, hm⟩
    have hn : NoAlt G := by
      by_contra hh; rcases alt_obstruction G hh with h | h | h <;> contradiction
    apply G.isThresholdGraph_iff_peel.mpr
    intro S hS; let := hS.to_subtype
    exact peel _ (noAlt_induce hn S)

end SimpleGraph
