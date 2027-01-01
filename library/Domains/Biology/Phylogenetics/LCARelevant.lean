/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.PhylogeneticShapley
public import Mathlib.Order.Cover
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Least common ancestors and clusters in finite DAGs

`Phylogenetics.LCA.lcaRelevant_characterization` characterizes relevance with and without
uniqueness, relates it to regularity and shortcuts, and realizes grounded families of sets.

## References

* [A. Lindeberg and M. Hellmuth, *Simplifying and Characterizing DAGs and Phylogenetic Networks
  via Least Common Ancestor Constraints* (§2, Definitions 3.2, 3.7, Corollary 3.6 and
  §4 through Corollary 4.11)][lindebergHellmuth2025dagv3].
-/

open Relation
open WantedExt.Biology.PhylogeneticShapleyWanted (descendantTaxa)

namespace Phylogenetics.LCA

universe u

variable {V : Type*} {X : Type u} [Fintype X] (G : Digraph V) (f : X → V)

/-- **Minimal common ancestor.** In a digraph with a finite set of labels assigned to vertices,
$v$ reaches the vertices carrying all labels in a nonempty set $A$, and no other vertex
reachable from $v$ does so. Reachability includes paths of length zero. For a DAG the labels
of interest are in bijection with the sinks.

Source: [A. Lindeberg and M. Hellmuth, *Simplifying and Characterizing DAGs and Phylogenetic
Networks via Least Common Ancestor Constraints*
(§3, Lemma 3.1 and Definition 3.2)][lindebergHellmuth2025dagv3]. -/
public structure IsLCA (A : Finset X) (v : V) : Prop where
  nonempty : A.Nonempty
  common : A ⊆ descendantTaxa G f v
  minimal : ∀ w, ReflTransGen G.Adj v w → A ⊆ descendantTaxa G f w → w = v

/-- **Unique minimal common ancestor.** For a digraph with finitely many labels assigned to
vertices, $v$ is the sole minimal common ancestor of the vertices labelled by a nonempty set
$A$. Minimality excludes any other common ancestor reachable from the given one. Reachability
includes paths of length zero.

Source: [A. Lindeberg and M. Hellmuth, *Simplifying and Characterizing DAGs and Phylogenetic
Networks via Least Common Ancestor Constraints*
(§3, Definition 3.2)][lindebergHellmuth2025dagv3]. -/
public structure IsUniqueLCA (A : Finset X) (v : V) : Prop where
  isLCA : IsLCA G f A v
  unique : ∀ w, IsLCA G f A w → w = v

variable {G f} {v w : V} {A : Finset X}

private theorem mem_taxa_iff_path {x : X} :
    x ∈ descendantTaxa G f v ↔ ReflTransGen G.Adj v (f x) := by
  simp [descendantTaxa]

private theorem taxa_subset_of_path (h : ReflTransGen G.Adj v w) :
    descendantTaxa G f w ⊆ descendantTaxa G f v :=
  fun _ hx => mem_taxa_iff_path.mpr (h.trans (mem_taxa_iff_path.mp hx))

private theorem reachable_antisymm (hG : G.IsAcyclic) (h : ReflTransGen G.Adj v w)
    (k : ReflTransGen G.Adj w v) : v = w := by
  rcases reflTransGen_iff_eq_or_transGen.mp h with he | hp
  · exact he.symm
  · exact (hG v (hp.trans_left k)).elim

private theorem isLCA_iff_cluster :
    (∃ A, IsLCA G f A v) ↔ IsLCA G f (descendantTaxa G f v) v := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨A, hA, hs, hm⟩
  exact ⟨hA.mono hs, le_rfl, fun w p hw => hm w p (hs.trans hw)⟩

section

variable [Finite V]

-- Descend as far as possible while keeping the property, even if it is not hereditary.
private theorem reachable_minimum (hG : G.IsAcyclic) (P : V → Prop) (v : V) (hv : P v) :
    ∃ w, ReflTransGen G.Adj v w ∧ P w ∧ ∀ z, ReflTransGen G.Adj w z → P z → z = w := by
  let r := Function.swap (TransGen G.Adj)
  have : IsTrans V r := ⟨fun _ _ _ h k => TransGen.trans k h⟩
  have : Std.Irrefl r := ⟨hG⟩
  induction v using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | h v ih =>
    by_cases h : ∃ w, TransGen G.Adj v w ∧ P w
    · obtain ⟨w, p, hw⟩ := h
      obtain ⟨z, q, hz⟩ := ih w p hw
      exact ⟨z, p.to_reflTransGen.trans q, hz⟩
    · exact ⟨v, .refl, hv, fun w p hw => (reflTransGen_iff_eq_or_transGen.mp p).resolve_right
        (fun hp => h ⟨w, hp, hw⟩)⟩

private theorem nonempty_descendantTaxa (hG : G.IsAcyclic)
    (hf : Set.range f = {w | ∀ z, ¬ G.Adj w z}) (v : V) : (descendantTaxa G f v).Nonempty := by
  obtain ⟨w, p, -, hm⟩ := reachable_minimum hG (fun _ => True) v trivial
  have hw : w ∈ Set.range f := by
    rw [hf]
    exact fun z e => hG.irrefl w (hm z (.single e) trivial ▸ e)
  obtain ⟨x, rfl⟩ := hw
  exact ⟨x, mem_taxa_iff_path.mpr p⟩

private theorem unique_iff_least (hG : G.IsAcyclic) :
    IsUniqueLCA G f A v ↔ A.Nonempty ∧ A ⊆ descendantTaxa G f v ∧
      ∀ w, A ⊆ descendantTaxa G f w → ReflTransGen G.Adj w v := by
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨h.nonempty, h.common, fun w hw => ?_⟩
    obtain ⟨z, p, hz, hm⟩ := reachable_minimum hG (fun z => A ⊆ descendantTaxa G f z) w hw
    exact hu z ⟨h.nonempty, hz, hm⟩ ▸ p
  · rintro ⟨ha, hv, h⟩
    exact ⟨⟨ha, hv, fun w p hw => reachable_antisymm hG (h w hw) p⟩,
      fun w hw => (hw.minimal v (h w hw.common) hv).symm⟩

private theorem isUniqueLCA_iff_cluster (hG : G.IsAcyclic) :
    (∃ A, IsUniqueLCA G f A v) ↔ IsUniqueLCA G f (descendantTaxa G f v) v := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨A, h⟩
  obtain ⟨ha, hs, hm⟩ := (unique_iff_least hG).mp h
  exact (unique_iff_least hG).mpr ⟨ha.mono hs, le_rfl, fun w hw => hm w (hs.trans hw)⟩

end

private theorem relevant_iff_edges (hG : G.IsAcyclic)
    (hne : ∀ v, (descendantTaxa G f v).Nonempty) :
    (∀ v, ∃ A, IsLCA G f A v) ↔ ∀ v w, G.Adj v w → descendantTaxa G f v ≠ descendantTaxa G f w := by
  constructor
  · intro h v w e he
    have hw := (isLCA_iff_cluster.mp (h v)).minimal w (.single e) he.le
    exact hG.irrefl v (hw ▸ e)
  · intro h v
    refine isLCA_iff_cluster.mpr ⟨hne v, le_rfl, fun w p hw => ?_⟩
    rcases p.cases_head with rfl | ⟨z, e, q⟩
    · rfl
    · exact (h v z e (le_antisymm (hw.trans (taxa_subset_of_path q))
        (taxa_subset_of_path (.single e)))).elim

private theorem lt_of_nontrivial_path {α : Type*} [PartialOrder α] {d : V → α}
    (hedge : ∀ v w, G.Adj v w → d w < d v) (p : TransGen G.Adj v w) : d w < d v := by
  induction p with
  | single e => exact hedge _ _ e
  | tail _ e ih => exact (hedge _ _ e).trans ih

-- A finite order can be recovered from any digraph between its covers and its strict order.
private theorem hasse_reach {α : Type*} [Finite α] [PartialOrder α] (d : V ≃ α)
    (hc : ∀ v w, d w ⋖ d v → G.Adj v w) (he : ∀ v w, G.Adj v w → d w < d v) (v w : V) :
    d w ≤ d v ↔ ReflTransGen G.Adj v w := by
  let : LocallyFiniteOrder α := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  constructor
  · intro h
    have aux : ∀ a b : α, ReflTransGen (· ⋖ ·) a b → ReflTransGen G.Adj (d.symm b) (d.symm a) := by
      intro a b p
      induction p with
      | refl => exact .refl
      | tail _ e ih => exact ih.head (hc _ _ (by simpa using e))
    simpa using aux _ _ (le_iff_reflTransGen_covBy.mp h)
  · intro p
    rcases reflTransGen_iff_eq_or_transGen.mp p with rfl | q
    · exact le_rfl
    · exact (lt_of_nontrivial_path he q).le

-- An arbitrary isomorphism need not preserve the leaf names. Recover each singleton
-- as a sink before comparing the original clusters with the images of vertices.
private theorem order_of_hasse (hf : Set.range f = {w | ∀ z, ¬ G.Adj w z})
    (hi : Function.Injective f) (hne : ∀ v, (descendantTaxa G f v).Nonempty)
    (d : V ≃ Set.range (descendantTaxa G f))
    (hc : ∀ v w, d w ⋖ d v → G.Adj v w) (he : ∀ v w, G.Adj v w → d w < d v)
    (v w : V) : descendantTaxa G f w ⊆ descendantTaxa G f v ↔ ReflTransGen G.Adj v w := by
  classical
  have hr := hasse_reach d hc he
  refine ⟨fun h => (hr v w).mp ?_, taxa_subset_of_path⟩
  intro x hx
  have hs : ({x} : Finset X) ∈ Set.range (descendantTaxa G f) := by
    have hx' : f x ∈ {w | ∀ z, ¬ G.Adj w z} := hf ▸ Set.mem_range_self x
    refine ⟨f x, Finset.ext fun y => ?_⟩
    rw [mem_taxa_iff_path, Finset.mem_singleton]
    constructor
    · intro p
      rcases p.cases_head with e | ⟨z, e, -⟩
      · exact hi e.symm
      · exact (hx' z e).elim
    · rintro rfl
      exact .refl
  obtain ⟨u, hu⟩ := d.surjective ⟨{x}, hs⟩
  have sink : u ∈ Set.range f := by
    rw [hf]
    intro z e
    have hz := he u z e
    rw [hu] at hz
    obtain ⟨a, ha⟩ := (d z).property
    have hn : (d z).val.Nonempty := ha ▸ hne a
    exact hn.ne_empty (Finset.ssubset_singleton_iff.mp hz)
  obtain ⟨y, rfl⟩ := sink
  have hw : d (f y) ≤ d w := by rw [hu]; exact Finset.singleton_subset_iff.mpr hx
  have hv := (hr v (f y)).mpr (mem_taxa_iff_path.mp (h (mem_taxa_iff_path.mpr ((hr w _).mp hw))))
  rw [hu] at hv
  exact hv (Finset.mem_singleton_self x)

private theorem cover_iff_not_shortcut {α : Type*} [PartialOrder α] (hG : G.IsAcyclic)
    (d : V ≃ α) (ho : ∀ v w, d w ≤ d v ↔ ReflTransGen G.Adj v w) (v w : V) :
    d w ⋖ d v ↔ G.Adj v w ∧ ¬ ∃ z, TransGen G.Adj v z ∧ TransGen G.Adj z w := by
  have strict : ∀ a b, d b < d a ↔ TransGen G.Adj a b := by
    intro a b
    constructor
    · intro h
      exact (reflTransGen_iff_eq_or_transGen.mp ((ho a b).mp h.le)).resolve_left
        (fun e => h.ne (congrArg d e))
    · intro p
      exact lt_of_le_not_ge ((ho a b).mpr p.to_reflTransGen)
        (fun q => hG a (p.trans_left ((ho b a).mp q)))
  constructor
  · intro h
    have hn : ¬ ∃ z, TransGen G.Adj v z ∧ TransGen G.Adj z w := by
      rintro ⟨z, p, q⟩
      exact h.2 ((strict z w).mpr q) ((strict v z).mpr p)
    obtain ⟨z, e, p⟩ := TransGen.head'_iff.mp ((strict v w).mp h.lt)
    rcases reflTransGen_iff_eq_or_transGen.mp p with rfl | q
    · exact ⟨e, hn⟩
    · exact (hn ⟨z, .single e, q⟩).elim
  · rintro ⟨e, hn⟩
    refine ⟨(strict v w).mpr (.single e), ?_⟩
    intro c h k
    obtain ⟨z, rfl⟩ := d.surjective c
    exact hn ⟨z, (strict v z).mp k, (strict z w).mp h⟩

-- For existence we can include every strict inclusion as an arc, not just the covers.
private theorem realize_grounded (hX : Nonempty X) (S : Set (Finset X))
    (hs : ∀ x : X, {x} ∈ S) (h0 : ∅ ∉ S) :
    ∃ (W : Type u) (_ : Finite W) (_ : Nonempty W) (H : Digraph W) (g : X → W),
      H.IsAcyclic ∧ Function.Injective g ∧ Set.range g = {v | ∀ w, ¬ H.Adj v w} ∧
      (∀ v, (∃! w, H.Adj v w) → ∃ a b, a ≠ b ∧ H.Adj a v ∧ H.Adj b v) ∧
      (∀ v, ∃ A, IsUniqueLCA H g A v) ∧ Set.range (descendantTaxa H g) = S := by
  classical
  let H : Digraph S := ⟨fun a b => b < a⟩
  let g : X → S := fun x => ⟨{x}, hs x⟩
  have hn (a : S) : a.val.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => h0 (e ▸ a.2))
  have he : ∀ a b, H.Adj a b → b < a := fun _ _ h => h
  have hH : H.IsAcyclic := fun a p => lt_irrefl a (lt_of_nontrivial_path (d := id) he p)
  have hr := hasse_reach (G := H) (Equiv.refl S) (fun _ _ h => h.lt) he
  have hg (x : X) (v : S) : g x ≤ v ↔ x ∈ v.val := Finset.singleton_subset_iff
  have hc (v : S) : descendantTaxa H g v = v.val := by
    ext x
    exact mem_taxa_iff_path.trans ((hr v (g x)).symm.trans (hg x v))
  refine ⟨S, inferInstance, hX.map g, H, g, hH, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact Finset.singleton_injective (congrArg Subtype.val h)
  · ext v
    constructor
    · rintro ⟨x, rfl⟩ w hw
      exact (hn w).ne_empty (Finset.ssubset_singleton_iff.mp hw)
    · intro hv
      obtain ⟨x, hx⟩ := hn v
      exact ⟨x, ((hg x v).mpr hx).eq_of_not_lt (hv (g x))⟩
  · rintro v ⟨w, hw, hu⟩
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp (he v w hw).not_ge
    have hlt : g x < v := lt_of_le_of_ne ((hg x v).mpr hx) (by
      intro h
      have hw' : w < g x := h.symm ▸ he v w hw
      exact (hn w).ne_empty (Finset.ssubset_singleton_iff.mp hw'))
    exact (hx' ((hg x w).mp (hu (g x) hlt).le)).elim
  · intro v
    refine ⟨v.val, (unique_iff_least hH).mpr ⟨hn v, (hc v).ge, fun w hw => (hr w v).mp ?_⟩⟩
    exact hw.trans (hc w).le
  · simpa only [funext hc] using (Subtype.range_val (s := S))

/-- **Characterization of lca-relevant DAGs by clusters.** Let $G$ be a finite nonempty DAG.
Identify its sinks bijectively with a finite label set $X$. Write $C(v)$ for the labels
reachable from $v$, allowing paths of length zero. A vertex is an LCA vertex if it is a minimal
common ancestor of some nonempty subset of $X$, and an lca vertex if it is the unique minimal
one for some such subset. Minimality means no proper descendant is also a common ancestor.
Relevance of either kind means that every vertex qualifies.

1. In either definition one can equivalently use $C(v)$ itself as witness for $v$. A witness
   of size at most $|C(v)|$ therefore suffices.
2. LCA-relevance is equivalent to the two ends of each arc having different clusters.
3. The following are equivalent: lca-relevance; each vertex is the unique minimal common
   ancestor of its own cluster (strong CL); PCC together with LCA-relevance; PCC together
   with injectivity of $C$; and $C(w) ⊆ C(v)$ exactly when $v$ reaches $w$. PCC means that
   either vertex reaches the other exactly when their clusters are comparable by inclusion.
4. Strong CL holds exactly when $G$ is isomorphic to the descending Hasse diagram on the
   range of $C$ with zero or more shortcuts added. All covers must be arcs and all arcs must
   strictly decrease the set under inclusion. Regularity (the cluster map itself identifies
   the arcs exactly with the covers) is equivalent to lca-relevance without shortcuts. A
   shortcut is an arc whose endpoints are also joined by a directed path of length at least two.
5. Every family of subsets of $X$ containing all singletons but not the empty set, whether or
   not it contains $X$, occurs as the cluster family of a finite nonempty phylogenetic
   lca-relevant DAG with leaves labelled bijectively by $X$. A vertex with just one child
   must have at least two parents.

Source: [A. Lindeberg and M. Hellmuth, *Simplifying and Characterizing DAGs and Phylogenetic
Networks via Least Common Ancestor Constraints* (§2, Definitions 3.2, 3.7, 4.1, Corollary 3.6,
Theorems 4.4, 4.5, 4.8, 4.10 and Corollary 4.11)][lindebergHellmuth2025dagv3]. -/
public theorem lcaRelevant_characterization [Finite V] [Nonempty V]
    (G : Digraph V) (hG : G.IsAcyclic) (f : X → V) (hi : Function.Injective f)
    (hf : Set.range f = {v | ∀ w, ¬ G.Adj v w}) :
    let C := descendantTaxa G f
    let d := Set.rangeFactorization C
    let relevant := ∀ v, ∃ A, IsLCA G f A v
    let unique := ∀ v, ∃ A, IsUniqueLCA G f A v
    let strong := ∀ v, IsUniqueLCA G f (C v) v
    let pcc := ∀ v w, (ReflTransGen G.Adj v w ∨ ReflTransGen G.Adj w v) ↔
      (C w ⊆ C v ∨ C v ⊆ C w)
    let regular := Function.Bijective d ∧ ∀ v w, G.Adj v w ↔ d w ⋖ d v
    let shortcutFree := ∀ v w, G.Adj v w → ¬ ∃ z, TransGen G.Adj v z ∧ TransGen G.Adj z w
    (∀ v, ((∃ A, IsLCA G f A v) ↔ IsLCA G f (C v) v) ∧
      ((∃ A, IsUniqueLCA G f A v) ↔ IsUniqueLCA G f (C v) v) ∧
      ((∃ A, IsLCA G f A v) → ∃ A, IsLCA G f A v ∧ A.card ≤ (C v).card) ∧
      ((∃ A, IsUniqueLCA G f A v) → ∃ A, IsUniqueLCA G f A v ∧ A.card ≤ (C v).card)) ∧
    (relevant ↔ ∀ v w, G.Adj v w → C v ≠ C w) ∧
    (unique ↔ strong) ∧ (unique ↔ pcc ∧ relevant) ∧ (unique ↔ pcc ∧ Function.Injective C) ∧
    (unique ↔ ∀ v w, C w ⊆ C v ↔ ReflTransGen G.Adj v w) ∧
    (strong ↔ ∃ e : V ≃ Set.range C, (∀ v w, e w ⋖ e v → G.Adj v w) ∧
      (∀ v w, G.Adj v w → e w < e v)) ∧
    (regular ↔ shortcutFree ∧ unique) ∧
    ∀ S : Set (Finset X), (∀ x : X, {x} ∈ S) → ∅ ∉ S →
      ∃ (W : Type u) (_ : Finite W) (_ : Nonempty W) (H : Digraph W) (g : X → W),
        H.IsAcyclic ∧ Function.Injective g ∧ Set.range g = {v | ∀ w, ¬ H.Adj v w} ∧
        (∀ v, (∃! w, H.Adj v w) → ∃ a b, a ≠ b ∧ H.Adj a v ∧ H.Adj b v) ∧
        (∀ v, ∃ A, IsUniqueLCA H g A v) ∧ Set.range (descendantTaxa H g) = S := by
  intro C d relevant unique strong pcc regular shortcutFree
  have hn := nonempty_descendantTaxa hG hf
  have hu : unique ↔ strong := forall_congr' fun _ => isUniqueLCA_iff_cluster hG
  let ordered := ∀ v w, C w ⊆ C v ↔ ReflTransGen G.Adj v w
  have ho : strong ↔ ordered := by
    constructor
    · exact fun h v w => ⟨((unique_iff_least hG).mp (h w)).2.2 v, taxa_subset_of_path⟩
    · exact fun h v => (unique_iff_least hG).mpr ⟨hn v, le_rfl, fun w => (h w v).mp⟩
  have hp : unique → pcc ∧ relevant := by
    intro h
    have hr := ho.mp (hu.mp h)
    exact ⟨fun v w => or_congr (hr v w).symm (hr w v).symm,
      fun v => ⟨C v, (hu.mp h v).isLCA⟩⟩
  have hj : pcc ∧ relevant → pcc ∧ Function.Injective C := by
    rintro ⟨hc, hl⟩
    refine ⟨hc, fun v w e => ?_⟩
    rcases (hc v w).mpr (.inl e.ge) with p | p
    · exact ((isLCA_iff_cluster.mp (hl v)).minimal w p e.le).symm
    · exact (isLCA_iff_cluster.mp (hl w)).minimal v p e.ge
  have hk : pcc ∧ Function.Injective C → unique := by
    rintro ⟨hc, hinj⟩
    refine hu.mpr (ho.mpr fun v w => ⟨fun h => ?_, taxa_subset_of_path⟩)
    rcases (hc v w).mpr (.inl h) with p | p
    · exact p
    · exact (hinj (le_antisymm h (taxa_subset_of_path p))) ▸ ReflTransGen.refl
  have hb (h : unique) : Function.Bijective d := Set.rangeFactorization_bijective.mpr (hj (hp h)).2
  have hc (h : unique) (v w : V) :
      d w ⋖ d v ↔ G.Adj v w ∧ ¬ ∃ z, TransGen G.Adj v z ∧ TransGen G.Adj z w :=
    cover_iff_not_shortcut hG (Equiv.ofBijective d (hb h)) (ho.mp (hu.mp h)) v w
  obtain ⟨x, -⟩ := hn (Classical.arbitrary V)
  refine ⟨fun v => ⟨isLCA_iff_cluster, isUniqueLCA_iff_cluster hG,
    fun ⟨A, h⟩ => ⟨A, h, Finset.card_le_card h.common⟩,
    fun ⟨A, h⟩ => ⟨A, h, Finset.card_le_card h.isLCA.common⟩⟩,
    relevant_iff_edges hG hn, hu, ⟨hp, hk ∘ hj⟩, ⟨hj ∘ hp, hk⟩, hu.trans ho, ?_, ?_,
    realize_grounded ⟨x⟩⟩
  · constructor
    · intro h
      have h' := hu.mpr h
      refine ⟨Equiv.ofBijective d (hb h'), fun v w hw => ((hc h' v w).mp hw).1, ?_⟩
      intro v w e
      exact lt_of_le_not_ge ((ho.mp h v w).mpr (.single e))
        (fun k => hG v (TransGen.head' e ((ho.mp h w v).mp k)))
    · rintro ⟨e, hcov, hlt⟩
      exact ho.mpr (order_of_hasse hf hi hn e hcov hlt)
  · constructor
    · rintro ⟨bij, he⟩
      have h : unique := hu.mpr (ho.mpr (order_of_hasse hf hi hn (Equiv.ofBijective d bij)
        (fun v w => (he v w).mpr) (fun v w e => ((he v w).mp e).lt)))
      exact ⟨fun v w e => ((hc h v w).mp ((he v w).mp e)).2, h⟩
    · rintro ⟨hs, h⟩
      exact ⟨hb h, fun v w => ⟨fun e => (hc h v w).mpr ⟨e, hs v w e⟩,
        fun c => ((hc h v w).mp c).1⟩⟩

end Phylogenetics.LCA
