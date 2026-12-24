/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Leaf-labelled tree-child networks with one reticulation

This module proves
`WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.leafLabelledTreeChildCount_one`:
for $\ell \ge 1$ the number of leaf-labelled tree-child networks with one reticulation and $\ell$
leaves is
$$\tilde T_{1,\ell} = \ell!\Bigl(\frac{\ell}{2^{\ell}}\binom{2\ell}{\ell} - 2^{\ell - 1}\Bigr),$$
so that $\tilde T_{1,3} = 21$.

## Proof outline

* A permutation of the vertices that fixes every labelled leaf and preserves the edges of a
  tree-child network is the identity, so the isomorphism classes of networks on `Fin m` are
  exactly $1/m!$ of the labelled ones.
* Adding a sentinel above the root, the labelled networks are counted on an active vertex set by
  deleting the leaf with the largest label. It hangs below a tree vertex, whose suppression may or
  may not create a double edge, or below the reticulation. Subdividing edges, adding leaves and
  adding the reticulation are bijections onto these cases, which gives the recursion
  $\tilde T_{1,\ell+1} = (2\ell + 2)\,\tilde T_{1,\ell} + (\ell + 1)(2\ell - 1)!!$ for
  $\ell \ge 1$, with the labelled planted binary trees counted along the way.
* Solving the recursion gives the closed form.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, Theorem 3(i) with the display
  after Eq. (4).
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

section Helpers

variable {V : Type*}

/-- In-neighbours. -/
private def inN (G : Digraph V) (v : V) : Set V := {u | G.Adj u v}

/-- Out-neighbours. -/
private def outN (G : Digraph V) (v : V) : Set V := {w | G.Adj v w}

/-- Required in-degree. -/
private def rin [DecidableEq V] (s : V) (R : Finset V) (v : V) : ℕ :=
  if v = s then 0 else if v ∈ R then 2 else 1

/-- Required out-degree. -/
private def rout [DecidableEq V] {ℓ : ℕ} (s : V) (U R : Finset V) (f : Fin ℓ → V) (v : V) : ℕ :=
  if v = s then 1 else if ∃ i, f i = v then 0 else if v ∈ U ∨ v ∈ R then 1 else 2

/-- Planted networks with active vertex set `A`, sentinel `s`, unary vertices `U`,
reticulations `R` and leaf labelling `f`. -/
private structure Valid [DecidableEq V] (A : Finset V) (s : V) (U R : Finset V) {ℓ : ℕ}
    (G : Digraph V) (f : Fin ℓ → V) : Prop where
  supp : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ A
  acyc : G.IsAcyclic
  inj : Function.Injective f
  leafA : ∀ i, f i ∈ A
  leafS : ∀ i, f i ≠ s
  leafU : ∀ i, f i ∉ U
  leafR : ∀ i, f i ∉ R
  indeg : ∀ v ∈ A, (inN G v).ncard = rin s R v
  outdeg : ∀ v ∈ A, (outN G v).ncard = rout s U R f v

/-- The type of valid planted networks. -/
private abbrev Net [DecidableEq V] (A : Finset V) (s : V) (U R : Finset V) (ℓ : ℕ) : Type _ :=
  {p : Digraph V × (Fin ℓ → V) // Valid A s U R p.1 p.2}

private theorem acyclic_of_rank {G : Digraph V} (r : V → ℕ) (h : ∀ a b, G.Adj a b → r a < r b) :
    G.IsAcyclic := by
  have key : ∀ {a b}, Relation.TransGen G.Adj a b → r a < r b := by
    intro a b hab
    induction hab with
    | single h' => exact h _ _ h'
    | tail _ h' ih => exact ih.trans (h _ _ h')
  exact fun v hv => lt_irrefl _ (key hv)

private theorem exists_rank [Finite V] {G : Digraph V} (hG : G.IsAcyclic) :
    ∃ r : V → ℕ, ∀ a b, G.Adj a b → r a < r b := by
  have := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := hG.exists_isTopologicalOrder
  exact ⟨fun v => σ v, fun a b h => Fin.lt_def.mp (hσ h)⟩

private instance digraph_finite [Finite V] : Finite (Digraph V) :=
  Finite.of_injective Digraph.Adj Digraph.adj_injective

@[simp] private theorem mem_inN {G : Digraph V} {a v : V} : a ∈ inN G v ↔ G.Adj a v := Iff.rfl

@[simp] private theorem mem_outN {G : Digraph V} {a v : V} : a ∈ outN G v ↔ G.Adj v a :=
  Iff.rfl

private theorem card_eq_sum_fiber {X κ : Type*} [Finite X] (K : Finset κ) (P : X → κ → Prop)
    (hex : ∀ x, ∃ k ∈ K, P x k) (huniq : ∀ x k k', P x k → P x k' → k = k') :
    Nat.card X = ∑ k ∈ K, Nat.card {x // P x k} := by
  classical
  let e : X ≃ Σ k : K, {x // P x k} :=
    { toFun := fun x => ⟨⟨Classical.choose (hex x), (Classical.choose_spec (hex x)).1⟩, x,
        (Classical.choose_spec (hex x)).2⟩
      invFun := fun y => y.2.1
      left_inv := fun x => rfl
      right_inv := by
        rintro ⟨⟨k, hk⟩, x, hx⟩
        have : Classical.choose (hex x) = k := huniq x _ _ (Classical.choose_spec (hex x)).2 hx
        subst this
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_coe_sort K (fun k => Nat.card {x // P x k})

private theorem card_prod_subtype_const {α β : Type*} [Finite α] [Finite β] (P : α → β → Prop)
    (k : ℕ) (h : ∀ a, Nat.card {b // P a b} = k) :
    Nat.card {q : α × β // P q.1 q.2} = Nat.card α * k := by
  have := Fintype.ofFinite α
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype P), Nat.card_sigma,
    Finset.sum_congr rfl (fun a _ => h a), Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul]

variable [DecidableEq V]

private theorem rout_eq_zero {ℓ : ℕ} {s : V} {U R : Finset V} {f : Fin ℓ → V} {v : V} :
    rout s U R f v = 0 ↔ v ≠ s ∧ ∃ i, f i = v := by
  unfold rout
  split_ifs <;> simp_all

private theorem rout_leaf {ℓ : ℕ} {s : V} {U R : Finset V} {f : Fin ℓ → V} (i : Fin ℓ)
    (hi : f i ≠ s) : rout s U R f (f i) = 0 :=
  rout_eq_zero.mpr ⟨hi, i, rfl⟩

namespace Valid

variable {A : Finset V} {s : V} {U R : Finset V} {ℓ : ℕ} {G : Digraph V} {f : Fin ℓ → V}

private theorem reach [Finite V] (h : Valid A s U R G f) :
    ∀ v ∈ A, Relation.ReflTransGen G.Adj s v := by
  have hwf := Digraph.isAcyclic_iff_wellFounded.mp h.acyc
  intro v
  refine hwf.induction (C := fun v => v ∈ A → Relation.ReflTransGen G.Adj s v) v ?_
  intro v ih hv
  by_cases hvs : v = s
  · subst hvs
    exact .refl
  · have hin := h.indeg v hv
    have hne : (inN G v).Nonempty := by
      rw [← Set.ncard_pos, hin]
      unfold rin
      split_ifs <;> omega
    obtain ⟨u, hu⟩ := hne
    exact (ih u hu (h.supp u v hu).1).tail hu

private theorem exists_sink [Finite V] (h : Valid A s U R G f) (hA : A.Nonempty) :
    ∃ v ∈ A, ∀ w, ¬ G.Adj v w := by
  obtain ⟨r, hr⟩ := exists_rank h.acyc
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image A r hA
  exact ⟨v, hv, fun w hw => absurd (hmax w (h.supp v w hw).2) (not_le.mpr (hr v w hw))⟩

private theorem exists_leaf [Finite V] (h : Valid A s U R G f) (hA : A.Nonempty) :
    ∃ i, f i ∈ A := by
  obtain ⟨v, hv, hsink⟩ := h.exists_sink hA
  have h0 : (outN G v).ncard = 0 := by
    rw [Set.ncard_eq_zero]
    exact Set.eq_empty_iff_forall_notMem.mpr hsink
  rw [h.outdeg v hv, rout_eq_zero] at h0
  obtain ⟨-, i, rfl⟩ := h0
  exact ⟨i, hv⟩

private theorem mem_R_of_two_parents [Finite V] (h : Valid A s U R G f) {a b c : V}
    (ha : G.Adj a c) (hb : G.Adj b c) (hab : a ≠ b) : c ∈ R := by
  have hc := (h.supp a c ha).2
  have h2 : 2 ≤ (inN G c).ncard := by
    rw [← Set.ncard_pair hab]
    exact Set.ncard_le_ncard (by
      intro x hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb)
  rw [h.indeg c hc] at h2
  unfold rin at h2
  split_ifs at h2 with h1 h3
  · omega
  · exact h3
  · omega

end Valid


/-! ### Subdivision and suppression of a unary vertex -/

/-- Subdivide the edge `e` by the new vertex `x`. -/
private def subdiv (G : Digraph V) (x : V) (e : V × V) : Digraph V where
  Adj a b := (G.Adj a b ∧ ¬ (a = e.1 ∧ b = e.2)) ∨ (a = e.1 ∧ b = x) ∨ (a = x ∧ b = e.2)

/-- Suppress the unary vertex `x`. -/
private def suppr (G : Digraph V) (x : V) : Digraph V where
  Adj a b := (G.Adj a b ∧ a ≠ x ∧ b ≠ x) ∨ (G.Adj a x ∧ G.Adj x b)

/-- Suppressing `x` creates no double edge. -/
private def SuppOK (G : Digraph V) (x : V) : Prop :=
  ∀ u c, G.Adj u x → G.Adj x c → ¬ G.Adj u c

omit [DecidableEq V] in
@[simp] private theorem subdiv_adj {G : Digraph V} {x : V} {e : V × V} {a b : V} :
    (subdiv G x e).Adj a b ↔
      (G.Adj a b ∧ ¬ (a = e.1 ∧ b = e.2)) ∨ (a = e.1 ∧ b = x) ∨ (a = x ∧ b = e.2) :=
  Iff.rfl

omit [DecidableEq V] in
@[simp] private theorem suppr_adj {G : Digraph V} {x : V} {a b : V} :
    (suppr G x).Adj a b ↔ (G.Adj a b ∧ a ≠ x ∧ b ≠ x) ∨ (G.Adj a x ∧ G.Adj x b) :=
  Iff.rfl

omit [DecidableEq V] in
private theorem suppr_subdiv {G : Digraph V} {x : V} {e : V × V}
    (hGx : ∀ a b, G.Adj a b → a ≠ x ∧ b ≠ x) (he : G.Adj e.1 e.2) :
    suppr (subdiv G x e) x = G := by
  have he1 := (hGx _ _ he).1
  have he2 := (hGx _ _ he).2
  ext a b
  simp only [suppr_adj, subdiv_adj]
  constructor
  · rintro (⟨(⟨hab, -⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩), hax, hbx⟩ | ⟨h1, h2⟩)
    · exact hab
    · exact absurd rfl hbx
    · exact absurd rfl hax
    · rcases h1 with ⟨h1, -⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
      · exact absurd rfl (hGx _ _ h1).2
      · rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, rfl⟩
        · exact absurd rfl (hGx _ _ h2).1
        · exact absurd h2.symm he1
        · exact he
      · exact absurd h1.symm he2
  · intro hab
    by_cases hae : a = e.1 ∧ b = e.2
    · obtain ⟨rfl, rfl⟩ := hae
      simp
    · exact Or.inl ⟨Or.inl ⟨hab, hae⟩, (hGx _ _ hab).1, (hGx _ _ hab).2⟩

private theorem rout_insert {ℓ : ℕ} {s : V} {U R : Finset V} {f : Fin ℓ → V} {x v : V}
    (hv : v ≠ x) : rout s (insert x U) R f v = rout s U R f v := by
  unfold rout
  simp [Finset.mem_insert, hv]

private theorem valid_subdiv [Finite V] {A : Finset V} {s : V} {U R : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} {x : V} {e : V × V}
    (h : Valid (A.erase x) s U R G f) (hxA : x ∈ A) (hxs : x ≠ s) (hxR : x ∉ R)
    (he : G.Adj e.1 e.2) : Valid A s (insert x U) R (subdiv G x e) f := by
  have hGx : ∀ a b, G.Adj a b → a ≠ x ∧ b ≠ x := fun a b hab =>
    ⟨Finset.ne_of_mem_erase (h.supp a b hab).1, Finset.ne_of_mem_erase (h.supp a b hab).2⟩
  have he1 := (hGx _ _ he).1
  have he2 := (hGx _ _ he).2
  have hfx : ∀ i, f i ≠ x := fun i => Finset.ne_of_mem_erase (h.leafA i)
  refine ⟨?_, ?_, h.inj, fun i => Finset.mem_of_mem_erase (h.leafA i), h.leafS, ?_, h.leafR,
    ?_, ?_⟩
  · rintro a b (⟨hab, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Finset.mem_of_mem_erase (h.supp a b hab).1,
        Finset.mem_of_mem_erase (h.supp a b hab).2⟩
    · exact ⟨Finset.mem_of_mem_erase (h.supp _ _ he).1, hxA⟩
    · exact ⟨hxA, Finset.mem_of_mem_erase (h.supp _ _ he).2⟩
  · obtain ⟨r, hr⟩ := exists_rank h.acyc
    refine acyclic_of_rank (fun v => if v = x then 2 * r e.2 - 1 else 2 * r v) ?_
    have h12 := hr _ _ he
    rintro a b (⟨hab, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have := hr a b hab
      simp only [(hGx a b hab).1, (hGx a b hab).2, ite_false]
      omega
    · simp only [he1, ite_false, ite_true]
      omega
    · simp only [he2, ite_false, ite_true]
      omega
  · intro i
    simp [Finset.mem_insert, hfx i, h.leafU i]
  · intro v hv
    by_cases hvx : v = x
    · subst hvx
      have : inN (subdiv G v e) v = {e.1} := by
        ext a
        simp only [mem_inN, subdiv_adj, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd rfl (hGx _ _ h1).2
          · exact h1
          · exact absurd h1.symm he2
        · rintro rfl
          simp
      rw [this, Set.ncard_singleton]
      unfold rin
      simp [hxs, hxR]
    · have hv' : v ∈ A.erase x := Finset.mem_erase.mpr ⟨hvx, hv⟩
      rw [← h.indeg v hv']
      by_cases hve : v = e.2
      · subst hve
        have : inN (subdiv G x e) e.2 = insert x (inN G e.2 \ {e.1}) := by
          ext a
          simp only [mem_inN, subdiv_adj, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨-, h1⟩ | ⟨h1, -⟩)
            · exact Or.inr ⟨h1, fun h3 => h2 ⟨h3, trivial⟩⟩
            · exact absurd h1 hvx
            · exact Or.inl h1
          · rintro (rfl | ⟨h1, h2⟩)
            · simp
            · exact Or.inl ⟨h1, fun h3 => h2 h3.1⟩
        rw [this, Set.ncard_exchange (fun h' => (hGx _ _ h').1 rfl) (show G.Adj e.1 e.2 from he)]
      · congr 1
        ext a
        simp only [mem_inN, subdiv_adj]
        constructor
        · rintro (⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩)
          · exact h1
          · exact absurd h1 hvx
          · exact absurd h1 hve
        · intro h1
          exact Or.inl ⟨h1, fun h3 => hve h3.2⟩
  · intro v hv
    by_cases hvx : v = x
    · subst hvx
      have : outN (subdiv G v e) v = {e.2} := by
        ext a
        simp only [mem_outN, subdiv_adj, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd rfl (hGx _ _ h1).1
          · exact absurd h1.symm he1
          · exact h1
        · rintro rfl
          simp
      rw [this, Set.ncard_singleton]
      unfold rout
      have : ¬ ∃ i, f i = v := fun ⟨i, hi⟩ => hfx i hi
      simp [hxs, this]
    · have hv' : v ∈ A.erase x := Finset.mem_erase.mpr ⟨hvx, hv⟩
      rw [rout_insert hvx, ← h.outdeg v hv']
      by_cases hve : v = e.1
      · subst hve
        have : outN (subdiv G x e) e.1 = insert x (outN G e.1 \ {e.2}) := by
          ext a
          simp only [mem_outN, subdiv_adj, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨-, h1⟩ | ⟨h1, -⟩)
            · exact Or.inr ⟨h1, fun h3 => h2 ⟨trivial, h3⟩⟩
            · exact Or.inl h1
            · exact absurd h1 hvx
          · rintro (rfl | ⟨h1, h2⟩)
            · simp
            · exact Or.inl ⟨h1, fun h3 => h2 h3.2⟩
        rw [this, Set.ncard_exchange (fun h' => (hGx _ _ h').2 rfl) (show G.Adj e.1 e.2 from he)]
      · congr 1
        ext a
        simp only [mem_outN, subdiv_adj]
        constructor
        · rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
          · exact h1
          · exact absurd h1 hve
          · exact absurd h1 hvx
        · intro h1
          exact Or.inl ⟨h1, fun h3 => hve h3.1⟩

private theorem valid_suppr [Finite V] {A : Finset V} {s : V} {U R : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} {x : V}
    (h : Valid A s (insert x U) R G f) (hxA : x ∈ A) (hxs : x ≠ s) (hxR : x ∉ R)
    (hok : SuppOK G x) :
    ∃ u c, G.Adj u x ∧ G.Adj x c ∧ Valid (A.erase x) s U R (suppr G x) f ∧
      subdiv (suppr G x) x (u, c) = G := by
  have hfx : ∀ i, f i ≠ x := fun i hi => h.leafU i (hi ▸ Finset.mem_insert_self _ _)
  have hin : (inN G x).ncard = 1 := by
    rw [h.indeg x hxA]
    unfold rin
    simp [hxs, hxR]
  have hout : (outN G x).ncard = 1 := by
    rw [h.outdeg x hxA]
    unfold rout
    have : ¬ ∃ i, f i = x := fun ⟨i, hi⟩ => hfx i hi
    simp [hxs, this]
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hin
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hout
  have hpar : ∀ a, G.Adj a x ↔ a = u := fun a => by
    rw [← mem_inN, hu, Set.mem_singleton_iff]
  have hch : ∀ b, G.Adj x b ↔ b = c := fun b => by
    rw [← mem_outN, hc, Set.mem_singleton_iff]
  have hux : G.Adj u x := (hpar u).mpr rfl
  have hxc : G.Adj x c := (hch c).mpr rfl
  have huc : ¬ G.Adj u c := hok u c hux hxc
  have hu_ne : u ≠ x := fun h' => h.acyc.irrefl x (h' ▸ hux)
  have hc_ne : c ≠ x := fun h' => h.acyc.irrefl x (h' ▸ hxc)
  have huA := (h.supp _ _ hux).1
  have hcA := (h.supp _ _ hxc).2
  refine ⟨u, c, hux, hxc, ⟨?_, ?_, h.inj, fun i => Finset.mem_erase.mpr ⟨hfx i, h.leafA i⟩,
    h.leafS, fun i hi => h.leafU i (Finset.mem_insert_of_mem hi), h.leafR, ?_, ?_⟩, ?_⟩
  · rintro a b (⟨hab, hax, hbx⟩ | ⟨h1, h2⟩)
    · exact ⟨Finset.mem_erase.mpr ⟨hax, (h.supp a b hab).1⟩,
        Finset.mem_erase.mpr ⟨hbx, (h.supp a b hab).2⟩⟩
    · rw [hpar] at h1
      rw [hch] at h2
      subst h1 h2
      exact ⟨Finset.mem_erase.mpr ⟨hu_ne, huA⟩, Finset.mem_erase.mpr ⟨hc_ne, hcA⟩⟩
  · obtain ⟨r, hr⟩ := exists_rank h.acyc
    refine acyclic_of_rank r ?_
    rintro a b (⟨hab, -, -⟩ | ⟨h1, h2⟩)
    · exact hr a b hab
    · exact (hr _ _ h1).trans (hr _ _ h2)
  · intro v hv
    obtain ⟨hvx, hvA⟩ := Finset.mem_erase.mp hv
    rw [← h.indeg v hvA]
    by_cases hvc : v = c
    · subst hvc
      have : inN (suppr G x) v = insert u (inN G v \ {x}) := by
        ext a
        simp only [mem_inN, suppr_adj, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, hpar]
        constructor
        · rintro (⟨h1, h2, -⟩ | ⟨h1, -⟩)
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl h1
        · rintro (rfl | ⟨h1, h2⟩)
          · exact Or.inr ⟨rfl, hxc⟩
          · exact Or.inl ⟨h1, h2, hvx⟩
      rw [this, Set.ncard_exchange huc hxc]
    · congr 1
      ext a
      simp only [mem_inN, suppr_adj, hch]
      constructor
      · rintro (⟨h1, -, -⟩ | ⟨-, h1⟩)
        · exact h1
        · exact absurd h1 hvc
      · intro h1
        refine Or.inl ⟨h1, ?_, hvx⟩
        rintro rfl
        exact hvc ((hch v).mp h1)
  · intro v hv
    obtain ⟨hvx, hvA⟩ := Finset.mem_erase.mp hv
    rw [← rout_insert hvx, ← h.outdeg v hvA]
    by_cases hvu : v = u
    · subst hvu
      have : outN (suppr G x) v = insert c (outN G v \ {x}) := by
        ext a
        simp only [mem_outN, suppr_adj, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, hch]
        constructor
        · rintro (⟨h1, -, h2⟩ | ⟨-, h1⟩)
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl h1
        · rintro (rfl | ⟨h1, h2⟩)
          · exact Or.inr ⟨hux, rfl⟩
          · exact Or.inl ⟨h1, hvx, h2⟩
      rw [this, Set.ncard_exchange huc hux]
    · congr 1
      ext a
      simp only [mem_outN, suppr_adj, hpar]
      constructor
      · rintro (⟨h1, -, -⟩ | ⟨h1, -⟩)
        · exact h1
        · exact absurd h1 hvu
      · intro h1
        refine Or.inl ⟨h1, hvx, ?_⟩
        rintro rfl
        exact hvu ((hpar v).mp h1)
  · ext a b
    simp only [subdiv_adj, suppr_adj]
    constructor
    · rintro (⟨(⟨hab, -, -⟩ | ⟨h1, h2⟩), hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hab
      · rw [hpar] at h1
        rw [hch] at h2
        subst h1 h2
        exact absurd ⟨rfl, rfl⟩ hne
      · exact hux
      · exact hxc
    · intro hab
      by_cases hbx : b = x
      · subst hbx
        exact Or.inr (Or.inl ⟨(hpar a).mp hab, rfl⟩)
      by_cases hax : a = x
      · subst hax
        exact Or.inr (Or.inr ⟨rfl, (hch b).mp hab⟩)
      refine Or.inl ⟨Or.inl ⟨hab, hax, hbx⟩, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact huc hab

omit [DecidableEq V] in
private theorem suppOK_subdiv {G : Digraph V} {x : V} {e : V × V}
    (hGx : ∀ a b, G.Adj a b → a ≠ x ∧ b ≠ x) (he : G.Adj e.1 e.2) : SuppOK (subdiv G x e) x := by
  have he1 := (hGx _ _ he).1
  have he2 := (hGx _ _ he).2
  intro u c hu hc huc
  simp only [subdiv_adj] at hu hc huc
  rcases hu with ⟨h1, -⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩
  · exact (hGx _ _ h1).2 rfl
  · rcases hc with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, rfl⟩
    · exact (hGx _ _ h2).1 rfl
    · exact he1 h2.symm
    · rcases huc with ⟨-, h3⟩ | ⟨-, h3⟩ | ⟨h3, -⟩
      · exact h3 ⟨rfl, rfl⟩
      · exact he2 h3
      · exact he1 h3
  · exact he2 h1.symm

omit [DecidableEq V] in
private theorem subdiv_adj_x {G : Digraph V} {x : V} {e : V × V}
    (hGx : ∀ a b, G.Adj a b → a ≠ x ∧ b ≠ x) (he2 : e.2 ≠ x) (a : V) :
    (subdiv G x e).Adj a x ↔ a = e.1 := by
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd rfl (hGx _ _ h).2
    · exact h
    · exact absurd h.symm he2
  · rintro rfl
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

omit [DecidableEq V] in
private theorem subdiv_x_adj {G : Digraph V} {x : V} {e : V × V}
    (hGx : ∀ a b, G.Adj a b → a ≠ x ∧ b ≠ x) (he1 : e.1 ≠ x) (b : V) :
    (subdiv G x e).Adj x b ↔ b = e.2 := by
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd rfl (hGx _ _ h).1
    · exact absurd h.symm he1
    · exact h
  · rintro rfl
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Subdivision is a bijection onto the networks where `x` is suppressible. -/
private theorem card_suppOK [Finite V] {A : Finset V} {s : V} {U R : Finset V} {ℓ : ℕ} {x : V}
    (Q : V × V → Prop) (hxA : x ∈ A) (hxs : x ≠ s) (hxR : x ∉ R) :
    Nat.card {N : Net A s (insert x U) R ℓ //
        SuppOK N.1.1 x ∧ ∀ e : V × V, N.1.1.Adj e.1 x → N.1.1.Adj x e.2 → Q e} =
      Nat.card {q : Net (A.erase x) s U R ℓ × (V × V) // q.1.1.1.Adj q.2.1 q.2.2 ∧ Q q.2} := by
  have hGx : ∀ (q : Net (A.erase x) s U R ℓ) a b, q.1.1.Adj a b → a ≠ x ∧ b ≠ x :=
    fun q a b hab => ⟨Finset.ne_of_mem_erase (q.2.supp a b hab).1,
      Finset.ne_of_mem_erase (q.2.supp a b hab).2⟩
  refine (Nat.card_eq_of_bijective
    (fun q => ⟨⟨(subdiv q.1.1.1.1 x q.1.2, q.1.1.1.2), valid_subdiv q.1.1.2 hxA hxs hxR q.2.1⟩,
      suppOK_subdiv (hGx q.1.1) q.2.1, fun e h1 h2 => by
        have hx := hGx q.1.1
        have he1 := (hx _ _ q.2.1).1
        have he2 := (hx _ _ q.2.1).2
        rw [subdiv_adj_x hx he2] at h1
        rw [subdiv_x_adj hx he1] at h2
        have : e = q.1.2 := Prod.ext h1 h2
        rw [this]
        exact q.2.2⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨⟨⟨G1, f1⟩, h1⟩, e1⟩, he1, _⟩ ⟨⟨⟨⟨G2, f2⟩, h2⟩, e2⟩, he2, _⟩ heq
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
    obtain ⟨hG, hf⟩ := heq
    have hx1 := hGx ⟨(G1, f1), h1⟩
    have hx2 := hGx ⟨(G2, f2), h2⟩
    have hE1 : e1.1 = e2.1 := by
      have : (subdiv G2 x e2).Adj e1.1 x := by
        rw [← hG]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      exact (subdiv_adj_x hx2 (hx2 _ _ he2).2 _).mp this
    have hE2 : e1.2 = e2.2 := by
      have : (subdiv G2 x e2).Adj x e1.2 := by
        rw [← hG]
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      exact (subdiv_x_adj hx2 (hx2 _ _ he2).1 _).mp this
    have hGG : G1 = G2 :=
      calc G1 = suppr (subdiv G1 x e1) x := (suppr_subdiv (G := G1) hx1 he1).symm
        _ = suppr (subdiv G2 x e2) x := by rw [hG]
        _ = G2 := suppr_subdiv (G := G2) hx2 he2
    subst hGG hf
    have : e1 = e2 := Prod.ext hE1 hE2
    subst this
    rfl
  · rintro ⟨⟨⟨G, f⟩, h⟩, hok, hQ⟩
    obtain ⟨u, c, hux, hxc, hv, heq⟩ := valid_suppr h hxA hxs hxR hok
    refine ⟨⟨⟨⟨(suppr G x, f), hv⟩, (u, c)⟩, (Or.inr ⟨hux, hxc⟩ : (suppr G x).Adj u c),
      hQ (u, c) hux hxc⟩, ?_⟩
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨heq, trivial⟩

/-! ### Adding a labelled leaf -/

/-- Add the leaf `lam` below `p`. -/
private def addLeaf (G : Digraph V) (p lam : V) : Digraph V where
  Adj a b := G.Adj a b ∨ (a = p ∧ b = lam)

omit [DecidableEq V] in
@[simp] private theorem addLeaf_adj {G : Digraph V} {p lam a b : V} :
    (addLeaf G p lam).Adj a b ↔ G.Adj a b ∨ (a = p ∧ b = lam) := Iff.rfl

omit [DecidableEq V] in
private theorem exists_snoc {ℓ : ℕ} {f : Fin ℓ → V} {lam v : V} :
    (∃ i, (Fin.snoc f lam : Fin (ℓ + 1) → V) i = v) ↔ (∃ i, f i = v) ∨ lam = v := by
  rw [Fin.exists_fin_succ']
  simp

omit [DecidableEq V] in
private theorem snoc_cases {ℓ : ℕ} {f : Fin ℓ → V} {lam : V} (i : Fin (ℓ + 1)) :
    (Fin.snoc f lam : Fin (ℓ + 1) → V) i = lam ∨
      ∃ j, (Fin.snoc f lam : Fin (ℓ + 1) → V) i = f j := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j => exact Or.inr ⟨j, by simp⟩

private theorem valid_addLeaf [Finite V] {A : Finset V} {s : V} {R : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} {p lam : V}
    (h : Valid (A.erase lam) s {p} R G f) (hlA : lam ∈ A) (hls : lam ≠ s) (hlR : lam ∉ R)
    (hpA : p ∈ A) (hps : p ≠ s) (hpl : p ≠ lam) (hpR : p ∉ R) :
    Valid A s ∅ R (addLeaf G p lam) (Fin.snoc f lam : Fin (ℓ + 1) → V) := by
  have hGl : ∀ a b, G.Adj a b → a ≠ lam ∧ b ≠ lam := fun a b hab =>
    ⟨Finset.ne_of_mem_erase (h.supp a b hab).1, Finset.ne_of_mem_erase (h.supp a b hab).2⟩
  have hfl : ∀ i, f i ≠ lam := fun i => Finset.ne_of_mem_erase (h.leafA i)
  have hfp : ∀ i, f i ≠ p := fun i hi => h.leafU i (by simp [hi])
  refine ⟨?_, ?_, Fin.snoc_injective_of_injective h.inj (by rintro ⟨i, hi⟩; exact hfl i hi),
    ?_, ?_, fun i => Finset.notMem_empty _, ?_, ?_, ?_⟩
  · rintro a b (hab | ⟨rfl, rfl⟩)
    · exact ⟨Finset.mem_of_mem_erase (h.supp a b hab).1,
        Finset.mem_of_mem_erase (h.supp a b hab).2⟩
    · exact ⟨hpA, hlA⟩
  · obtain ⟨r, hr⟩ := exists_rank h.acyc
    refine acyclic_of_rank (fun v => if v = lam then r p + 1 else r v) ?_
    rintro a b (hab | ⟨rfl, rfl⟩)
    · simp only [(hGl a b hab).1, (hGl a b hab).2, ite_false]
      exact hr a b hab
    · simp [hpl]
  · intro i
    rcases snoc_cases (f := f) (lam := lam) i with hi | ⟨j, hj⟩
    · rw [hi]
      exact hlA
    · rw [hj]
      exact Finset.mem_of_mem_erase (h.leafA j)
  · intro i
    rcases snoc_cases (f := f) (lam := lam) i with hi | ⟨j, hj⟩
    · rw [hi]
      exact hls
    · rw [hj]
      exact h.leafS j
  · intro i
    rcases snoc_cases (f := f) (lam := lam) i with hi | ⟨j, hj⟩
    · rw [hi]
      exact hlR
    · rw [hj]
      exact h.leafR j
  · intro v hv
    by_cases hvl : v = lam
    · subst hvl
      have : inN (addLeaf G p v) v = {p} := by
        ext a
        simp only [mem_inN, addLeaf_adj, Set.mem_singleton_iff]
        constructor
        · rintro (h1 | ⟨h1, -⟩)
          · exact absurd rfl (hGl _ _ h1).2
          · exact h1
        · rintro rfl
          simp
      rw [this, Set.ncard_singleton]
      unfold rin
      simp [hls, hlR]
    · rw [← h.indeg v (Finset.mem_erase.mpr ⟨hvl, hv⟩)]
      congr 1
      ext a
      simp [hvl]
  · intro v hv
    by_cases hvl : v = lam
    · subst hvl
      have : outN (addLeaf G p v) v = ∅ := by
        ext a
        simp only [mem_outN, addLeaf_adj, Set.mem_empty_iff_false, iff_false]
        rintro (h1 | ⟨h1, -⟩)
        · exact (hGl _ _ h1).1 rfl
        · exact hpl h1.symm
      rw [this, Set.ncard_empty, eq_comm, rout_eq_zero]
      exact ⟨hls, Fin.last ℓ, by simp⟩
    · have hv' : v ∈ A.erase lam := Finset.mem_erase.mpr ⟨hvl, hv⟩
      by_cases hvp : v = p
      · subst hvp
        have : outN (addLeaf G v lam) v = insert lam (outN G v) := by
          ext a
          simp only [mem_outN, addLeaf_adj, Set.mem_insert_iff, true_and]
          exact or_comm
        rw [this, Set.ncard_insert_of_notMem (fun h1 => (hGl _ _ h1).2 rfl), h.outdeg v hv']
        unfold rout
        have h1 : ¬ ∃ i, f i = v := fun ⟨i, hi⟩ => hfp i hi
        have h2 : ¬ ∃ i, (Fin.snoc f lam : Fin (ℓ + 1) → V) i = v := by
          rw [exists_snoc]
          rintro (h3 | h3)
          · exact h1 h3
          · exact hpl h3.symm
        simp [hps, h1, h2, hpR]
      · have : outN (addLeaf G p lam) v = outN G v := by
          ext a
          simp [hvp]
        rw [this, h.outdeg v hv']
        unfold rout
        have : (∃ i, (Fin.snoc f lam : Fin (ℓ + 1) → V) i = v) ↔ ∃ i, f i = v := by
          rw [exists_snoc]
          constructor
          · rintro (h3 | h3)
            · exact h3
            · exact absurd h3.symm hvl
          · exact Or.inl
        simp only [this, Finset.mem_singleton, hvp, Finset.notMem_empty, false_or]

private theorem valid_delLeaf [Finite V] {A : Finset V} {s : V} {R : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin (ℓ + 1) → V} {p lam : V}
    (h : Valid A s ∅ R G f) (hfl : f (Fin.last ℓ) = lam) (hpl : G.Adj p lam) (hps : p ≠ s)
    (hpR : p ∉ R) :
    Valid (A.erase lam) s {p} R (Digraph.mk fun a b => G.Adj a b ∧ b ≠ lam) (Fin.init f) ∧
      addLeaf (Digraph.mk fun a b => G.Adj a b ∧ b ≠ lam) p lam = G := by
  have hlA : lam ∈ A := hfl ▸ h.leafA _
  have hls : lam ≠ s := hfl ▸ h.leafS _
  have hlR : lam ∉ R := hfl ▸ h.leafR _
  have hlout : ∀ b, ¬ G.Adj lam b := by
    intro b hb
    have h0 : (outN G lam).ncard = 0 := by
      rw [h.outdeg lam hlA, rout_eq_zero]
      exact ⟨hls, _, hfl⟩
    rw [Set.ncard_eq_zero] at h0
    have : b ∈ outN G lam := hb
    rw [h0] at this
    exact this
  have hlin : ∀ a, G.Adj a lam ↔ a = p := by
    have h1 : (inN G lam).ncard = 1 := by
      rw [h.indeg lam hlA]
      unfold rin
      simp [hls, hlR]
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp h1
    have hpq : p = q := by
      have : p ∈ inN G lam := hpl
      rw [hq] at this
      exact this
    intro a
    rw [← mem_inN, hq, Set.mem_singleton_iff, hpq]
  have hpA := (h.supp _ _ hpl).1
  have hfp : ∀ i, f i ≠ p := by
    intro i hi
    have h0 : (outN G p).ncard = 0 := by
      rw [h.outdeg p hpA, rout_eq_zero]
      exact ⟨hps, i, hi⟩
    rw [Set.ncard_eq_zero] at h0
    have : lam ∈ outN G p := hpl
    rw [h0] at this
    exact this
  have hfl' : ∀ j : Fin ℓ, f j.castSucc ≠ lam := fun j hj =>
    (Fin.castSucc_lt_last j).ne (h.inj (hj.trans hfl.symm))
  refine ⟨⟨?_, ?_, h.inj.comp (Fin.castSucc_injective ℓ), ?_, fun j => h.leafS _, ?_,
    fun j => h.leafR _, ?_, ?_⟩, ?_⟩
  · rintro a b ⟨hab, hb⟩
    exact ⟨Finset.mem_erase.mpr ⟨fun h' => hlout b (h' ▸ hab), (h.supp a b hab).1⟩,
      Finset.mem_erase.mpr ⟨hb, (h.supp a b hab).2⟩⟩
  · exact Digraph.isAcyclic_of_le (fun a b hab => hab.1) h.acyc
  · intro j
    exact Finset.mem_erase.mpr ⟨hfl' j, h.leafA _⟩
  · intro j hj
    exact hfp _ (Finset.mem_singleton.mp hj)
  · intro v hv
    obtain ⟨hvl, hvA⟩ := Finset.mem_erase.mp hv
    rw [← h.indeg v hvA]
    congr 1
    ext a
    simp [hvl]
  · intro v hv
    obtain ⟨hvl, hvA⟩ := Finset.mem_erase.mp hv
    have hex : (∃ j, Fin.init f j = v) ↔ ∃ i, f i = v := by
      rw [Fin.exists_fin_succ' (P := fun i => f i = v), hfl]
      simp only [Fin.init]
      constructor
      · exact Or.inl
      · rintro (h3 | h3)
        · exact h3
        · exact absurd h3.symm hvl
    by_cases hvp : v = p
    · subst hvp
      have : outN (Digraph.mk fun a b => G.Adj a b ∧ b ≠ lam) v = outN G v \ {lam} := by
        ext a
        simp
      rw [this, Set.ncard_sdiff_singleton_of_mem hpl, h.outdeg v hvA]
      unfold rout
      have h1 : ¬ ∃ i, f i = v := fun ⟨i, hi⟩ => hfp i hi
      simp [hps, hex, h1, hpR]
    · have : outN (Digraph.mk fun a b => G.Adj a b ∧ b ≠ lam) v = outN G v := by
        ext a
        simp only [mem_outN, and_iff_left_iff_imp]
        rintro hva rfl
        exact hvp ((hlin v).mp hva)
      rw [this, h.outdeg v hvA]
      unfold rout
      simp [hex, hvp]
  · ext a b
    simp only [addLeaf_adj]
    constructor
    · rintro (⟨hab, -⟩ | ⟨rfl, rfl⟩)
      · exact hab
      · exact hpl
    · intro hab
      by_cases hb : b = lam
      · subst hb
        exact Or.inr ⟨(hlin a).mp hab, rfl⟩
      · exact Or.inl ⟨hab, hb⟩

/-- Deleting the last leaf below a tree vertex `p`. -/
private theorem card_leaf [Finite V] {A : Finset V} {s : V} {R : Finset V} {ℓ : ℕ} {p lam : V}
    (hlA : lam ∈ A) (hls : lam ≠ s) (hlR : lam ∉ R) (hpA : p ∈ A) (hps : p ≠ s)
    (hpl : p ≠ lam) (hpR : p ∉ R) :
    Nat.card {N : Net A s ∅ R (ℓ + 1) // N.1.2 (Fin.last ℓ) = lam ∧ N.1.1.Adj p lam} =
      Nat.card (Net (A.erase lam) s {p} R ℓ) := by
  refine (Nat.card_eq_of_bijective (fun N => ⟨⟨(addLeaf N.1.1 p lam,
    (Fin.snoc N.1.2 lam : Fin (ℓ + 1) → V)), valid_addLeaf N.2 hlA hls hlR hpA hps hpl hpR⟩,
    by simp, by simp⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨G1, f1⟩, h1⟩ ⟨⟨G2, f2⟩, h2⟩ heq
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
    obtain ⟨hG, hf⟩ := heq
    have hGl : ∀ (G : Digraph V) {f : Fin ℓ → V}, Valid (A.erase lam) s {p} R G f →
        ∀ a b, G.Adj a b ↔ (addLeaf G p lam).Adj a b ∧ b ≠ lam := by
      intro G f hv a b
      constructor
      · intro hab
        exact ⟨Or.inl hab, Finset.ne_of_mem_erase (hv.supp a b hab).2⟩
      · rintro ⟨(hab | ⟨-, h3⟩), hb⟩
        · exact hab
        · exact absurd h3 hb
    have : G1 = G2 := by
      ext a b
      rw [hGl G1 h1, hGl G2 h2, hG]
    subst this
    have : f1 = f2 := by
      funext i
      have := congrFun hf i.castSucc
      simpa using this
    subst this
    rfl
  · rintro ⟨⟨⟨G, f⟩, h⟩, hfl, hpl'⟩
    obtain ⟨hv, heq⟩ := valid_delLeaf h hfl hpl' hps hpR
    refine ⟨⟨(Digraph.mk fun a b => G.Adj a b ∧ b ≠ lam, Fin.init f), hv⟩, ?_⟩
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    refine ⟨heq, ?_⟩
    rw [← hfl]
    exact Fin.snoc_init_self f

/-! ### Adding a reticulation with a leaf below it -/

/-- Add the reticulation `rho` below the vertices of `P`, with the leaf `lam` below it. -/
private def addRet (G : Digraph V) (P : Finset V) (rho lam : V) : Digraph V where
  Adj a b := G.Adj a b ∨ (a ∈ P ∧ b = rho) ∨ (a = rho ∧ b = lam)

omit [DecidableEq V] in
@[simp] private theorem addRet_adj {G : Digraph V} {P : Finset V} {rho lam a b : V} :
    (addRet G P rho lam).Adj a b ↔ G.Adj a b ∨ (a ∈ P ∧ b = rho) ∨ (a = rho ∧ b = lam) :=
  Iff.rfl

private theorem mem_erase_erase {A : Finset V} {a b v : V} :
    v ∈ (A.erase a).erase b ↔ v ≠ b ∧ v ≠ a ∧ v ∈ A := by
  simp [Finset.mem_erase]

private theorem valid_addRet [Finite V] {A : Finset V} {s : V} {P : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} {rho lam : V}
    (h : Valid ((A.erase lam).erase rho) s P ∅ G f) (hlA : lam ∈ A) (hls : lam ≠ s)
    (hrA : rho ∈ A) (hrs : rho ≠ s) (hrl : rho ≠ lam) (hP2 : P.card = 2)
    (hPA : P ⊆ (A.erase lam).erase rho) (hPs : s ∉ P) :
    Valid A s ∅ {rho} (addRet G P rho lam) (Fin.snoc f lam : Fin (ℓ + 1) → V) := by
  have hGx : ∀ a b, G.Adj a b → (a ≠ rho ∧ a ≠ lam ∧ a ∈ A) ∧ (b ≠ rho ∧ b ≠ lam ∧ b ∈ A) :=
    fun a b hab => ⟨mem_erase_erase.mp (h.supp a b hab).1, mem_erase_erase.mp (h.supp a b hab).2⟩
  have hP : ∀ a ∈ P, a ≠ rho ∧ a ≠ lam ∧ a ∈ A := fun a ha => mem_erase_erase.mp (hPA ha)
  have hf : ∀ i, f i ≠ rho ∧ f i ≠ lam ∧ f i ∈ A := fun i => mem_erase_erase.mp (h.leafA i)
  have hfP : ∀ i, f i ∉ P := h.leafU
  refine ⟨?_, ?_, Fin.snoc_injective_of_injective h.inj (by rintro ⟨i, hi⟩; exact (hf i).2.1 hi),
    ?_, ?_, fun i => Finset.notMem_empty _, ?_, ?_, ?_⟩
  · rintro a b (hab | ⟨ha, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(hGx a b hab).1.2.2, (hGx a b hab).2.2.2⟩
    · exact ⟨(hP a ha).2.2, hrA⟩
    · exact ⟨hrA, hlA⟩
  · obtain ⟨r, hr⟩ := exists_rank h.acyc
    refine acyclic_of_rank
      (fun v => if v = rho then Finset.sum P r + 1 else if v = lam then Finset.sum P r + 2
        else r v) ?_
    rintro a b (hab | ⟨ha, rfl⟩ | ⟨rfl, rfl⟩)
    · have := hr a b hab
      simp only [(hGx a b hab).1.1, (hGx a b hab).1.2.1, (hGx a b hab).2.1,
        (hGx a b hab).2.2.1, ite_false]
      exact this
    · have : r a ≤ Finset.sum P r := Finset.single_le_sum (fun i _ => Nat.zero_le (r i)) ha
      simp only [(hP a ha).1, (hP a ha).2.1, ite_false, ite_true]
      omega
    · simp [Ne.symm hrl]
  · intro i
    rcases snoc_cases (f := f) (lam := lam) i with hi | ⟨j, hj⟩
    · rw [hi]
      exact hlA
    · rw [hj]
      exact (hf j).2.2
  · intro i
    rcases snoc_cases (f := f) (lam := lam) i with hi | ⟨j, hj⟩
    · rw [hi]
      exact hls
    · rw [hj]
      exact h.leafS j
  · intro i
    rcases snoc_cases (f := f) (lam := lam) i with hi | ⟨j, hj⟩
    · rw [hi]
      simpa using Ne.symm hrl
    · rw [hj]
      simpa using (hf j).1
  · intro v hv
    by_cases hvr : v = rho
    · subst hvr
      have : inN (addRet G P v lam) v = ↑P := by
        ext a
        simp only [mem_inN, addRet_adj, Finset.mem_coe]
        constructor
        · rintro (h1 | ⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd rfl (hGx _ _ h1).2.1
          · exact h1
          · exact absurd h1 hrl
        · intro ha
          exact Or.inr (Or.inl ⟨ha, trivial⟩)
      rw [this, Set.ncard_coe_finset, hP2]
      unfold rin
      simp [hrs]
    by_cases hvl : v = lam
    · subst hvl
      have : inN (addRet G P rho v) v = {rho} := by
        ext a
        simp only [mem_inN, addRet_adj, Set.mem_singleton_iff]
        constructor
        · rintro (h1 | ⟨-, h1⟩ | ⟨h1, -⟩)
          · exact absurd rfl (hGx _ _ h1).2.2.1
          · exact absurd h1.symm hrl
          · exact h1
        · rintro rfl
          simp
      rw [this, Set.ncard_singleton]
      unfold rin
      simp [hls, Ne.symm hrl]
    · have hv' : v ∈ (A.erase lam).erase rho := mem_erase_erase.mpr ⟨hvr, hvl, hv⟩
      have : inN (addRet G P rho lam) v = inN G v := by
        ext a
        simp [hvr, hvl]
      rw [this, h.indeg v hv']
      unfold rin
      simp [hvr]
  · intro v hv
    by_cases hvr : v = rho
    · subst hvr
      have : outN (addRet G P v lam) v = {lam} := by
        ext a
        simp only [mem_outN, addRet_adj, Set.mem_singleton_iff]
        constructor
        · rintro (h1 | ⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd rfl (hGx _ _ h1).1.1
          · exact absurd rfl (hP _ h1).1
          · exact h1
        · rintro rfl
          simp
      rw [this, Set.ncard_singleton]
      unfold rout
      have : ¬ ∃ i, (Fin.snoc f lam : Fin (ℓ + 1) → V) i = v := by
        rw [exists_snoc]
        rintro (⟨i, hi⟩ | h1)
        · exact (hf i).1 hi
        · exact hrl h1.symm
      simp [hrs, this]
    by_cases hvl : v = lam
    · subst hvl
      have : outN (addRet G P rho v) v = ∅ := by
        ext a
        simp only [mem_outN, addRet_adj, Set.mem_empty_iff_false, iff_false]
        rintro (h1 | ⟨h1, -⟩ | ⟨h1, -⟩)
        · exact (hGx _ _ h1).1.2.1 rfl
        · exact (hP _ h1).2.1 rfl
        · exact hrl h1.symm
      rw [this, Set.ncard_empty, eq_comm, rout_eq_zero]
      exact ⟨hls, Fin.last ℓ, by simp⟩
    · have hv' : v ∈ (A.erase lam).erase rho := mem_erase_erase.mpr ⟨hvr, hvl, hv⟩
      have hex : (∃ i, (Fin.snoc f lam : Fin (ℓ + 1) → V) i = v) ↔ ∃ i, f i = v := by
        rw [exists_snoc]
        constructor
        · rintro (h3 | h3)
          · exact h3
          · exact absurd h3.symm hvl
        · exact Or.inl
      by_cases hvP : v ∈ P
      · have : outN (addRet G P rho lam) v = insert rho (outN G v) := by
          ext a
          simp only [mem_outN, addRet_adj, Set.mem_insert_iff, hvP, true_and, hvr, false_and,
            or_false]
          exact or_comm
        rw [this, Set.ncard_insert_of_notMem (fun h1 => (hGx _ _ h1).2.1 rfl), h.outdeg v hv']
        unfold rout
        have h1 : ¬ ∃ i, f i = v := fun ⟨i, hi⟩ => hfP i (hi ▸ hvP)
        have hvs : v ≠ s := fun h' => hPs (h' ▸ hvP)
        simp [hvs, hex, h1, hvP, hvr]
      · have : outN (addRet G P rho lam) v = outN G v := by
          ext a
          simp [hvP, hvr]
        rw [this, h.outdeg v hv']
        unfold rout
        simp only [hex, hvP, Finset.notMem_empty, Finset.mem_singleton, hvr, or_false]

private theorem valid_delRet [Finite V] {A : Finset V} {s : V} {P : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin (ℓ + 1) → V} {rho lam : V}
    (h : Valid A s ∅ {rho} G f) (hfl : f (Fin.last ℓ) = lam) (hrl : G.Adj rho lam)
    (hP : ∀ y, G.Adj y rho ↔ y ∈ P) (hPs : s ∉ P) (hrs : rho ≠ s) :
    Valid ((A.erase lam).erase rho) s P ∅
        (Digraph.mk fun a b => G.Adj a b ∧ b ≠ rho ∧ b ≠ lam) (Fin.init f) ∧
      addRet (Digraph.mk fun a b => G.Adj a b ∧ b ≠ rho ∧ b ≠ lam) P rho lam = G := by
  have hlA : lam ∈ A := hfl ▸ h.leafA _
  have hls : lam ≠ s := hfl ▸ h.leafS _
  have hlR : lam ≠ rho := fun h' => h.leafR (Fin.last ℓ) (by simp [hfl, h'])
  have hrA := (h.supp _ _ hrl).1
  have hfr : ∀ i, f i ≠ rho := fun i h' => h.leafR i (by simp [h'])
  have hleaf : ∀ i b, ¬ G.Adj (f i) b := by
    intro i b hb
    have h0 : (outN G (f i)).ncard = 0 := by
      rw [h.outdeg _ (h.leafA i), rout_eq_zero]
      exact ⟨h.leafS i, i, rfl⟩
    rw [Set.ncard_eq_zero] at h0
    have : b ∈ outN G (f i) := hb
    rw [h0] at this
    exact this
  have hlout : ∀ b, ¬ G.Adj lam b := fun b => hfl ▸ hleaf _ b
  have hlin : ∀ a, G.Adj a lam ↔ a = rho := by
    have h1 : (inN G lam).ncard = 1 := by
      rw [h.indeg lam hlA]
      unfold rin
      simp [hls, hlR]
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp h1
    have hpq : rho = q := by
      have : rho ∈ inN G lam := hrl
      rw [hq] at this
      exact this
    intro a
    rw [← mem_inN, hq, Set.mem_singleton_iff, hpq]
  have hrout : ∀ b, G.Adj rho b ↔ b = lam := by
    have h1 : (outN G rho).ncard = 1 := by
      rw [h.outdeg rho hrA]
      unfold rout
      have : ¬ ∃ i, f i = rho := fun ⟨i, hi⟩ => hfr i hi
      simp [hrs, this]
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp h1
    have hpq : lam = q := by
      have : lam ∈ outN G rho := hrl
      rw [hq] at this
      exact this
    intro b
    rw [← mem_outN, hq, Set.mem_singleton_iff, hpq]
  have hfl' : ∀ j : Fin ℓ, f j.castSucc ≠ lam := fun j hj =>
    (Fin.castSucc_lt_last j).ne (h.inj (hj.trans hfl.symm))
  refine ⟨⟨?_, ?_, h.inj.comp (Fin.castSucc_injective ℓ), ?_, fun j => h.leafS _, ?_,
    fun j => Finset.notMem_empty _, ?_, ?_⟩, ?_⟩
  · rintro a b ⟨hab, hbr, hbl⟩
    refine ⟨mem_erase_erase.mpr ⟨?_, ?_, (h.supp a b hab).1⟩,
      mem_erase_erase.mpr ⟨hbr, hbl, (h.supp a b hab).2⟩⟩
    · rintro rfl
      exact hbl ((hrout b).mp hab)
    · rintro rfl
      exact hlout b hab
  · exact Digraph.isAcyclic_of_le (fun a b hab => hab.1) h.acyc
  · intro j
    exact mem_erase_erase.mpr ⟨hfr _, hfl' j, h.leafA _⟩
  · intro j hj
    exact hleaf _ rho ((hP _).mpr hj)
  · intro v hv
    obtain ⟨hvr, hvl, hvA⟩ := mem_erase_erase.mp hv
    have : inN (Digraph.mk fun a b => G.Adj a b ∧ b ≠ rho ∧ b ≠ lam) v = inN G v := by
      ext a
      simp [hvr, hvl]
    rw [this, h.indeg v hvA]
    unfold rin
    simp [hvr]
  · intro v hv
    obtain ⟨hvr, hvl, hvA⟩ := mem_erase_erase.mp hv
    have hex : (∃ j, Fin.init f j = v) ↔ ∃ i, f i = v := by
      rw [Fin.exists_fin_succ' (P := fun i => f i = v), hfl]
      simp only [Fin.init]
      constructor
      · exact Or.inl
      · rintro (h3 | h3)
        · exact h3
        · exact absurd h3.symm hvl
    have hvlam : ¬ G.Adj v lam := fun h' => hvr ((hlin v).mp h')
    by_cases hvP : v ∈ P
    · have hvrho : G.Adj v rho := (hP v).mpr hvP
      have : outN (Digraph.mk fun a b => G.Adj a b ∧ b ≠ rho ∧ b ≠ lam) v =
          outN G v \ {rho} := by
        ext a
        simp only [mem_outN, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2, -⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, h2, ?_⟩
          rintro rfl
          exact hvlam h1
      rw [this, Set.ncard_sdiff_singleton_of_mem hvrho, h.outdeg v hvA]
      unfold rout
      have h1 : ¬ ∃ i, f i = v := fun ⟨i, hi⟩ => hleaf i rho (hi ▸ hvrho)
      have hvs : v ≠ s := fun h' => hPs (h' ▸ hvP)
      simp [hvs, hex, h1, hvP, hvr]
    · have : outN (Digraph.mk fun a b => G.Adj a b ∧ b ≠ rho ∧ b ≠ lam) v = outN G v := by
        ext a
        simp only [mem_outN]
        constructor
        · exact fun h1 => h1.1
        · intro h1
          refine ⟨h1, ?_, ?_⟩
          · rintro rfl
            exact hvP ((hP v).mp h1)
          · rintro rfl
            exact hvlam h1
      rw [this, h.outdeg v hvA]
      unfold rout
      simp only [hex, hvP, Finset.notMem_empty, Finset.mem_singleton, hvr, or_false]
  · ext a b
    simp only [addRet_adj]
    constructor
    · rintro (⟨hab, -⟩ | ⟨ha, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hab
      · exact (hP a).mpr ha
      · exact hrl
    · intro hab
      by_cases hbr : b = rho
      · subst hbr
        exact Or.inr (Or.inl ⟨(hP a).mp hab, rfl⟩)
      by_cases hbl : b = lam
      · subst hbl
        exact Or.inr (Or.inr ⟨(hlin a).mp hab, rfl⟩)
      exact Or.inl ⟨hab, hbr, hbl⟩

/-- Deleting the last leaf when it hangs below the reticulation. -/
private theorem card_ret [Finite V] {A : Finset V} {s : V} {P : Finset V} {ℓ : ℕ} {rho lam : V}
    (hlA : lam ∈ A) (hls : lam ≠ s) (hrA : rho ∈ A) (hrs : rho ≠ s) (hrl : rho ≠ lam)
    (hP2 : P.card = 2) (hPA : P ⊆ (A.erase lam).erase rho) (hPs : s ∉ P) :
    Nat.card {N : Net A s ∅ {rho} (ℓ + 1) // N.1.2 (Fin.last ℓ) = lam ∧ N.1.1.Adj rho lam ∧
        ∀ y, N.1.1.Adj y rho ↔ y ∈ P} =
      Nat.card (Net ((A.erase lam).erase rho) s P ∅ ℓ) := by
  have hGx : ∀ (N : Net ((A.erase lam).erase rho) s P ∅ ℓ) a b, N.1.1.Adj a b →
      b ≠ rho ∧ b ≠ lam := fun N a b hab =>
    ⟨(mem_erase_erase.mp (N.2.supp a b hab).2).1, (mem_erase_erase.mp (N.2.supp a b hab).2).2.1⟩
  refine (Nat.card_eq_of_bijective (fun N => ⟨⟨(addRet N.1.1 P rho lam,
    (Fin.snoc N.1.2 lam : Fin (ℓ + 1) → V)),
    valid_addRet N.2 hlA hls hrA hrs hrl hP2 hPA hPs⟩, by simp, by simp, fun y => by
      simp only [addRet_adj]
      constructor
      · rintro (h1 | ⟨h1, -⟩ | ⟨-, h1⟩)
        · exact absurd rfl (hGx N _ _ h1).1
        · exact h1
        · exact absurd h1 hrl
      · intro hy
        exact Or.inr (Or.inl ⟨hy, trivial⟩)⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨G1, f1⟩, h1⟩ ⟨⟨G2, f2⟩, h2⟩ heq
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
    obtain ⟨hG, hf⟩ := heq
    have key : ∀ (N : Net ((A.erase lam).erase rho) s P ∅ ℓ) a b,
        N.1.1.Adj a b ↔ (addRet N.1.1 P rho lam).Adj a b ∧ b ≠ rho ∧ b ≠ lam := by
      intro N a b
      constructor
      · intro hab
        exact ⟨Or.inl hab, hGx N a b hab⟩
      · rintro ⟨(hab | ⟨-, h3⟩ | ⟨-, h3⟩), hb1, hb2⟩
        · exact hab
        · exact absurd h3 hb1
        · exact absurd h3 hb2
    have : G1 = G2 := by
      ext a b
      rw [key ⟨(G1, f1), h1⟩, key ⟨(G2, f2), h2⟩]
      simp only
      rw [hG]
    subst this
    have : f1 = f2 := by
      funext i
      have := congrFun hf i.castSucc
      simpa using this
    subst this
    rfl
  · rintro ⟨⟨⟨G, f⟩, h⟩, hfl, hrl', hP⟩
    obtain ⟨hv, heq⟩ := valid_delRet h hfl hrl' hP hPs hrs
    refine ⟨⟨(Digraph.mk fun a b => G.Adj a b ∧ b ≠ rho ∧ b ≠ lam, Fin.init f), hv⟩, ?_⟩
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    refine ⟨heq, ?_⟩
    rw [← hfl]
    exact Fin.snoc_init_self f

/-! ### Inserting a vertex next to an edge -/

/-- Insert `p` on a new path `u → p → rho`, keeping the edge `u → rho`. -/
private def addMid (G : Digraph V) (u p rho : V) : Digraph V where
  Adj a b := G.Adj a b ∨ (a = u ∧ b = p) ∨ (a = p ∧ b = rho)

omit [DecidableEq V] in
@[simp] private theorem addMid_adj {G : Digraph V} {u p rho a b : V} :
    (addMid G u p rho).Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = p) ∨ (a = p ∧ b = rho) :=
  Iff.rfl

private theorem valid_addMid [Finite V] {A : Finset V} {s : V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} {u p rho : V}
    (h : Valid (A.erase p) s (insert rho {u}) ∅ G f) (hur : G.Adj u rho) (hpA : p ∈ A)
    (hps : p ≠ s) (hus : u ≠ s) (hrs : rho ≠ s) :
    Valid A s {p} {rho} (addMid G u p rho) f := by
  have hGp : ∀ a b, G.Adj a b → a ≠ p ∧ b ≠ p := fun a b hab =>
    ⟨Finset.ne_of_mem_erase (h.supp a b hab).1, Finset.ne_of_mem_erase (h.supp a b hab).2⟩
  have hup := (hGp _ _ hur).1
  have hrp := (hGp _ _ hur).2
  have hur' : u ≠ rho := by
    rintro rfl
    exact h.acyc.irrefl u hur
  have hfp : ∀ i, f i ≠ p := fun i => Finset.ne_of_mem_erase (h.leafA i)
  have hfU : ∀ i, f i ≠ rho ∧ f i ≠ u := fun i => by
    have := h.leafU i
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  refine ⟨?_, ?_, h.inj, fun i => Finset.mem_of_mem_erase (h.leafA i), h.leafS,
    fun i => by simpa using hfp i, fun i => by simpa using (hfU i).1, ?_, ?_⟩
  · rintro a b (hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Finset.mem_of_mem_erase (h.supp a b hab).1,
        Finset.mem_of_mem_erase (h.supp a b hab).2⟩
    · exact ⟨Finset.mem_of_mem_erase (h.supp _ _ hur).1, hpA⟩
    · exact ⟨hpA, Finset.mem_of_mem_erase (h.supp _ _ hur).2⟩
  · obtain ⟨r, hr⟩ := exists_rank h.acyc
    refine acyclic_of_rank (fun v => if v = p then 2 * r rho - 1 else 2 * r v) ?_
    have h12 := hr _ _ hur
    rintro a b (hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have := hr a b hab
      simp only [(hGp a b hab).1, (hGp a b hab).2, ite_false]
      omega
    · simp only [hup, ite_false, ite_true]
      omega
    · simp only [hrp, ite_false, ite_true]
      omega
  · intro v hv
    by_cases hvp : v = p
    · subst hvp
      have : inN (addMid G u v rho) v = {u} := by
        ext a
        simp only [mem_inN, addMid_adj, Set.mem_singleton_iff]
        constructor
        · rintro (h1 | ⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd rfl (hGp _ _ h1).2
          · exact h1
          · exact absurd h1.symm hrp
        · rintro rfl
          simp
      rw [this, Set.ncard_singleton]
      unfold rin
      simp [hps, Ne.symm hrp]
    · have hv' : v ∈ A.erase p := Finset.mem_erase.mpr ⟨hvp, hv⟩
      by_cases hvr : v = rho
      · subst hvr
        have : inN (addMid G u p v) v = insert p (inN G v) := by
          ext a
          simp only [mem_inN, addMid_adj, Set.mem_insert_iff, hvp, and_false, false_or,
            and_true]
          exact or_comm
        rw [this, Set.ncard_insert_of_notMem (fun h1 => (hGp _ _ h1).1 rfl), h.indeg v hv']
        unfold rin
        simp [hrs]
      · have : inN (addMid G u p rho) v = inN G v := by
          ext a
          simp [hvp, hvr]
        rw [this, h.indeg v hv']
        unfold rin
        simp [hvr]
  · intro v hv
    by_cases hvp : v = p
    · subst hvp
      have : outN (addMid G u v rho) v = {rho} := by
        ext a
        simp only [mem_outN, addMid_adj, Set.mem_singleton_iff]
        constructor
        · rintro (h1 | ⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd rfl (hGp _ _ h1).1
          · exact absurd h1.symm hup
          · exact h1
        · rintro rfl
          simp
      rw [this, Set.ncard_singleton]
      unfold rout
      have : ¬ ∃ i, f i = v := fun ⟨i, hi⟩ => hfp i hi
      simp [hps, this]
    · have hv' : v ∈ A.erase p := Finset.mem_erase.mpr ⟨hvp, hv⟩
      by_cases hvu : v = u
      · subst hvu
        have : outN (addMid G v p rho) v = insert p (outN G v) := by
          ext a
          simp only [mem_outN, addMid_adj, Set.mem_insert_iff, true_and, hvp, false_and,
            or_false]
          exact or_comm
        rw [this, Set.ncard_insert_of_notMem (fun h1 => (hGp _ _ h1).2 rfl), h.outdeg v hv']
        unfold rout
        have : ¬ ∃ i, f i = v := fun ⟨i, hi⟩ => (hfU i).2 hi
        simp [hus, this, hur', hvp]
      · have : outN (addMid G u p rho) v = outN G v := by
          ext a
          simp [hvp, hvu]
        rw [this, h.outdeg v hv']
        unfold rout
        simp [hvu, hvp]

private theorem valid_delMid [Finite V] {A : Finset V} {s : V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} {u p rho : V}
    (h : Valid A s {p} {rho} G f) (hup : G.Adj u p) (hpr : G.Adj p rho) (hur : G.Adj u rho)
    (hps : p ≠ s) (hus : u ≠ s) (hrs : rho ≠ s) :
    Valid (A.erase p) s (insert rho {u}) ∅
        (Digraph.mk fun a b => G.Adj a b ∧ a ≠ p ∧ b ≠ p) f ∧
      addMid (Digraph.mk fun a b => G.Adj a b ∧ a ≠ p ∧ b ≠ p) u p rho = G := by
  have hpA := (h.supp _ _ hup).2
  have hup' : u ≠ p := by
    rintro rfl
    exact h.acyc.irrefl u hup
  have hrp' : rho ≠ p := fun h' => h.acyc.irrefl p (h' ▸ hpr)
  have hur' : u ≠ rho := by
    rintro rfl
    exact h.acyc.irrefl u hur
  have hleaf : ∀ i b, ¬ G.Adj (f i) b := by
    intro i b hb
    have h0 : (outN G (f i)).ncard = 0 := by
      rw [h.outdeg _ (h.leafA i), rout_eq_zero]
      exact ⟨h.leafS i, i, rfl⟩
    rw [Set.ncard_eq_zero] at h0
    have : b ∈ outN G (f i) := hb
    rw [h0] at this
    exact this
  have hfp : ∀ i, f i ≠ p := fun i h' => h.leafU i (by simp [h'])
  have hpin : ∀ a, G.Adj a p ↔ a = u := by
    have h1 : (inN G p).ncard = 1 := by
      rw [h.indeg p hpA]
      unfold rin
      simp [hps, Ne.symm hrp']
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp h1
    have hpq : u = q := by
      have : u ∈ inN G p := hup
      rw [hq] at this
      exact this
    intro a
    rw [← mem_inN, hq, Set.mem_singleton_iff, hpq]
  have hpout : ∀ b, G.Adj p b ↔ b = rho := by
    have h1 : (outN G p).ncard = 1 := by
      rw [h.outdeg p hpA]
      unfold rout
      have : ¬ ∃ i, f i = p := fun ⟨i, hi⟩ => hfp i hi
      simp [hps, this]
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp h1
    have hpq : rho = q := by
      have : rho ∈ outN G p := hpr
      rw [hq] at this
      exact this
    intro b
    rw [← mem_outN, hq, Set.mem_singleton_iff, hpq]
  refine ⟨⟨?_, ?_, h.inj, fun i => Finset.mem_erase.mpr ⟨hfp i, h.leafA i⟩, h.leafS, ?_,
    fun i => Finset.notMem_empty _, ?_, ?_⟩, ?_⟩
  · rintro a b ⟨hab, hap, hbp⟩
    exact ⟨Finset.mem_erase.mpr ⟨hap, (h.supp a b hab).1⟩,
      Finset.mem_erase.mpr ⟨hbp, (h.supp a b hab).2⟩⟩
  · exact Digraph.isAcyclic_of_le (fun a b hab => hab.1) h.acyc
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · exact h.leafR i (by simp [hi])
    · exact hleaf i p (hi ▸ hup)
  · intro v hv
    obtain ⟨hvp, hvA⟩ := Finset.mem_erase.mp hv
    by_cases hvr : v = rho
    · subst hvr
      have : inN (Digraph.mk fun a b => G.Adj a b ∧ a ≠ p ∧ b ≠ p) v = inN G v \ {p} := by
        ext a
        simp [hvp]
      rw [this, Set.ncard_sdiff_singleton_of_mem hpr, h.indeg v hvA]
      unfold rin
      simp [hrs]
    · have : inN (Digraph.mk fun a b => G.Adj a b ∧ a ≠ p ∧ b ≠ p) v = inN G v := by
        ext a
        simp only [mem_inN, hvp, ne_eq, not_false_eq_true, and_true, and_iff_left_iff_imp]
        rintro hav rfl
        exact hvr ((hpout v).mp hav)
      rw [this, h.indeg v hvA]
      unfold rin
      simp [hvr]
  · intro v hv
    obtain ⟨hvp, hvA⟩ := Finset.mem_erase.mp hv
    by_cases hvu : v = u
    · subst hvu
      have : outN (Digraph.mk fun a b => G.Adj a b ∧ a ≠ p ∧ b ≠ p) v = outN G v \ {p} := by
        ext a
        simp [hvp]
      rw [this, Set.ncard_sdiff_singleton_of_mem hup, h.outdeg v hvA]
      unfold rout
      have : ¬ ∃ i, f i = v := fun ⟨i, hi⟩ => hleaf i p (hi ▸ hup)
      simp [hus, this, hvp, hur']
    · have : outN (Digraph.mk fun a b => G.Adj a b ∧ a ≠ p ∧ b ≠ p) v = outN G v := by
        ext a
        simp only [mem_outN, hvp, ne_eq, not_false_eq_true, true_and, and_iff_left_iff_imp]
        rintro hva rfl
        exact hvu ((hpin v).mp hva)
      rw [this, h.outdeg v hvA]
      unfold rout
      simp [hvu, hvp]
  · ext a b
    simp only [addMid_adj]
    constructor
    · rintro (⟨hab, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hab
      · exact hup
      · exact hpr
    · intro hab
      by_cases hbp : b = p
      · subst hbp
        exact Or.inr (Or.inl ⟨(hpin a).mp hab, rfl⟩)
      by_cases hap : a = p
      · subst hap
        exact Or.inr (Or.inr ⟨rfl, (hpout b).mp hab⟩)
      exact Or.inl ⟨hab, hap, hbp⟩

/-- Deleting the unary vertex `p` of a non-suppressible configuration. -/
private theorem card_mid [Finite V] {A : Finset V} {s : V} {ℓ : ℕ} {u p rho : V}
    (hpA : p ∈ A) (hps : p ≠ s) (hus : u ≠ s) (hrs : rho ≠ s) :
    Nat.card {N : Net A s {p} {rho} ℓ //
        N.1.1.Adj u p ∧ N.1.1.Adj p rho ∧ N.1.1.Adj u rho} =
      Nat.card {N : Net (A.erase p) s (insert rho {u}) ∅ ℓ // N.1.1.Adj u rho} := by
  have hGp : ∀ (N : Net (A.erase p) s (insert rho {u}) ∅ ℓ) a b, N.1.1.Adj a b →
      a ≠ p ∧ b ≠ p := fun N a b hab =>
    ⟨Finset.ne_of_mem_erase (N.2.supp a b hab).1, Finset.ne_of_mem_erase (N.2.supp a b hab).2⟩
  refine (Nat.card_eq_of_bijective (fun N => ⟨⟨(addMid N.1.1.1 u p rho, N.1.1.2),
    valid_addMid N.1.2 N.2 hpA hps hus hrs⟩, by simp, by simp, Or.inl N.2⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨⟨G1, f1⟩, h1⟩, hu1⟩ ⟨⟨⟨G2, f2⟩, h2⟩, hu2⟩ heq
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
    obtain ⟨hG, hf⟩ := heq
    have key : ∀ (N : Net (A.erase p) s (insert rho {u}) ∅ ℓ) a b,
        N.1.1.Adj a b ↔ (addMid N.1.1 u p rho).Adj a b ∧ a ≠ p ∧ b ≠ p := by
      intro N a b
      constructor
      · intro hab
        exact ⟨Or.inl hab, hGp N a b hab⟩
      · rintro ⟨(hab | ⟨-, h3⟩ | ⟨h3, -⟩), ha, hb⟩
        · exact hab
        · exact absurd h3 hb
        · exact absurd h3 ha
    have : G1 = G2 := by
      ext a b
      rw [key ⟨(G1, f1), h1⟩, key ⟨(G2, f2), h2⟩]
      simp only
      rw [hG]
    subst this hf
    rfl
  · rintro ⟨⟨⟨G, f⟩, h⟩, hup, hpr, hur⟩
    obtain ⟨hv, heq⟩ := valid_delMid h hup hpr hur hps hus hrs
    have hup' : u ≠ p := by
      rintro rfl
      exact h.acyc.irrefl u hup
    have hrp' : rho ≠ p := fun h' => h.acyc.irrefl p (h' ▸ hpr)
    refine ⟨⟨⟨(Digraph.mk fun a b => G.Adj a b ∧ a ≠ p ∧ b ≠ p, f), hv⟩, ⟨hur, hup', hrp'⟩⟩, ?_⟩
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨heq, trivial⟩

/-! ### Counting helpers -/

namespace Valid

variable {A : Finset V} {s : V} {U R : Finset V} {ℓ : ℕ} {G : Digraph V} {f : Fin ℓ → V}

private theorem suppOK_of_R_empty [Finite V] (h : Valid A s U ∅ G f) (x : V) : SuppOK G x :=
  fun u c hux hxc huc => by
    have hux' : u ≠ x := by
      rintro rfl
      exact h.acyc.irrefl u hux
    exact Finset.notMem_empty c (h.mem_R_of_two_parents huc hxc hux')

private theorem leaf_no_child [Finite V] (h : Valid A s U R G f) (i : Fin ℓ) (b : V) :
    ¬ G.Adj (f i) b := by
  intro hb
  have h0 : (outN G (f i)).ncard = 0 := by
    rw [h.outdeg _ (h.leafA i), rout_eq_zero]
    exact ⟨h.leafS i, i, rfl⟩
  rw [Set.ncard_eq_zero] at h0
  have : b ∈ outN G (f i) := hb
  rw [h0] at this
  exact this

private theorem unique_parent [Finite V] (h : Valid A s U R G f) {x : V} (hxA : x ∈ A)
    (hxs : x ≠ s) (hxR : x ∉ R) : ∃ a, ∀ b, G.Adj b x ↔ b = a := by
  have h1 : (inN G x).ncard = 1 := by
    rw [h.indeg x hxA]
    unfold rin
    simp [hxs, hxR]
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  exact ⟨a, fun b => by rw [← mem_inN, ha, Set.mem_singleton_iff]⟩

private theorem unique_child_sentinel [Finite V] (h : Valid A s U R G f) (hs : s ∈ A) :
    ∃ c, ∀ b, G.Adj s b ↔ b = c := by
  have h1 : (outN G s).ncard = 1 := by
    rw [h.outdeg s hs]
    unfold rout
    simp
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h1
  exact ⟨c, fun b => by rw [← mem_outN, hc, Set.mem_singleton_iff]⟩

private theorem unique_child_unary [Finite V] (h : Valid A s U R G f) {x : V} (hxA : x ∈ A)
    (hxs : x ≠ s) (hxU : x ∈ U) : ∃ c, ∀ b, G.Adj x b ↔ b = c := by
  have h1 : (outN G x).ncard = 1 := by
    rw [h.outdeg x hxA]
    unfold rout
    have : ¬ ∃ i, f i = x := fun ⟨i, hi⟩ => h.leafU i (hi ▸ hxU)
    simp [hxs, this, hxU]
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h1
  exact ⟨c, fun b => by rw [← mem_outN, hc, Set.mem_singleton_iff]⟩

private theorem sentinel_child [Finite V] (h : Valid A s U R G f) (hs : s ∈ A) {w : V}
    (hsw : G.Adj s w) : ∀ v ∈ A, v ≠ s → Relation.ReflTransGen G.Adj w v := by
  intro v hv hvs
  obtain ⟨c, hc⟩ := h.unique_child_sentinel hs
  rcases (h.reach v hv).cases_head with h1 | ⟨d, hsd, hdv⟩
  · exact absurd h1.symm hvs
  · rw [(hc w).mp hsw, ← (hc d).mp hsd]
    exact hdv

private theorem eq_of_sentinel_leaf [Finite V] (h : Valid A s U R G f) (hs : s ∈ A) {i : Fin ℓ}
    (hsi : G.Adj s (f i)) : ∀ v ∈ A, v ≠ s → v = f i := by
  intro v hv hvs
  rcases (h.sentinel_child hs hsi v hv hvs).cases_head with h1 | ⟨d, hd, -⟩
  · exact h1.symm
  · exact absurd hd (h.leaf_no_child i d)

private theorem not_sentinel_ret [Finite V] (h : Valid A s U R G f) (hs : s ∈ A) {rho : V}
    (hrA : rho ∈ A) (hrR : rho ∈ R) (hrs : rho ≠ s) : ¬ G.Adj s rho := by
  intro hsr
  have h2 : (inN G rho).ncard = 2 := by
    rw [h.indeg rho hrA]
    unfold rin
    simp [hrs, hrR]
  obtain ⟨a, b, hab, hab'⟩ := Set.ncard_eq_two.mp h2
  have ha : G.Adj a rho := by
    have : a ∈ inN G rho := by
      rw [hab']
      exact Set.mem_insert _ _
    exact this
  have hb : G.Adj b rho := by
    have : b ∈ inN G rho := by
      rw [hab']
      exact Set.mem_insert_of_mem _ rfl
    exact this
  obtain ⟨q, hq, hqs⟩ : ∃ q, G.Adj q rho ∧ q ≠ s := by
    by_cases has : a = s
    · exact ⟨b, hb, fun h' => hab (has.trans h'.symm)⟩
    · exact ⟨a, ha, has⟩
  have := h.sentinel_child hs hsr q (h.supp _ _ hq).1 hqs
  exact h.acyc rho (Relation.TransGen.tail'_iff.mpr ⟨q, this, hq⟩)

end Valid

private theorem card_edges_eq_sum [Finite V] {A : Finset V} {s : V} {U R : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} (h : Valid A s U R G f) :
    Nat.card {e : V × V // G.Adj e.1 e.2} = ∑ v ∈ A, rin s R v := by
  rw [card_eq_sum_fiber A (fun (e : {e : V × V // G.Adj e.1 e.2}) v => e.1.2 = v)
    (fun e => ⟨e.1.2, (h.supp _ _ e.2).2, rfl⟩) (fun e k k' h1 h2 => h1.symm.trans h2)]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [← h.indeg v hv, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun e => ⟨e.1.1.1, by
        obtain ⟨⟨⟨a, b⟩, hab⟩, hb⟩ := e
        subst hb
        exact hab⟩
      invFun := fun a => ⟨⟨(a.1, v), a.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
        rfl
      right_inv := fun a => rfl }

private theorem card_edges_tree [Finite V] {A : Finset V} {s : V} {U : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} (h : Valid A s U ∅ G f) (hs : s ∈ A) :
    Nat.card {e : V × V // G.Adj e.1 e.2} = A.card - 1 := by
  have h1 : ∀ v ∈ A.erase s, rin s ∅ v = 1 := fun v hv => by
    unfold rin
    simp [Finset.ne_of_mem_erase hv]
  rw [card_edges_eq_sum h, ← Finset.add_sum_erase A _ hs, Finset.sum_congr rfl h1]
  unfold rin
  simp [Finset.card_erase_of_mem hs]

private theorem card_edges_net [Finite V] {A : Finset V} {s : V} {U : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} {rho : V} (h : Valid A s U {rho} G f) (hs : s ∈ A)
    (hrA : rho ∈ A) (hrs : rho ≠ s) :
    Nat.card {e : V × V // G.Adj e.1 e.2} = A.card := by
  have hr' : rho ∈ A.erase s := Finset.mem_erase.mpr ⟨hrs, hrA⟩
  have h1 : ∀ v ∈ (A.erase s).erase rho, rin s {rho} v = 1 := fun v hv => by
    obtain ⟨hvr, hvs, -⟩ := mem_erase_erase.mp hv
    unfold rin
    simp [hvr, hvs]
  have hpos : 0 < (A.erase s).card := Finset.card_pos.mpr ⟨rho, hr'⟩
  rw [card_edges_eq_sum h, ← Finset.add_sum_erase A _ hs, ← Finset.add_sum_erase _ _ hr',
    Finset.sum_congr rfl h1]
  unfold rin
  simp only [ite_true, Finset.mem_singleton, hrs, ite_false, Finset.sum_const,
    Finset.card_erase_of_mem hr', Finset.card_erase_of_mem hs, smul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem hs] at hpos
  omega

private theorem card_out_unary [Finite V] {A : Finset V} {s : V} {U R : Finset V} {ℓ : ℕ}
    {G : Digraph V} {f : Fin ℓ → V} {u : V} (h : Valid A s U R G f) (huA : u ∈ A)
    (hus : u ≠ s) (huU : u ∈ U) :
    Nat.card {e : V × V // G.Adj e.1 e.2 ∧ e.1 = u} = 1 := by
  obtain ⟨c, hc⟩ := h.unique_child_unary huA hus huU
  rw [← Set.ncard_singleton c, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun e => ⟨e.1.2, (hc _).mp (by
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := e
        exact hab)⟩
      invFun := fun b => ⟨(u, c), (hc c).mpr rfl, rfl⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, hab, rfl⟩
        have : b = c := (hc b).mp hab
        subst this
        rfl
      right_inv := by
        rintro ⟨b, hb⟩
        exact Subtype.ext hb.symm }

private theorem card_zero_leaves [Finite V] {A : Finset V} {s : V} {U R : Finset V}
    (hs : s ∈ A) : Nat.card (Net A s U R 0) = 0 := by
  have : IsEmpty (Net A s U R 0) := ⟨fun N => by
    obtain ⟨i, -⟩ := N.2.exists_leaf ⟨s, hs⟩
    exact i.elim0⟩
  exact Nat.card_of_isEmpty

private theorem card_tree_suppr [Finite V] {A : Finset V} {s : V} {U : Finset V} {ℓ : ℕ} {x : V}
    (hs : s ∈ A) (hxA : x ∈ A) (hxs : x ≠ s) :
    Nat.card (Net A s (insert x U) ∅ ℓ) = Nat.card (Net (A.erase x) s U ∅ ℓ) * (A.card - 2) := by
  have h1 := card_suppOK (U := U) (ℓ := ℓ) (fun _ => True) hxA hxs (Finset.notMem_empty x)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv
    (fun N => ⟨N.2.suppOK_of_R_empty x, fun _ _ _ => trivial⟩))] at h1
  rw [h1]
  refine card_prod_subtype_const
    (fun (N : Net (A.erase x) s U ∅ ℓ) (e : V × V) => N.1.1.Adj e.1 e.2 ∧ True) (A.card - 2)
    (fun N => ?_)
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)),
    card_edges_tree N.2 (Finset.mem_erase.mpr ⟨Ne.symm hxs, hs⟩), Finset.card_erase_of_mem hxA]
  omega

private theorem card_tree_suppr_at [Finite V] {A : Finset V} {s : V} {U : Finset V} {ℓ : ℕ}
    {x u : V} (hxA : x ∈ A) (hxs : x ≠ s) (huU : u ∈ U) (huA : u ∈ A.erase x) (hus : u ≠ s) :
    Nat.card {N : Net A s (insert x U) ∅ ℓ // N.1.1.Adj u x} =
      Nat.card (Net (A.erase x) s U ∅ ℓ) := by
  have h1 := card_suppOK (U := U) (ℓ := ℓ) (fun e => e.1 = u) hxA hxs (Finset.notMem_empty x)
  have hiff : ∀ N : Net A s (insert x U) ∅ ℓ, (SuppOK N.1.1 x ∧
      ∀ e : V × V, N.1.1.Adj e.1 x → N.1.1.Adj x e.2 → e.1 = u) ↔ N.1.1.Adj u x := by
    intro N
    obtain ⟨a, ha⟩ := N.2.unique_parent hxA hxs (Finset.notMem_empty x)
    obtain ⟨c, hc⟩ := N.2.unique_child_unary hxA hxs (Finset.mem_insert_self x U)
    constructor
    · rintro ⟨-, hQ⟩
      have := hQ (a, c) ((ha a).mpr rfl) ((hc c).mpr rfl)
      rw [ha]
      exact this.symm
    · intro hux
      refine ⟨N.2.suppOK_of_R_empty x, fun e he1 _ => ?_⟩
      rw [(ha _).mp he1, (ha _).mp hux]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)] at h1
  rw [h1, ← mul_one (Nat.card (Net (A.erase x) s U ∅ ℓ))]
  exact card_prod_subtype_const
    (fun (N : Net (A.erase x) s U ∅ ℓ) (e : V × V) => N.1.1.Adj e.1 e.2 ∧ e.1 = u) 1
    (fun N => card_out_unary N.2 huA hus huU)

private theorem card_net_suppOK [Finite V] {A : Finset V} {s : V} {ℓ : ℕ} {p rho : V}
    (hs : s ∈ A) (hpA : p ∈ A) (hps : p ≠ s) (hpr : p ≠ rho) (hrA : rho ∈ A) (hrs : rho ≠ s) :
    Nat.card {N : Net A s {p} {rho} ℓ // SuppOK N.1.1 p} =
      Nat.card (Net (A.erase p) s ∅ {rho} ℓ) * (A.card - 1) := by
  have h1 := card_suppOK (U := ∅) (R := {rho}) (ℓ := ℓ) (fun _ => True) hpA hps
    (by simpa using hpr)
  have h2 : Nat.card {N : Net A s {p} {rho} ℓ // SuppOK N.1.1 p} =
      Nat.card {N : Net A s (insert p ∅) {rho} ℓ //
        SuppOK N.1.1 p ∧ ∀ e : V × V, N.1.1.Adj e.1 p → N.1.1.Adj p e.2 → True} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun N => (and_iff_left (fun _ _ _ => trivial)).symm))
  rw [h2, h1]
  refine card_prod_subtype_const
    (fun (N : Net (A.erase p) s ∅ {rho} ℓ) (e : V × V) => N.1.1.Adj e.1 e.2 ∧ True) (A.card - 1)
    (fun N => ?_)
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)),
    card_edges_net N.2 (Finset.mem_erase.mpr ⟨Ne.symm hps, hs⟩)
      (Finset.mem_erase.mpr ⟨Ne.symm hpr, hrA⟩) hrs, Finset.card_erase_of_mem hpA]

private theorem card_tree_one [Finite V] {A : Finset V} {s v : V} (hA : A = {s, v})
    (hvs : v ≠ s) : Nat.card (Net A s ∅ ∅ 1) = 1 := by
  have hsA : s ∈ A := by simp [hA]
  have hvA : v ∈ A := by simp [hA]
  have hmem : ∀ a ∈ A, a = s ∨ a = v := fun a ha => by simpa [hA] using ha
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨(Digraph.mk fun a b => a = s ∧ b = v, fun _ => v), ?_⟩⟩⟩
  · rintro ⟨⟨G1, f1⟩, h1⟩ ⟨⟨G2, f2⟩, h2⟩
    have key : ∀ (G : Digraph V) (f : Fin 1 → V), Valid A s ∅ ∅ G f →
        f = (fun _ => v) ∧ ∀ a b, G.Adj a b ↔ a = s ∧ b = v := by
      intro G f h
      have hf : f = fun _ => v := by
        funext i
        rcases hmem _ (h.leafA i) with h3 | h3
        · exact absurd h3 (h.leafS i)
        · exact h3
      refine ⟨hf, fun a b => ⟨fun hab => ?_, ?_⟩⟩
      · have hv0 : v = f 0 := by rw [hf]
        rcases hmem _ (h.supp a b hab).1 with rfl | rfl
        · refine ⟨rfl, ?_⟩
          rcases hmem _ (h.supp a b hab).2 with rfl | rfl
          · exact absurd hab (h.acyc.irrefl _)
          · rfl
        · rw [hv0] at hab
          exact absurd hab (h.leaf_no_child 0 b)
      · rintro ⟨rfl, rfl⟩
        obtain ⟨c, hc⟩ := h.unique_child_sentinel hsA
        have hsc : G.Adj a c := (hc c).mpr rfl
        rcases hmem _ (h.supp _ _ hsc).2 with h3 | h3
        · rw [h3] at hsc
          exact absurd hsc (h.acyc.irrefl _)
        · rw [h3] at hsc
          exact hsc
    obtain ⟨hf1, hG1⟩ := key G1 f1 h1
    obtain ⟨hf2, hG2⟩ := key G2 f2 h2
    have : G1 = G2 := by
      ext a b
      rw [hG1, hG2]
    subst this hf1 hf2
    rfl
  · refine ⟨?_, ?_, fun i j _ => Subsingleton.elim i j, fun _ => hvA, fun _ => hvs,
      fun _ => Finset.notMem_empty _, fun _ => Finset.notMem_empty _, ?_, ?_⟩
    · rintro a b ⟨rfl, rfl⟩
      exact ⟨hsA, hvA⟩
    · refine acyclic_of_rank (fun a => if a = s then 0 else 1) ?_
      rintro a b ⟨rfl, rfl⟩
      simp [hvs]
    · intro a ha
      rcases hmem a ha with h3 | h3 <;> rw [h3]
      · have : inN (Digraph.mk fun a b => a = s ∧ b = v) s = ∅ := by
          ext b
          simp [Ne.symm hvs]
        rw [this, Set.ncard_empty]
        unfold rin
        simp
      · have : inN (Digraph.mk fun a b => a = s ∧ b = v) v = {s} := by
          ext b
          simp
        rw [this, Set.ncard_singleton]
        unfold rin
        simp [hvs]
    · intro a ha
      rcases hmem a ha with h3 | h3 <;> rw [h3]
      · have : outN (Digraph.mk fun a b => a = s ∧ b = v) s = {v} := by
          ext b
          simp
        rw [this, Set.ncard_singleton]
        unfold rout
        simp
      · have : outN (Digraph.mk fun a b => a = s ∧ b = v) v = ∅ := by
          ext b
          simp [hvs]
        rw [this, Set.ncard_empty]
        unfold rout
        simp [hvs]

private theorem card_tree_suppr_single [Finite V] {A : Finset V} {s : V} {ℓ : ℕ} {x : V}
    (hs : s ∈ A) (hxA : x ∈ A) (hxs : x ≠ s) :
    Nat.card (Net A s {x} ∅ ℓ) = Nat.card (Net (A.erase x) s ∅ ∅ ℓ) * (A.card - 2) :=
  card_tree_suppr (U := ∅) hs hxA hxs

/-- Labelled planted binary trees with `ℓ` leaves. -/
private def treeC (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 0 else (2 * ℓ - 1).factorial * Nat.doubleFactorial (2 * ℓ - 3)

private theorem card_tree [Finite V] : ∀ (ℓ : ℕ) (A : Finset V) (s : V), s ∈ A →
    A.card = 2 * ℓ → Nat.card (Net A s ∅ ∅ ℓ) = treeC ℓ
  | 0, A, s, hs, _ => by
    rw [card_zero_leaves hs]
    rfl
  | 1, A, s, hs, hA => by
    obtain ⟨v, hv⟩ : ∃ v, A.erase s = {v} :=
      Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hs, hA])
    have hvs : v ≠ s := by
      have : v ∈ A.erase s := by
        rw [hv]
        exact Finset.mem_singleton_self v
      exact Finset.ne_of_mem_erase this
    rw [card_tree_one (v := v) (by rw [← Finset.insert_erase hs, hv]) hvs]
    rfl
  | ℓ + 2, A, s, hs, hA => by
    have IH := card_tree (ℓ + 1)
    rw [card_eq_sum_fiber (A.erase s)
      (fun (N : Net A s ∅ ∅ (ℓ + 2)) lam => N.1.2 (Fin.last _) = lam)
      (fun N => ⟨_, Finset.mem_erase.mpr ⟨N.2.leafS _, N.2.leafA _⟩, rfl⟩)
      (fun N k k' h1 h2 => h1.symm.trans h2)]
    have hterm : ∀ lam ∈ A.erase s,
        Nat.card {N : Net A s ∅ ∅ (ℓ + 2) // N.1.2 (Fin.last _) = lam} =
          (2 * ℓ + 2) * (treeC (ℓ + 1) * (2 * ℓ + 1)) := by
      intro lam hlam
      obtain ⟨hls, hlA⟩ := Finset.mem_erase.mp hlam
      have hcard : ((A.erase s).erase lam).card = 2 * ℓ + 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hls, hlA⟩),
          Finset.card_erase_of_mem hs, hA]
        omega
      rw [card_eq_sum_fiber ((A.erase s).erase lam)
        (fun (N : {N : Net A s ∅ ∅ (ℓ + 2) // N.1.2 (Fin.last _) = lam}) p =>
          N.1.1.1.Adj p lam) ?_ ?_]
      · have hp : ∀ p ∈ (A.erase s).erase lam,
            Nat.card {N' : {N : Net A s ∅ ∅ (ℓ + 2) // N.1.2 (Fin.last _) = lam} //
              N'.1.1.1.Adj p lam} = treeC (ℓ + 1) * (2 * ℓ + 1) := by
          intro p hp
          obtain ⟨hpl, hps, hpA⟩ := mem_erase_erase.mp hp
          have hsl : s ∈ A.erase lam := Finset.mem_erase.mpr ⟨Ne.symm hls, hs⟩
          have hpl' : p ∈ A.erase lam := Finset.mem_erase.mpr ⟨hpl, hpA⟩
          rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
              (fun N : Net A s ∅ ∅ (ℓ + 2) => N.1.2 (Fin.last _) = lam)
              (fun N => N.1.1.Adj p lam)),
            card_leaf hlA hls (Finset.notMem_empty _) hpA hps hpl (Finset.notMem_empty _),
            card_tree_suppr_single hsl hpl' hps,
            IH _ _ (Finset.mem_erase.mpr ⟨Ne.symm hps, hsl⟩)
              (by rw [Finset.card_erase_of_mem hpl', Finset.card_erase_of_mem hlA, hA]; omega),
            Finset.card_erase_of_mem hlA, hA]
          congr 1
        rw [Finset.sum_congr rfl hp, Finset.sum_const, smul_eq_mul, hcard]
      · rintro ⟨⟨⟨G, f⟩, h⟩, hfl⟩
        obtain ⟨a, ha⟩ := h.unique_parent hlA hls (Finset.notMem_empty _)
        have hal : G.Adj a lam := (ha a).mpr rfl
        refine ⟨a, mem_erase_erase.mpr ⟨?_, ?_, (h.supp _ _ hal).1⟩, hal⟩
        · rintro rfl
          exact h.acyc.irrefl _ hal
        · rintro rfl
          have h0 := h.eq_of_sentinel_leaf hs (i := Fin.last _) (hfl ▸ hal) (f 0)
            (h.leafA 0) (h.leafS 0)
          exact absurd (h.inj h0) (by simp [Fin.ext_iff])
      · rintro ⟨⟨⟨G, f⟩, h⟩, hfl⟩ p p' h1 h2
        obtain ⟨a, ha⟩ := h.unique_parent hlA hls (Finset.notMem_empty _)
        exact ((ha p).mp h1).trans ((ha p').mp h2).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hs,
      hA]
    simp only [treeC, show ℓ + 2 ≠ 0 by omega, show ℓ + 1 ≠ 0 by omega, ite_false]
    rw [show 2 * (ℓ + 2) - 1 = 2 * ℓ + 1 + 1 + 1 by omega,
      show 2 * (ℓ + 2) - 3 = 2 * ℓ + 1 by omega, show 2 * (ℓ + 1) - 1 = 2 * ℓ + 1 by omega,
      show 2 * (ℓ + 1) - 3 = 2 * ℓ - 1 by omega, Nat.factorial_succ (2 * ℓ + 1 + 1),
      Nat.factorial_succ (2 * ℓ + 1), Nat.doubleFactorial_add_one (2 * ℓ)]
    ring

/-- The recursion for `T̃_{1,ℓ}`. -/
private def cnt : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => (2 * ℓ + 2) * cnt ℓ + if ℓ = 0 then 0 else (ℓ + 1) * Nat.doubleFactorial (2 * ℓ - 1)

private theorem mem_erase3 {A : Finset V} {a b c v : V} :
    v ∈ ((A.erase a).erase b).erase c ↔ v ≠ c ∧ v ≠ b ∧ v ≠ a ∧ v ∈ A := by
  simp [Finset.mem_erase]

private theorem mem_erase4 {A : Finset V} {a b c d v : V} :
    v ∈ (((A.erase a).erase b).erase c).erase d ↔ v ≠ d ∧ v ≠ c ∧ v ≠ b ∧ v ≠ a ∧ v ∈ A := by
  simp [Finset.mem_erase]

/-- The case where the last leaf hangs below the reticulation. -/
private theorem card_case_ret [Finite V] {A : Finset V} {s rho lam : V} {ℓ : ℕ} (hs : s ∈ A)
    (hrA : rho ∈ A) (hrs : rho ≠ s) (hlA : lam ∈ A) (hls : lam ≠ s) (hlr : lam ≠ rho)
    (hA : A.card = 2 * ℓ + 4) :
    Nat.card {N : Net A s ∅ {rho} (ℓ + 1) // N.1.2 (Fin.last _) = lam ∧ N.1.1.Adj rho lam} =
      (2 * ℓ + 1).choose 2 * (treeC ℓ * (2 * ℓ - 1) * (2 * ℓ)) := by
  classical
  set S := ((A.erase s).erase lam).erase rho with hS
  have hScard : S.card = 2 * ℓ + 1 := by
    rw [hS, Finset.card_erase_of_mem (mem_erase_erase.mpr ⟨Ne.symm hlr, hrs, hrA⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hls, hlA⟩), Finset.card_erase_of_mem hs, hA]
    omega
  rw [card_eq_sum_fiber (S.powersetCard 2)
    (fun (N : {N : Net A s ∅ {rho} (ℓ + 1) // N.1.2 (Fin.last _) = lam ∧ N.1.1.Adj rho lam}) U =>
      ∀ y, N.1.1.1.Adj y rho ↔ y ∈ U) ?_ ?_]
  · have hU : ∀ U ∈ S.powersetCard 2,
        Nat.card {N' : {N : Net A s ∅ {rho} (ℓ + 1) //
          N.1.2 (Fin.last _) = lam ∧ N.1.1.Adj rho lam} // ∀ y, N'.1.1.1.Adj y rho ↔ y ∈ U} =
          treeC ℓ * (2 * ℓ - 1) * (2 * ℓ) := by
      intro U hU
      obtain ⟨hUS, hU2⟩ := Finset.mem_powersetCard.mp hU
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU2
      have haS : a ∈ S := hUS (by simp)
      have hbS : b ∈ S := hUS (by simp)
      rw [hS, mem_erase3] at haS hbS
      obtain ⟨har, hal, has, haA⟩ := haS
      obtain ⟨hbr, hbl, hbs, hbA⟩ := hbS
      have hA2 : ((A.erase lam).erase rho).card = 2 * ℓ + 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hlr, hrA⟩),
          Finset.card_erase_of_mem hlA, hA]
        omega
      have hs2 : s ∈ (A.erase lam).erase rho := mem_erase_erase.mpr ⟨Ne.symm hrs, Ne.symm hls, hs⟩
      have ha2 : a ∈ (A.erase lam).erase rho := mem_erase_erase.mpr ⟨har, hal, haA⟩
      have hb3 : b ∈ ((A.erase lam).erase rho).erase a :=
        Finset.mem_erase.mpr ⟨Ne.symm hab, mem_erase_erase.mpr ⟨hbr, hbl, hbA⟩⟩
      have hs3 : s ∈ ((A.erase lam).erase rho).erase a := Finset.mem_erase.mpr ⟨Ne.symm has, hs2⟩
      rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
          (fun N : Net A s ∅ {rho} (ℓ + 1) => N.1.2 (Fin.last _) = lam ∧ N.1.1.Adj rho lam)
          (fun N => ∀ y, N.1.1.Adj y rho ↔ y ∈ ({a, b} : Finset V))).trans
          (Equiv.subtypeEquivRight (fun _ => and_assoc))),
        card_ret hlA hls hrA hrs (Ne.symm hlr) (by simp [hab])
          (by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact ha2
            · exact mem_erase_erase.mpr ⟨hbr, hbl, hbA⟩)
          (by simp [Ne.symm has, Ne.symm hbs]),
        card_tree_suppr hs2 ha2 has, card_tree_suppr_single hs3 hb3 hbs,
        card_tree ℓ _ _ (Finset.mem_erase.mpr ⟨Ne.symm hbs, hs3⟩)
          (by rw [Finset.card_erase_of_mem hb3, Finset.card_erase_of_mem ha2, hA2]; omega),
        Finset.card_erase_of_mem ha2, hA2]
      rw [show 2 * ℓ + 2 - 1 - 2 = 2 * ℓ - 1 by omega, show 2 * ℓ + 2 - 2 = 2 * ℓ by omega]
    rw [Finset.sum_congr rfl hU, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hScard]
  · rintro ⟨⟨⟨G, f⟩, h⟩, hfl, hrl⟩
    refine ⟨A.filter (fun y => G.Adj y rho), ?_, fun y => by
      simp only [Finset.mem_filter]
      exact ⟨fun h1 => ⟨(h.supp _ _ h1).1, h1⟩, fun h1 => h1.2⟩⟩
    rw [Finset.mem_powersetCard]
    constructor
    · intro y hy
      rw [Finset.mem_filter] at hy
      rw [hS, mem_erase3]
      refine ⟨?_, ?_, ?_, hy.1⟩
      · rintro rfl
        exact h.acyc.irrefl _ hy.2
      · rintro rfl
        rw [← hfl] at hy
        exact h.leaf_no_child _ _ hy.2
      · rintro rfl
        exact h.not_sentinel_ret hs hrA (Finset.mem_singleton_self _) hrs hy.2
    · have : ((A.filter (fun y => G.Adj y rho) : Finset V) : Set V) = inN G rho := by
        ext y
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_inN]
        exact ⟨fun h1 => h1.2, fun h1 => ⟨(h.supp _ _ h1).1, h1⟩⟩
      rw [← Set.ncard_coe_finset, this, h.indeg rho hrA]
      unfold rin
      simp [hrs]
  · rintro N U U' h1 h2
    ext y
    exact (h1 y).symm.trans (h2 y)

/-- The case where the last leaf hangs below a tree vertex `p`. -/
private theorem card_case_tree [Finite V] {A : Finset V} {s rho lam p : V} {ℓ : ℕ} (hs : s ∈ A)
    (hrA : rho ∈ A) (hrs : rho ≠ s) (hlA : lam ∈ A) (hls : lam ≠ s) (hlr : lam ≠ rho)
    (hpA : p ∈ A) (hps : p ≠ s) (hpl : p ≠ lam) (hpr : p ≠ rho) (hA : A.card = 2 * ℓ + 4)
    (IH : ∀ (A : Finset V) (s rho : V), s ∈ A → rho ∈ A → rho ≠ s → A.card = 2 * ℓ + 2 →
      Nat.card (Net A s ∅ {rho} ℓ) = (2 * ℓ).factorial * cnt ℓ) :
    Nat.card {N : Net A s ∅ {rho} (ℓ + 1) // N.1.2 (Fin.last _) = lam ∧ N.1.1.Adj p lam} =
      (2 * ℓ).factorial * cnt ℓ * (2 * ℓ + 2) + 2 * ℓ * (treeC ℓ * (2 * ℓ - 1)) := by
  classical
  have hlR : lam ∉ ({rho} : Finset V) := by simpa using hlr
  have hpR : p ∉ ({rho} : Finset V) := by simpa using hpr
  have hs1 : s ∈ A.erase lam := Finset.mem_erase.mpr ⟨Ne.symm hls, hs⟩
  have hp1 : p ∈ A.erase lam := Finset.mem_erase.mpr ⟨hpl, hpA⟩
  have hr1 : rho ∈ A.erase lam := Finset.mem_erase.mpr ⟨Ne.symm hlr, hrA⟩
  have hA1 : (A.erase lam).card = 2 * ℓ + 3 := by
    rw [Finset.card_erase_of_mem hlA, hA]
    omega
  rw [card_leaf hlA hls hlR hpA hps hpl hpR,
    ← Nat.card_congr (Equiv.sumCompl (fun N : Net (A.erase lam) s {p} {rho} ℓ =>
      SuppOK N.1.1 p)), Nat.card_sum,
    card_net_suppOK hs1 hp1 hps hpr hr1 hrs,
    IH _ _ _ (Finset.mem_erase.mpr ⟨Ne.symm hps, hs1⟩) (Finset.mem_erase.mpr ⟨Ne.symm hpr, hr1⟩)
      hrs (by rw [Finset.card_erase_of_mem hp1, hA1]; omega), hA1]
  rw [show 2 * ℓ + 3 - 1 = 2 * ℓ + 2 by omega]
  congr 1
  set T := (((A.erase s).erase lam).erase p).erase rho with hT
  have hTcard : T.card = 2 * ℓ := by
    rw [hT, Finset.card_erase_of_mem (mem_erase3.mpr ⟨Ne.symm hpr, Ne.symm hlr, hrs, hrA⟩),
      Finset.card_erase_of_mem (mem_erase_erase.mpr ⟨hpl, hps, hpA⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hls, hlA⟩), Finset.card_erase_of_mem hs, hA]
    omega
  rw [card_eq_sum_fiber T
    (fun (N : {N : Net (A.erase lam) s {p} {rho} ℓ // ¬ SuppOK N.1.1 p}) u =>
      N.1.1.1.Adj u p ∧ N.1.1.1.Adj p rho ∧ N.1.1.1.Adj u rho) ?_ ?_]
  · have hu : ∀ u ∈ T, Nat.card {N' : {N : Net (A.erase lam) s {p} {rho} ℓ //
        ¬ SuppOK N.1.1 p} // N'.1.1.1.Adj u p ∧ N'.1.1.1.Adj p rho ∧ N'.1.1.1.Adj u rho} =
        treeC ℓ * (2 * ℓ - 1) := by
      intro u hu
      rw [hT, mem_erase4] at hu
      obtain ⟨hur, hup, hul, hus, huA⟩ := hu
      have hr2 : rho ∈ (A.erase lam).erase p :=
        mem_erase_erase.mpr ⟨Ne.symm hpr, Ne.symm hlr, hrA⟩
      have hu2 : u ∈ ((A.erase lam).erase p).erase rho := mem_erase3.mpr ⟨hur, hup, hul, huA⟩
      have hs2 : s ∈ ((A.erase lam).erase p).erase rho :=
        mem_erase3.mpr ⟨Ne.symm hrs, Ne.symm hps, Ne.symm hls, hs⟩
      have hA2 : (((A.erase lam).erase p).erase rho).card = 2 * ℓ + 1 := by
        rw [Finset.card_erase_of_mem hr2, Finset.card_erase_of_mem hp1, hA1]
        omega
      rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype
          (p := fun N : Net (A.erase lam) s {p} {rho} ℓ => ¬ SuppOK N.1.1 p)
          (q := fun N => N.1.1.Adj u p ∧ N.1.1.Adj p rho ∧ N.1.1.Adj u rho)
          (fun {_} hN hok => hok u rho hN.1 hN.2.1 hN.2.2)),
        card_mid hp1 hps hus hrs,
        card_tree_suppr_at hr2 hrs (Finset.mem_singleton_self u) hu2 hus,
        card_tree_suppr_single hs2 hu2 hus,
        card_tree ℓ _ _ (Finset.mem_erase.mpr ⟨Ne.symm hus, hs2⟩)
          (by rw [Finset.card_erase_of_mem hu2, hA2]; omega), hA2]
      rw [show 2 * ℓ + 1 - 2 = 2 * ℓ - 1 by omega]
    rw [Finset.sum_congr rfl hu, Finset.sum_const, smul_eq_mul, hTcard]
  · rintro ⟨⟨⟨G, f⟩, h⟩, hN⟩
    simp only [SuppOK, not_forall, not_not] at hN
    obtain ⟨u, c, hup, hpc, huc⟩ := hN
    have hup' : u ≠ p := by
      rintro rfl
      exact h.acyc.irrefl _ hup
    have hc : c = rho := Finset.mem_singleton.mp (h.mem_R_of_two_parents huc hpc hup')
    rw [hc] at hpc huc
    refine ⟨u, ?_, hup, hpc, huc⟩
    rw [hT, mem_erase4]
    refine ⟨?_, hup', Finset.ne_of_mem_erase (h.supp _ _ hup).1, ?_,
      Finset.mem_of_mem_erase (h.supp _ _ hup).1⟩
    · rintro rfl
      exact h.acyc.irrefl _ huc
    · rintro rfl
      obtain ⟨c0, hc0⟩ := h.unique_child_sentinel hs1
      exact hpr (((hc0 p).mp hup).trans ((hc0 _).mp huc).symm)
  · rintro ⟨⟨⟨G, f⟩, h⟩, hN⟩ u u' h1 h2
    obtain ⟨a, ha⟩ := h.unique_parent hp1 hps hpR
    exact ((ha u).mp h1.1).trans ((ha u').mp h2.1).symm

private theorem cnt_succ_succ (m : ℕ) :
    cnt (m + 2) = (2 * m + 4) * cnt (m + 1) + (m + 2) * Nat.doubleFactorial (2 * m + 1) := by
  change (2 * (m + 1) + 2) * cnt (m + 1) +
    (if m + 1 = 0 then 0 else (m + 1 + 1) * Nat.doubleFactorial (2 * (m + 1) - 1)) = _
  simp only [show m + 1 ≠ 0 by omega, ite_false, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  ring

private theorem card_net [Finite V] : ∀ (ℓ : ℕ) (A : Finset V) (s rho : V), s ∈ A → rho ∈ A →
    rho ≠ s → A.card = 2 * ℓ + 2 → Nat.card (Net A s ∅ {rho} ℓ) = (2 * ℓ).factorial * cnt ℓ
  | 0, A, s, rho, hs, _, _, _ => by
    rw [card_zero_leaves hs]
    rfl
  | ℓ + 1, A, s, rho, hs, hrA, hrs, hA => by
    have IH := card_net ℓ
    have hA' : A.card = 2 * ℓ + 4 := by
      rw [hA]
      ring
    rw [card_eq_sum_fiber ((A.erase s).erase rho)
      (fun (N : Net A s ∅ {rho} (ℓ + 1)) lam => N.1.2 (Fin.last _) = lam)
      (fun N => ⟨_, mem_erase_erase.mpr ⟨fun h' => N.2.leafR _ (by
        rw [h']
        exact Finset.mem_singleton_self _), N.2.leafS _, N.2.leafA _⟩, rfl⟩)
      (fun N k k' h1 h2 => h1.symm.trans h2)]
    have hterm : ∀ lam ∈ (A.erase s).erase rho,
        Nat.card {N : Net A s ∅ {rho} (ℓ + 1) // N.1.2 (Fin.last _) = lam} =
          (2 * ℓ + 1).choose 2 * (treeC ℓ * (2 * ℓ - 1) * (2 * ℓ)) +
            (2 * ℓ + 1) * ((2 * ℓ).factorial * cnt ℓ * (2 * ℓ + 2) +
              2 * ℓ * (treeC ℓ * (2 * ℓ - 1))) := by
      intro lam hlam
      obtain ⟨hlr, hls, hlA⟩ := mem_erase_erase.mp hlam
      have hrl' : rho ∈ (A.erase s).erase lam := mem_erase_erase.mpr ⟨Ne.symm hlr, hrs, hrA⟩
      rw [card_eq_sum_fiber ((A.erase s).erase lam)
        (fun (N : {N : Net A s ∅ {rho} (ℓ + 1) // N.1.2 (Fin.last _) = lam}) p =>
          N.1.1.1.Adj p lam) ?_ ?_, ← Finset.add_sum_erase _ _ hrl']
      · have hp : ∀ p ∈ ((A.erase s).erase lam).erase rho,
            Nat.card {N' : {N : Net A s ∅ {rho} (ℓ + 1) // N.1.2 (Fin.last _) = lam} //
              N'.1.1.1.Adj p lam} = (2 * ℓ).factorial * cnt ℓ * (2 * ℓ + 2) +
                2 * ℓ * (treeC ℓ * (2 * ℓ - 1)) := by
          intro p hp
          rw [mem_erase3] at hp
          obtain ⟨hpr, hpl, hps, hpA⟩ := hp
          rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
            (fun N : Net A s ∅ {rho} (ℓ + 1) => N.1.2 (Fin.last _) = lam)
            (fun N => N.1.1.Adj p lam))]
          exact card_case_tree hs hrA hrs hlA hls hlr hpA hps hpl hpr hA' IH
        have hcard : (((A.erase s).erase lam).erase rho).card = 2 * ℓ + 1 := by
          rw [Finset.card_erase_of_mem hrl', Finset.card_erase_of_mem (Finset.mem_erase.mpr
            ⟨hls, hlA⟩), Finset.card_erase_of_mem hs, hA']
          omega
        rw [Finset.sum_congr rfl hp, Finset.sum_const, smul_eq_mul, hcard,
          Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
            (fun N : Net A s ∅ {rho} (ℓ + 1) => N.1.2 (Fin.last _) = lam)
            (fun N => N.1.1.Adj rho lam)),
          card_case_ret hs hrA hrs hlA hls hlr hA']
      · rintro ⟨⟨⟨G, f⟩, h⟩, hfl⟩
        have hlR : lam ∉ ({rho} : Finset V) := by simpa using hlr
        obtain ⟨a, ha⟩ := h.unique_parent hlA hls hlR
        have hal : G.Adj a lam := (ha a).mpr rfl
        refine ⟨a, mem_erase_erase.mpr ⟨?_, ?_, (h.supp _ _ hal).1⟩, hal⟩
        · rintro rfl
          exact h.acyc.irrefl _ hal
        · rintro rfl
          have h0 := h.eq_of_sentinel_leaf hs (i := Fin.last _) (hfl ▸ hal) rho hrA hrs
          exact hlr (hfl ▸ h0).symm
      · rintro ⟨⟨⟨G, f⟩, h⟩, hfl⟩ p p' h1 h2
        have hlR : lam ∉ ({rho} : Finset V) := by simpa using hlr
        obtain ⟨a, ha⟩ := h.unique_parent hlA hls hlR
        exact ((ha p).mp h1).trans ((ha p').mp h2).symm
    have hcard : ((A.erase s).erase rho).card = 2 * ℓ + 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrs, hrA⟩),
        Finset.card_erase_of_mem hs, hA']
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcard]
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp [treeC, cnt]
    · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
      have hc : (2 * (m + 1) + 1).choose 2 = (2 * m + 3) * (m + 1) := by
        rw [Nat.choose_two_right, show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega,
          show (2 * (m + 1) + 1) * (2 * (m + 1)) = 2 * ((2 * m + 3) * (m + 1)) by ring]
        exact Nat.mul_div_cancel_left _ two_pos
      rw [cnt_succ_succ, hc]
      simp only [treeC, show m + 1 ≠ 0 by omega, ite_false]
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 3 = 2 * m - 1 by omega,
        show 2 * (m + 1 + 1) = 2 * m + 1 + 1 + 1 + 1 by ring,
        show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.factorial_succ (2 * m + 1 + 1 + 1), Nat.factorial_succ (2 * m + 1 + 1),
        Nat.factorial_succ (2 * m + 1), Nat.doubleFactorial_add_one (2 * m)]
      ring

/-! ### Relabelling, rigidity and the orbit count -/

section Orbit

open Digraph.SecondNeighborhood (outDegree)

variable {W : Type*}

/-- Transport a digraph along a permutation of its vertices. -/
private def relabel (e : W ≃ W) (G : Digraph W) : Digraph W where
  Adj a b := G.Adj (e.symm a) (e.symm b)

private theorem relabel_adj (e : W ≃ W) (G : Digraph W) (a b : W) :
    (relabel e G).Adj (e a) (e b) ↔ G.Adj a b := by
  simp [relabel]

private theorem inDegree_relabel [Finite W] (e : W ≃ W) (G : Digraph W) (v : W) :
    inDegree (relabel e G) (e v) = inDegree G v :=
  Nat.card_congr (Equiv.subtypeEquiv e (fun u => (relabel_adj e G u v).symm)).symm

private theorem outDegree_relabel [Finite W] (e : W ≃ W) (G : Digraph W) (v : W) :
    outDegree (relabel e G) (e v) = outDegree G v := by
  unfold outDegree
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquiv e (fun w => (relabel_adj e G v w).symm)).symm

private theorem isRet_relabel [Finite W] (e : W ≃ W) (G : Digraph W) (v : W) :
    IsReticulation (relabel e G) (e v) ↔ IsReticulation G v := by
  unfold IsReticulation
  rw [inDegree_relabel]

private theorem isTreeChild_relabel [Finite W] (e : W ≃ W) {G : Digraph W} {r : W}
    (h : IsTreeChild G r) : IsTreeChild (relabel e G) (e r) := by
  obtain ⟨⟨hac, hreach, hin, hout, hcls⟩, htc⟩ := h
  refine ⟨⟨?_, ?_, by rw [inDegree_relabel]; exact hin, by rw [outDegree_relabel]; exact hout,
    ?_⟩, ?_⟩
  · obtain ⟨rk, hrk⟩ := exists_rank hac
    exact acyclic_of_rank (fun w => rk (e.symm w)) (fun a b hab => hrk _ _ hab)
  · intro v
    have := Relation.ReflTransGen.lift e (p := (relabel e G).Adj)
      (fun a b hab => (relabel_adj e G a b).mpr hab) _ _ (hreach (e.symm v))
    simpa [Function.onFun] using this
  · intro v hv
    have hv' : e.symm v ≠ r := fun h' => hv (by rw [← h']; simp)
    have := hcls (e.symm v) hv'
    rw [← inDegree_relabel e, ← outDegree_relabel e] at this
    simpa using this
  · intro v hv
    rw [← e.apply_symm_apply v, outDegree_relabel] at hv
    obtain ⟨w, hw, hwr⟩ := htc _ hv
    refine ⟨e w, ?_, ?_⟩
    · have := (relabel_adj e G (e.symm v) w).mpr hw
      simpa using this
    · rw [isRet_relabel]
      exact hwr

private theorem retCount_relabel [Finite W] (e : W ≃ W) (G : Digraph W) :
    reticulationCount (relabel e G) = reticulationCount G :=
  Nat.card_congr (Equiv.subtypeEquiv e (fun v => (isRet_relabel e G v).symm)).symm

private instance leafLabelled_finite {m ℓ : ℕ} : Finite (LeafLabelled m ℓ) := by
  unfold LeafLabelled
  infer_instance

/-- The leaf-labelled tree-child networks with one reticulation, as labelled structures. -/
private abbrev TC (m ℓ : ℕ) : Type :=
  {x : LeafLabelled m ℓ // IsTreeChild x.val.1 x.val.2.1 ∧ reticulationCount x.val.1 = 1}

/-- Relabel a network along a permutation. -/
private def act {m ℓ : ℕ} (e : Fin m ≃ Fin m) (x : TC m ℓ) : TC m ℓ :=
  ⟨⟨(relabel e x.1.1.1, e x.1.1.2.1, e ∘ x.1.1.2.2), e.injective.comp x.1.2.1, fun v => by
      rw [← e.apply_symm_apply v, outDegree_relabel, x.1.2.2]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, by simp [hi]⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, by simpa using congrArg e.symm hi⟩⟩,
    isTreeChild_relabel e x.2.1, by rw [retCount_relabel]; exact x.2.2⟩

private theorem iso_equivalence {m ℓ : ℕ} :
    Equivalence (fun p q : TC m ℓ => LeafLabelledIso p.val q.val) where
  refl _ := ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
  symm := by
    rintro p q ⟨e, h1, h2, h3⟩
    refine ⟨e.symm, by rw [← h1]; simp, fun i => by rw [← h2]; simp, fun u v => ?_⟩
    rw [h3]
    simp
  trans := by
    rintro p q t ⟨e, h1, h2, h3⟩ ⟨e', h1', h2', h3'⟩
    refine ⟨e.trans e', by simp [h1, h1'], fun i => by simp [h2, h2'], fun u v => ?_⟩
    rw [h3, h3']
    rfl

/-- A leaf-fixing automorphism of a tree-child network is the identity. -/
private theorem rigid {m ℓ : ℕ} (x : TC m ℓ) (g : Fin m ≃ Fin m)
    (hf : ∀ i, g (x.1.1.2.2 i) = x.1.1.2.2 i)
    (hG : ∀ u v, x.1.1.1.Adj u v ↔ x.1.1.1.Adj (g u) (g v)) : ∀ v, g v = v := by
  obtain ⟨⟨⟨G, r, f⟩, hinj, hleaf⟩, ⟨⟨hac, hreach, hin, hout, hcls⟩, htc⟩, hret⟩ := x
  simp only at hf hG hleaf hin hcls htc hac
  obtain ⟨rk, hrk⟩ := exists_rank hac
  have hdec : ∀ v w, G.Adj v w →
      Finset.univ.sup rk + 1 - rk w < Finset.univ.sup rk + 1 - rk v := fun v w h => by
    have h1 := hrk v w h
    have h2 : rk w ≤ Finset.univ.sup rk := Finset.le_sup (Finset.mem_univ w)
    omega
  intro v
  refine (measure (fun v => Finset.univ.sup rk + 1 - rk v)).wf.induction v
    (C := fun v => g v = v) ?_
  intro v ih
  by_cases h0 : outDegree G v = 0
  · obtain ⟨i, rfl⟩ := (hleaf v).mp h0
    exact hf i
  · obtain ⟨w, hvw, hwr⟩ := htc v h0
    have hgw : g w = w := ih w (hdec v w hvw)
    by_contra hne
    have h1 : G.Adj (g v) w := by
      have := (hG v w).mp hvw
      rwa [hgw] at this
    have hdeg : inDegree G w = (inN G w).ncard := Nat.card_coe_set_eq (inN G w)
    have h2 : 2 ≤ inDegree G w := by
      rw [hdeg, ← Set.ncard_pair (Ne.symm hne)]
      exact Set.ncard_le_ncard (by
        intro y hy
        rcases hy with rfl | rfl
        · exact hvw
        · exact h1)
    have hwr' : w ≠ r := by
      rintro rfl
      omega
    unfold IsReticulation at hwr
    rcases hcls w hwr' with ⟨h3, -⟩ | ⟨h3, -⟩ <;> omega

private theorem card_fiber_perm {m ℓ : ℕ} (x0 : TC m ℓ) :
    Nat.card {x : TC m ℓ // LeafLabelledIso x0.val x.val} = m.factorial := by
  rw [show m.factorial = Nat.card (Equiv.Perm (Fin m)) by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]]
  refine (Nat.card_eq_of_bijective (fun e : Equiv.Perm (Fin m) =>
    (⟨act e x0, e, rfl, fun _ => rfl, fun u v => (relabel_adj e _ u v).symm⟩ :
      {x : TC m ℓ // LeafLabelledIso x0.val x.val})) ⟨?_, ?_⟩).symm
  · intro e e' heq
    have hx := congrArg Subtype.val heq
    have hG : relabel e x0.1.1.1 = relabel e' x0.1.1.1 :=
      congrArg (fun x : TC m ℓ => x.1.1.1) hx
    have hf : e ∘ x0.1.1.2.2 = e' ∘ x0.1.1.2.2 := congrArg (fun x : TC m ℓ => x.1.1.2.2) hx
    have key := rigid x0 (e.trans e'.symm) (fun i => by
        have := congrFun hf i
        simp only [Function.comp_apply] at this
        simp [this])
      (fun u v => by
        rw [← relabel_adj e x0.1.1.1 u v, hG]
        simp [relabel])
    exact Equiv.ext fun v => (Equiv.symm_apply_eq e').mp (by simpa using key v)
  · rintro ⟨x, e, h1, h2, h3⟩
    refine ⟨e, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext h1 (funext h2))
    ext a b
    change x0.1.1.1.Adj (e.symm a) (e.symm b) ↔ _
    rw [h3]
    simp

private theorem card_TC {m ℓ : ℕ} : Nat.card (TC m ℓ) =
    Nat.card (Quot fun p q : TC m ℓ => LeafLabelledIso p.val q.val) * m.factorial := by
  have := Fintype.ofFinite (Quot fun p q : TC m ℓ => LeafLabelledIso p.val q.val)
  rw [card_eq_sum_fiber
    (Finset.univ : Finset (Quot fun p q : TC m ℓ => LeafLabelledIso p.val q.val))
    (fun (x : TC m ℓ) q => Quot.mk _ x = q)
    (fun x => ⟨_, Finset.mem_univ _, rfl⟩) (fun x k k' h1 h2 => h1.symm.trans h2)]
  have hq : ∀ q ∈ (Finset.univ : Finset (Quot fun p q : TC m ℓ => LeafLabelledIso p.val q.val)),
      Nat.card {x : TC m ℓ // Quot.mk _ x = q} = m.factorial := by
    intro q _
    obtain ⟨x0, rfl⟩ := Quot.exists_rep q
    have hiff : ∀ x : TC m ℓ, Quot.mk (fun p q : TC m ℓ => LeafLabelledIso p.val q.val) x =
        Quot.mk _ x0 ↔ LeafLabelledIso x0.val x.val := fun x =>
      ⟨fun h => iso_equivalence.symm (iso_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h)),
        fun h => Quot.sound (iso_equivalence.symm h)⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    exact card_fiber_perm x0
  rw [Finset.sum_congr rfl hq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

/-! ### Planting the root -/

section Plant

open Digraph.SecondNeighborhood (outDegree)

variable {W : Type*}

/-- Add a sentinel `none` above the root `r`. -/
private def plant (G : Digraph W) (r : W) : Digraph (Option W) where
  Adj a b := match a, b with
    | none, some y => y = r
    | some x, some y => G.Adj x y
    | _, none => False

@[simp] private theorem plant_none_some {G : Digraph W} {r y : W} :
    (plant G r).Adj none (some y) ↔ y = r := Iff.rfl

@[simp] private theorem plant_some_some {G : Digraph W} {r x y : W} :
    (plant G r).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

@[simp] private theorem plant_right_none {G : Digraph W} {r : W} {a : Option W} :
    ¬ (plant G r).Adj a none := by
  cases a <;> exact id

private theorem inDegree_eq_ncard [Finite W] (G : Digraph W) (v : W) :
    inDegree G v = (inN G v).ncard :=
  Nat.card_coe_set_eq (inN G v)

private theorem ncard_inN_plant [Finite W] [DecidableEq W] (G : Digraph W) (r y : W) :
    (inN (plant G r) (some y)).ncard = inDegree G y + if y = r then 1 else 0 := by
  classical
  rw [inDegree_eq_ncard]
  by_cases hy : y = r
  · have : inN (plant G r) (some y) = insert none (some '' inN G y) := by
      ext a
      cases a <;> simp [hy]
    rw [this, Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _
      (Option.some_injective W)]
    simp [hy]
  · have : inN (plant G r) (some y) = some '' inN G y := by
      ext a
      cases a <;> simp [hy]
    rw [this, Set.ncard_image_of_injective _ (Option.some_injective W)]
    simp [hy]

private theorem ncard_outN_plant [Finite W] (G : Digraph W) (r y : W) :
    (outN (plant G r) (some y)).ncard = outDegree G y := by
  have : outN (plant G r) (some y) = some '' outN G y := by
    ext a
    cases a <;> simp
  rw [this, Set.ncard_image_of_injective _ (Option.some_injective W)]
  rfl

private theorem inN_plant_none (G : Digraph W) (r : W) : inN (plant G r) none = ∅ := by
  ext a
  simp

private theorem outN_plant_none (G : Digraph W) (r : W) :
    outN (plant G r) none = {some r} := by
  ext a
  cases a <;> simp

private theorem reach_of_plant {G : Digraph W} {r : W} {z : Option W}
    (h : Relation.ReflTransGen (plant G r).Adj none z) :
    ∀ v, z = some v → Relation.ReflTransGen G.Adj r v := by
  induction h with
  | refl => intro v hv; cases hv
  | @tail z' z _ hz ih =>
    intro v hv
    subst hv
    cases z' with
    | none =>
      rw [plant_none_some] at hz
      subst hz
      exact .refl
    | some u => exact (ih u rfl).tail hz

private theorem valid_plant {m ℓ : ℕ} (x : TC m ℓ) {ρ : Fin m}
    (hρ : IsReticulation x.1.1.1 ρ) :
    Valid (Finset.univ : Finset (Option (Fin m))) none ∅ {some ρ}
      (plant x.1.1.1 x.1.1.2.1) (some ∘ x.1.1.2.2) := by
  obtain ⟨⟨⟨G, r, f⟩, hinj, hleaf⟩, ⟨⟨hac, hreach, hin, hout, hcls⟩, htc⟩, hret⟩ := x
  simp only at hρ hinj hleaf hac hin hout hcls htc hret ⊢
  have huniq : ∀ v, IsReticulation G v → v = ρ := by
    intro v hv
    have := (Nat.card_eq_one_iff_unique.mp hret).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : {v // IsReticulation G v}) ⟨ρ, hρ⟩)
  unfold IsReticulation at hρ huniq
  have hrρ : r ≠ ρ := by
    rintro rfl
    omega
  have hρout : outDegree G ρ = 1 := by
    rcases hcls ρ (Ne.symm hrρ) with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · exact h1
  have hfρ : ∀ i, f i ≠ ρ := by
    intro i hi
    have := (hleaf ρ).mpr ⟨i, hi⟩
    omega
  refine ⟨fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_,
    (Option.some_injective _).comp hinj, fun _ => Finset.mem_univ _, fun _ => by simp,
    fun _ => Finset.notMem_empty _, fun i => by simpa using hfρ i, ?_, ?_⟩
  · obtain ⟨rk, hrk⟩ := exists_rank hac
    refine acyclic_of_rank (fun a => Option.elim a 0 (fun v => rk v + 1)) ?_
    rintro (_ | a) (_ | b) hab
    · exact absurd hab plant_right_none
    · simp
    · exact absurd hab plant_right_none
    · have := hrk a b hab
      simp only [Option.elim]
      omega
  · rintro (_ | y) -
    · rw [inN_plant_none, Set.ncard_empty]
      unfold rin
      simp
    · rw [ncard_inN_plant]
      unfold rin
      by_cases hyr : y = r
      · subst hyr
        simp [hin, hrρ]
      · by_cases hyρ : y = ρ
        · subst hyρ
          simp [hyr, hρ]
        · rcases hcls y hyr with ⟨h1, -⟩ | ⟨h1, -⟩
          · simp [hyr, hyρ, h1]
          · exact absurd (huniq y h1) hyρ
  · rintro (_ | y) -
    · rw [outN_plant_none, Set.ncard_singleton]
      unfold rout
      simp
    · rw [ncard_outN_plant]
      unfold rout
      by_cases hyl : ∃ i, f i = y
      · have := (hleaf y).mpr hyl
        simp [hyl, this]
      · have hy0 : outDegree G y ≠ 0 := fun h0 => hyl ((hleaf y).mp h0)
        by_cases hyρ : y = ρ
        · subst hyρ
          simp [hyl, hρout]
        · have hy2 : outDegree G y = 2 := by
            by_cases hyr : y = r
            · subst hyr
              exact hout
            · rcases hcls y hyr with ⟨-, h1 | h1⟩ | ⟨h1, -⟩
              · exact absurd h1 hy0
              · exact h1
              · exact absurd (huniq y h1) hyρ
          simp [hyl, hyρ, hy2]

/-- From a planted network back to the repository's networks. -/
private theorem exists_of_plant {m ℓ : ℕ} {ρ : Fin m}
    (N : Net (Finset.univ : Finset (Option (Fin m))) none ∅ {some ρ} ℓ) :
    ∃ x : TC m ℓ, IsReticulation x.1.1.1 ρ ∧
      plant x.1.1.1 x.1.1.2.1 = N.1.1 ∧ some ∘ x.1.1.2.2 = N.1.2 := by
  obtain ⟨⟨H, g⟩, h⟩ := N
  simp only
  have hu : none ∈ (Finset.univ : Finset (Option (Fin m))) := Finset.mem_univ _
  obtain ⟨c, hc⟩ := h.unique_child_sentinel hu
  obtain ⟨r, rfl⟩ : ∃ r, c = some r := by
    cases c with
    | none => exact absurd ((hc none).mpr rfl) (h.acyc.irrefl none)
    | some r => exact ⟨r, rfl⟩
  set G : Digraph (Fin m) := ⟨fun a b => H.Adj (some a) (some b)⟩ with hGdef
  have hnone : ∀ a, ¬ H.Adj a none := by
    intro a ha
    have h0 : (inN H none).ncard = 0 := by
      rw [h.indeg none hu]
      unfold rin
      simp
    rw [Set.ncard_eq_zero] at h0
    have : a ∈ inN H none := ha
    rw [h0] at this
    exact this
  have hplant : plant G r = H := by
    ext a b
    cases a with
    | none =>
      cases b with
      | none => exact ⟨fun h' => absurd h' plant_right_none, fun h' => absurd h' (hnone _)⟩
      | some y =>
        rw [plant_none_some, hc]
        simp
    | some x =>
      cases b with
      | none => exact ⟨fun h' => absurd h' plant_right_none, fun h' => absurd h' (hnone _)⟩
      | some y => exact Iff.rfl
  have hgs : ∀ i, (g i).isSome := fun i => Option.isSome_iff_ne_none.mpr (h.leafS i)
  set f : Fin ℓ → Fin m := fun i => (g i).get (hgs i) with hfdef
  have hg : some ∘ f = g := funext fun i => Option.some_get (hgs i)
  rw [← hplant, ← hg] at h
  have hin : ∀ y, inDegree G y + (if y = r then 1 else 0) = if y = ρ then 2 else 1 := by
    intro y
    rw [← ncard_inN_plant G r y, h.indeg (some y) (Finset.mem_univ _)]
    unfold rin
    simp
  have hout : ∀ y, outDegree G y =
      if ∃ i, f i = y then 0 else if y = ρ then 1 else 2 := by
    intro y
    rw [← ncard_outN_plant G r y, h.outdeg (some y) (Finset.mem_univ _)]
    unfold rout
    simp
  have hrρ : r ≠ ρ := by
    rintro rfl
    exact h.not_sentinel_ret hu (Finset.mem_univ _) (Finset.mem_singleton_self _) (by simp)
      (by simp)
  have hfρ : ∀ i, f i ≠ ρ := fun i hi => h.leafR i (by simp [hi])
  have hrleaf : ¬ ∃ i, f i = r := by
    rintro ⟨i, hi⟩
    have := h.eq_of_sentinel_leaf hu (i := i) (by simp [hi]) (some ρ) (Finset.mem_univ _)
      (by simp)
    simp only [Function.comp_apply, Option.some.injEq] at this
    exact hrρ (hi.symm.trans this.symm)
  have hinr : inDegree G r = 0 := by
    have := hin r
    simp only [ite_true, hrρ, ite_false] at this
    omega
  have hinρ : inDegree G ρ = 2 := by
    have := hin ρ
    simpa [Ne.symm hrρ] using this
  have hino : ∀ y, y ≠ r → y ≠ ρ → inDegree G y = 1 := by
    intro y hyr hyρ
    have := hin y
    simpa [hyr, hyρ] using this
  have hret : ∀ y, IsReticulation G y ↔ y = ρ := by
    intro y
    unfold IsReticulation
    constructor
    · intro h2
      by_contra hyρ
      by_cases hyr : y = r
      · subst hyr
        omega
      · rw [hino y hyr hyρ] at h2
        omega
    · rintro rfl
      exact hinρ
  have hρout : outDegree G ρ = 1 := by
    rw [hout]
    have : ¬ ∃ i, f i = ρ := fun ⟨i, hi⟩ => hfρ i hi
    simp [this]
  have hout2 : ∀ y, y ≠ ρ → (¬ ∃ i, f i = y) → outDegree G y = 2 := by
    intro y hyρ hyl
    rw [hout]
    simp [hyl, hyρ]
  obtain ⟨rk, hrk⟩ := exists_rank h.acyc
  refine ⟨⟨⟨(G, r, f), fun a b hab => h.inj (congrArg some hab), fun v => ?_⟩,
    ⟨⟨?_, ?_, hinr, hout2 r (hrρ) hrleaf, ?_⟩, ?_⟩, ?_⟩, (hret ρ).mpr rfl, hplant, hg⟩
  · rw [hout]
    by_cases hv : ∃ i, f i = v
    · simp [hv]
    · by_cases hvρ : v = ρ <;> simp [hv, hvρ]
  · exact acyclic_of_rank (fun v => rk (some v)) (fun a b hab => hrk _ _ hab)
  · intro v
    exact reach_of_plant (h.reach (some v) (Finset.mem_univ _)) v rfl
  · intro v hvr
    by_cases hvρ : v = ρ
    · subst hvρ
      exact Or.inr ⟨hinρ, hρout⟩
    · refine Or.inl ⟨hino v hvr hvρ, ?_⟩
      by_cases hv : ∃ i, f i = v
      · left
        rw [hout]
        simp [hv]
      · right
        exact hout2 v hvρ hv
  · intro v hv0
    by_cases hvρ : v = ρ
    · subst hvρ
      have h1 : (outN G v).ncard = 1 := hρout
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp h1
      have hvw : G.Adj v w := by
        have : w ∈ outN G v := by rw [hw]; rfl
        exact this
      refine ⟨w, hvw, ?_⟩
      rw [hret]
      rintro rfl
      exact h.acyc.irrefl (some _) hvw
    · have hv : ¬ ∃ i, f i = v := by
        intro hv
        apply hv0
        rw [hout]
        simp [hv]
      have h2 : (outN G v).ncard = 2 := hout2 v hvρ hv
      obtain ⟨a, b, hab, hab'⟩ := Set.ncard_eq_two.mp h2
      have ha : G.Adj v a := by
        have : a ∈ outN G v := by rw [hab']; exact Set.mem_insert _ _
        exact this
      have hb : G.Adj v b := by
        have : b ∈ outN G v := by rw [hab']; exact Set.mem_insert_of_mem _ rfl
        exact this
      by_cases haρ : a = ρ
      · refine ⟨b, hb, ?_⟩
        rw [hret]
        exact fun h' => hab (haρ.trans h'.symm)
      · exact ⟨a, ha, by rw [hret]; exact haρ⟩
  · rw [reticulationCount, Nat.card_congr (Equiv.subtypeEquivRight hret)]
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩, ⟨⟨ρ, rfl⟩⟩⟩

private theorem card_TC_ret {m ℓ : ℕ} (ρ : Fin m) :
    Nat.card {x : TC m ℓ // IsReticulation x.1.1.1 ρ} =
      Nat.card (Net (Finset.univ : Finset (Option (Fin m))) none ∅ {some ρ} ℓ) := by
  refine Nat.card_eq_of_bijective (fun x => ⟨(plant x.1.1.1.1 x.1.1.1.2.1, some ∘ x.1.1.1.2.2),
    valid_plant x.1 x.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨⟨⟨G, r, f⟩, h1⟩, h2⟩, h3⟩ ⟨⟨⟨⟨G', r', f'⟩, h1'⟩, h2'⟩, h3'⟩ heq
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
    obtain ⟨hG, hf⟩ := heq
    have hGG : G = G' := by
      ext a b
      have := congrArg (fun H : Digraph (Option (Fin m)) => H.Adj (some a) (some b)) hG
      simpa using this
    have hrr : r = r' := by
      have := congrArg (fun H : Digraph (Option (Fin m)) => H.Adj none (some r)) hG
      simpa using this
    have hff : f = f' := funext fun i => Option.some_injective _ (congrFun hf i)
    subst hGG hrr hff
    rfl
  · intro N
    obtain ⟨x, hx, hG, hf⟩ := exists_of_plant N
    exact ⟨⟨x, hx⟩, Subtype.ext (Prod.ext hG hf)⟩

private theorem card_TC_sum {m ℓ : ℕ} :
    Nat.card (TC m ℓ) = ∑ ρ : Fin m,
      Nat.card (Net (Finset.univ : Finset (Option (Fin m))) none ∅ {some ρ} ℓ) := by
  rw [card_eq_sum_fiber Finset.univ (fun (x : TC m ℓ) ρ => IsReticulation x.1.1.1 ρ) ?_ ?_]
  · exact Finset.sum_congr rfl (fun ρ _ => card_TC_ret ρ)
  · intro x
    obtain ⟨⟨ρ, hρ⟩⟩ := (Nat.card_eq_one_iff_unique.mp x.2.2).2
    exact ⟨ρ, Finset.mem_univ _, hρ⟩
  · intro x a b ha hb
    have := (Nat.card_eq_one_iff_unique.mp x.2.2).1
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨a, ha⟩ : {v // IsReticulation x.1.1.1 v}) ⟨b, hb⟩)

end Plant

end Orbit

/-! ### The closed form -/

private theorem cnt_closed (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (cnt ℓ : ℚ) = (ℓ : ℚ) * (Nat.doubleFactorial (2 * ℓ - 1) : ℚ) -
      (ℓ.factorial : ℚ) * 2 ^ (ℓ - 1) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num [cnt]
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (m + 1 + 1) - 1 = 2 * m + 1 + 2 by omega, show m + 1 + 1 - 1 = m + 1 by omega,
      Nat.doubleFactorial_add_two, Nat.factorial_succ (m + 1)]
    rw [show cnt (m + 1 + 1) = cnt (m + 2) from rfl, cnt_succ_succ]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega] at ih
    push_cast at ih ⊢
    rw [ih]
    ring

private theorem choose_mul_factorial (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((2 * ℓ).choose ℓ : ℚ) * ℓ.factorial = 2 ^ ℓ * Nat.doubleFactorial (2 * ℓ - 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show ℓ ≤ 2 * ℓ by omega)
  rw [show 2 * ℓ - ℓ = ℓ by omega] at h1
  have h2 : (2 * ℓ).factorial = 2 ^ ℓ * ℓ.factorial * Nat.doubleFactorial (2 * ℓ - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    have e1 : (2 * (k + 1)).factorial =
        Nat.doubleFactorial (2 * (k + 1)) * Nat.doubleFactorial (2 * k + 1) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      exact Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
    rw [e1, Nat.doubleFactorial_two_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hf : (ℓ.factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((2 * ℓ).choose ℓ : ℚ) * ℓ.factorial * ℓ.factorial =
      2 ^ ℓ * Nat.doubleFactorial (2 * ℓ - 1) * ℓ.factorial := by
    have : ((2 * ℓ).choose ℓ * ℓ.factorial * ℓ.factorial : ℕ) =
        2 ^ ℓ * ℓ.factorial * Nat.doubleFactorial (2 * ℓ - 1) := h1.trans h2
    have := congrArg (fun n : ℕ => (n : ℚ)) this
    push_cast at this
    rw [this]
    ring
  exact mul_right_cancel₀ hf h3

private theorem cnt_formula (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (cnt ℓ : ℚ) = (ℓ.factorial : ℚ) *
      ((ℓ : ℚ) / 2 ^ ℓ * ((2 * ℓ).choose ℓ : ℚ) - 2 ^ (ℓ - 1)) := by
  rw [cnt_closed ℓ hℓ, mul_sub]
  congr 1
  have h2 : (2 : ℚ) ^ ℓ ≠ 0 := by positivity
  rw [show (ℓ.factorial : ℚ) * ((ℓ : ℚ) / 2 ^ ℓ * ((2 * ℓ).choose ℓ : ℚ)) =
      ℓ * (((2 * ℓ).choose ℓ : ℚ) * ℓ.factorial) / 2 ^ ℓ by ring, choose_mul_factorial ℓ hℓ,
    eq_div_iff h2]
  ring

private theorem count_eq_cnt (ℓ : ℕ) : leafLabelledTreeChildCount 1 ℓ = cnt ℓ := by
  have h1 := card_TC (m := 2 * ℓ + 2 * 1 - 1) (ℓ := ℓ)
  rw [card_TC_sum] at h1
  have h2 : ∀ ρ : Fin (2 * ℓ + 2 * 1 - 1),
      Nat.card (Net (Finset.univ : Finset (Option (Fin (2 * ℓ + 2 * 1 - 1)))) none ∅
        {some ρ} ℓ) = (2 * ℓ).factorial * cnt ℓ := fun ρ =>
    card_net ℓ _ _ _ (Finset.mem_univ _) (Finset.mem_univ _) (by simp)
      (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega)
  rw [Finset.sum_congr rfl (fun ρ _ => h2 ρ), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  change Nat.card (Quot fun p q : TC (2 * ℓ + 2 * 1 - 1) ℓ => LeafLabelledIso p.val q.val) = _
  generalize Nat.card (Quot fun p q : TC (2 * ℓ + 2 * 1 - 1) ℓ => LeafLabelledIso p.val q.val) =
    q at h1 ⊢
  rw [show 2 * ℓ + 2 * 1 - 1 = 2 * ℓ + 1 by omega, Nat.factorial_succ] at h1
  have hpos : 0 < (2 * ℓ + 1) * (2 * ℓ).factorial := by positivity
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.symm.trans (by ring))

end Helpers

/-- **Leaf-labelled tree-child networks with one reticulation** (Fuchs, Gittenberger and
Mansouri, Theorem 3(i) with the display after Eq. (4)). For $\ell \ge 1$,

$$\tilde T_{1,\ell} = \ell!\Bigl(\frac{\ell}{2^{\ell}}\binom{2\ell}{\ell}
- 2^{\ell - 1}\Bigr),$$

so that $\tilde T_{1,3} = 21$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Theorem 3(i) with the display after Eq. (4), as the formula of Zhang that they recover. -/
public theorem leafLabelledTreeChildCount_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (leafLabelledTreeChildCount 1 ℓ : ℚ) =
      (ℓ.factorial : ℚ) *
        ((ℓ : ℚ) / 2 ^ ℓ * ((2 * ℓ).choose ℓ : ℚ) - 2 ^ (ℓ - 1)) ∧
      leafLabelledTreeChildCount 1 3 = 21
    := by
  refine ⟨?_, ?_⟩
  · rw [count_eq_cnt ℓ]
    exact cnt_formula ℓ hℓ
  · rw [count_eq_cnt 3]
    decide

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
