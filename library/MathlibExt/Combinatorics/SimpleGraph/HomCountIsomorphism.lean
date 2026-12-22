/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Recognizing finite simple graphs by homomorphism counts

Partition homomorphisms by their vertex kernel. Each admissible kernel contributes exactly
the injective maps out of its quotient; the equality kernel gives the labelled copies of the
original source. All other quotients have fewer vertices. This triangular relation recovers
labelled-copy counts without assuming the targets twin-free.
-/

namespace SimpleGraph

open Finset Function

variable {X V W : Type*} (F : SimpleGraph X) (G : SimpleGraph V) (H : SimpleGraph W)

private abbrev ker (f : F →g G) : Setoid X := Setoid.ker f
private abbrev fiber (r : Setoid X) := {f : F →g G // ker F G f = r}
private abbrev valid (r : Setoid X) := ∀ ⦃x y⦄, F.Adj x y → ¬r.r x y
private abbrev collapsed (r : Setoid X) := F.map (Quotient.mk r)

private lemma same {r : Setoid X} (f : fiber F G r) (x y : X) : r.r x y ↔ f.val x = f.val y := by
  exact Setoid.ext_iff.mp f.property.symm x y

private def descend (r : Setoid X) (f : fiber F G r) : Copy (collapsed F r) G := by
  let g : Quotient r → V := Quotient.lift f.val (fun x y h => (same F G f x y).mp h)
  refine ⟨⟨g, ?_⟩, ?_⟩
  · rintro _ _ ⟨_, x, y, adj, rfl, rfl⟩; exact f.val.map_adj adj
  · intro a b; induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
        exact fun eq => Quotient.sound ((same F G f x y).mpr eq)

private def liftCopy (r : Setoid X) (ok : valid F r) (f : Copy (collapsed F r) G) :
    fiber F G r := by
  let h : F →g G := ⟨fun x => f (Quotient.mk r x), fun {x y} adj => f.toHom.map_adj
    (F.map_adj_apply' adj (fun eq => ok adj (Quotient.exact eq)))⟩
  refine ⟨h, Setoid.ext (fun {x y} => ?_)⟩
  exact ⟨fun eq => Quotient.exact (f.injective eq), fun rel => congrArg f (Quotient.sound rel)⟩

private def quotientEquiv (r : Setoid X) (ok : valid F r) :
    fiber F G r ≃ Copy (collapsed F r) G where
  toFun := descend F G r
  invFun := liftCopy F G r ok
  left_inv _ := by apply Subtype.ext; ext; rfl
  right_inv f := by apply Copy.ext; intro q; induction q using Quotient.inductionOn; rfl

private def discreteEquiv : fiber F G ⊥ ≃ Copy F G where
  toFun f := ⟨f.val, Setoid.ker_eq_bot_iff.mp f.property⟩
  invFun f := ⟨f.toHom, Setoid.ker_eq_bot_iff.mpr f.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma noFiber (r : Setoid X) (bad : ¬valid F r) : IsEmpty (fiber F G r) :=
  ⟨fun f => bad (fun {x y} adj rel => (f.val.map_adj adj).ne ((same F G f x y).mp rel))⟩

private lemma finite_setoids [Finite X] : Finite (Setoid X) :=
  Finite.of_injective (fun s : Setoid X => s.r) (fun _ _ h =>
    Setoid.ext (fun {x y} => Iff.of_eq (congrFun (congrFun h x) y)))

private lemma smaller [Fintype X] (r : Setoid X) [Fintype (Quotient r)] (ne : r ≠ ⊥) :
    Fintype.card (Quotient r) < Fintype.card X := by
  apply Fintype.card_lt_of_surjective_not_injective (Quotient.mk r) Quotient.mk_surjective
  intro inj
  exact ne ((Setoid.ker_mk_eq r).symm.trans (Setoid.ker_eq_bot_iff.mpr inj))

open Classical in
private lemma partition_count [Finite X] [Finite V] [Fintype (Setoid X)] :
    Nat.card (F →g G) = Nat.card (Copy F G) +
      ∑ r ∈ (univ : Finset (Setoid X)).filter (· ≠ ⊥), Nat.card (fiber F G r) := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (ker F G)), Nat.card_sigma, filter_ne',
    ← sum_erase_add _ _ (mem_univ (⊥ : Setoid X)), Nat.card_congr (discreteEquiv F G), add_comm]

private lemma relabel {k : ℕ} (F' : SimpleGraph (Fin k)) (e : F ≃g F') :
    Nat.card (F →g G) = Nat.card (F' →g G) := Nat.card_congr (e.homCongr Iso.refl)

universe u
private lemma recover [Finite V] [Finite W] {N : ℕ}
    (h : ∀ k ≤ N, ∀ T : SimpleGraph (Fin k), Nat.card (T →g G) = Nat.card (T →g H))
    (n : ℕ) : ∀ (X : Type u) [Fintype X] (F : SimpleGraph X), Fintype.card X = n → n ≤ N →
      Nat.card (Copy F G) = Nat.card (Copy F H) := by
  classical
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro X fx F size bound
  let : Finite (Setoid X) := finite_setoids
  let := Fintype.ofFinite (Setoid X)
  let e := Fintype.equivFin X
  have homEq : Nat.card (F →g G) = Nat.card (F →g H) :=
    (relabel F G _ (Iso.map e F)).trans
      ((h _ (size.trans_le bound) _).trans (relabel F H _ (Iso.map e F)).symm)
  -- The diagonal kernel is the only one whose quotient need not have smaller order.
  have lower {r : Setoid X} (ne : r ≠ ⊥) : Nat.card (fiber F G r) = Nat.card (fiber F H r) := by
    by_cases ok : valid F r
    · rw [Nat.card_congr (quotientEquiv F G r ok), Nat.card_congr (quotientEquiv F H r ok)]
      have lt := smaller r ne
      exact ih _ (lt.trans_eq size) _ _ rfl ((lt.trans_eq size).le.trans bound)
    · let := noFiber F G r ok; let := noFiber F H r ok; simp
  have sums := sum_congr (s₁ := (univ : Finset (Setoid X)).filter (· ≠ ⊥)) rfl
    (fun r hr => lower (mem_filter.mp hr).2)
  rw [partition_count F G, partition_count F H, sums] at homEq; omega

open Classical in
/-- **Counting homomorphisms by their quotient source.** For two finite simple graphs, group
the maps from $F$ to $G$ by their partition of $V(F)$ into equal-image classes. Partitions
that identify adjacent vertices contribute zero. Every other partition contributes the
number of labelled copies of its quotient in $G$, with no division by automorphisms.

Source: R. Curticapean, H. Dell and D. Marx, *Homomorphisms Are a Good Basis for Counting
Small Subgraphs*, [§3, pp. 12–13, Definition 3.2 and the partition sum before (14)](https://arxiv.org/pdf/1705.01595#page=13),
for counting by the equal-image partition and omitting quotients with loops. -/
public theorem card_hom_eq_sum_quotient_copies [Finite X] [Finite V] : Nat.card (F →g G) =
    ∑ᶠ r : Setoid X, if ∀ ⦃x y⦄, F.Adj x y → ¬r.r x y then Nat.card (Copy (F.map (Quotient.mk r)) G)
      else 0 := by
  classical
  let : Finite (Setoid X) := finite_setoids
  let := Fintype.ofFinite (Setoid X)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (ker F G)), Nat.card_sigma, finsum_eq_sum_of_fintype]
  apply sum_congr rfl; intro r _; split_ifs with h
  · exact Nat.card_congr (quotientEquiv F G r h)
  · let := noFiber F G r h; simp

/-- **Bounded homomorphism profiles recover labelled copy counts.** Suppose that two finite
simple graphs receive equally many homomorphisms from every simple graph of order at most
$N$. Then every such source has equally many injective homomorphisms into the two graphs.

Source: A. Dawar, T. Jakl and L. Reggio, *Lovász-Type Theorems and Game Comonads*,
[§3.2, p. 9, before Definition 10](https://arxiv.org/pdf/2105.03274#page=9), for recovering
injective counts from unrestricted counts. The bounded version is not stated there and is
proved here. -/
public theorem labelledCopyCount_eq_of_hom_counts [Fintype X] [Fintype V] [Fintype W] {N : ℕ}
    (h : ∀ k ≤ N, ∀ T : SimpleGraph (Fin k), Nat.card (T →g G) = Nat.card (T →g H))
    (bound : Nat.card X ≤ N) : G.labelledCopyCount F = H.labelledCopyCount F := by
  classical
  rw [Nat.card_eq_fintype_card] at bound
  simpa only [labelledCopyCount, Nat.card_eq_fintype_card] using recover G H h _ X F rfl bound

private lemma iso_of_copies [Finite V] [Finite W] (f : Copy G H) (g : Copy H G) :
    Nonempty (G ≃g H) := by
  classical
  let := Fintype.ofFinite V; let := Fintype.ofFinite W
  have counts := (Fintype.card_le_of_embedding f.toEmbedding).antisymm
    (Fintype.card_le_of_embedding g.toEmbedding)
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, counts⟩)
  have le : G.map e ≤ H := by rintro _ _ ⟨_, x, y, adj, rfl, rfl⟩; exact f.toHom.map_adj adj
  -- A bijective adjacency-preserving map need not reflect edges. The reverse copy
  -- supplies precisely the edge-count inequality required for reflection.
  have edges : H.edgeFinset.card ≤ G.edgeFinset.card := by
    simpa only [edgeFinset_card] using Fintype.card_le_of_embedding g.mapEdgeSet
  have iso := Iso.map e G
  have eq : G.map e = H := edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono le)
    (edges.trans_eq iso.card_edgeFinset_eq))
  exact ⟨eq ▸ iso⟩

private def pieces : (F →g G) ≃ (∀ c : F.ConnectedComponent, c.toSimpleGraph →g G) where
  toFun f c := f.comp c.toSimpleGraph_hom
  invFun := F.homOfConnectedComponents
  left_inv _ := rfl
  right_inv g := by
    funext c; ext x; obtain ⟨x, hx⟩ := x; change F.connectedComponentMk x = c at hx; subst c; rfl

private lemma all_of_connected {N : ℕ}
    (h : ∀ k ≤ N, ∀ T : SimpleGraph (Fin k), T.Connected → Nat.card (T →g G) = Nat.card (T →g H))
    (k : ℕ) (bound : k ≤ N) (T : SimpleGraph (Fin k)) : Nat.card (T →g G) = Nat.card (T →g H) := by
  classical
  let := Fintype.ofFinite T.ConnectedComponent
  rw [Nat.card_congr (pieces T G), Nat.card_congr (pieces T H), Nat.card_pi, Nat.card_pi]
  apply prod_congr rfl; intro c _
  let := Fintype.ofFinite c
  let e := Fintype.equivFin c
  let J := c.toSimpleGraph; let iso := Iso.map e J
  have le := Fintype.card_le_of_injective (fun v : c => (v.val : Fin k)) Subtype.val_injective
  have small : Fintype.card c ≤ N := le.trans (by simpa using bound)
  have test := h _ small _ (iso.connected_iff.mp c.connected_toSimpleGraph)
  exact (relabel J G _ iso).trans (test.trans (relabel J H _ iso).symm)

private lemma iso_of_connected_tests_le [Finite V] [Finite W] {N : ℕ}
    (v : Nat.card V ≤ N) (w : Nat.card W ≤ N)
    (h : ∀ k ≤ N, ∀ T : SimpleGraph (Fin k), T.Connected → Nat.card (T →g G) = Nat.card (T →g H)) :
    Nonempty (G ≃g H) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have all := all_of_connected G H h
  have a := labelledCopyCount_eq_of_hom_counts G G H all v
  have b := labelledCopyCount_eq_of_hom_counts H G H all w
  have f : G ⊑ H := labelledCopyCount_pos.mp (a ▸ labelledCopyCount_pos.mpr (IsContained.refl G))
  have g : H ⊑ G := labelledCopyCount_pos.mp
    (b.symm ▸ labelledCopyCount_pos.mpr (IsContained.refl H))
  exact iso_of_copies G H f.some g.some

private def pointEval : ((⊥ : SimpleGraph (Fin 1)) →g G) ≃ V where
  toFun f := f 0
  invFun v := ⟨fun _ ↦ v, fun h ↦ h.elim⟩
  left_inv f := by ext i; exact congrArg f (Subsingleton.elim 0 i)
  right_inv _ := rfl

/-- **Connected tests up to the smaller target order, with the singleton included.**
Let $G,H$ be finite simple graphs of orders $g,h$. They are isomorphic if and only if every
connected simple graph on at most $\max(1,\min(g,h))$ vertices has equally many homomorphisms
to $G$ and to $H$. Neither target is required to be nonempty.

Sources:
- Y. Chen, J. Flum, M. Liu and Z. Xun, *On Algorithms Based on Finitely Many Homomorphism
  Counts*, [§2, Theorem 2.2 and (1)–(2), p. 4](https://arxiv.org/pdf/2111.13269v2#page=4),
  for bounded recognition using all sources up to the smaller nonempty target order, the
  one-vertex count, and multiplication over disjoint unions.
- L. Mančinska and D. E. Roberson, *Quantum isomorphism is equivalent to equality of homomorphism
  counts from planar graphs*, [proof of Lemma 7.10, p. 43](https://arxiv.org/pdf/1910.06958v2#page=43),
  for the component product in the planar setting. The connected criterion here combines the
  bounded theorem with the component product and allows empty targets. -/
public theorem iso_iff_connected_hom_counts_min [Finite V] [Finite W] : Nonempty (G ≃g H) ↔
    ∀ k ≤ max 1 (min (Nat.card V) (Nat.card W)), ∀ T : SimpleGraph (Fin k), T.Connected →
      Nat.card (T →g G) = Nat.card (T →g H) := by
  constructor
  · rintro ⟨e⟩ k _ T _; exact Nat.card_congr ((Iso.refl : T ≃g T).homCongr e)
  · intro h
    have c : (⊥ : SimpleGraph (Fin 1)).Connected := by
      rw [Subsingleton.elim (⊥ : SimpleGraph (Fin 1)) ⊤]; exact connected_top
    have point := h 1 (le_max_left ..) ⊥ c
    rw [Nat.card_congr (pointEval G), Nat.card_congr (pointEval H)] at point
    exact iso_of_connected_tests_le G H (by simp [point]) (by simp [point]) h

/-- **Connected tests up to the larger target order suffice.** Two finite simple graphs are
isomorphic if and only if every connected simple graph on at most the larger of their two
orders has equally many homomorphisms into them. This includes the case of two empty targets.

Sources:
- Y. Chen, J. Flum, M. Liu and Z. Xun, *On Algorithms Based on Finitely Many Homomorphism
  Counts*, [§2, Theorem 2.2 and (1)–(2), p. 4](https://arxiv.org/pdf/2111.13269v2#page=4),
  for bounded recognition using all sources up to the smaller nonempty target order, the
  one-vertex count, and multiplication over disjoint unions.
- L. Mančinska and D. E. Roberson, *Quantum isomorphism is equivalent to equality of homomorphism
  counts from planar graphs*, [proof of Lemma 7.10, p. 43](https://arxiv.org/pdf/1910.06958v2#page=43),
  for the component product in the planar setting. The connected criterion here combines the
  bounded theorem with the component product and allows empty targets. -/
public theorem iso_iff_connected_hom_counts [Finite V] [Finite W] : Nonempty (G ≃g H) ↔
    ∀ k ≤ max (Nat.card V) (Nat.card W), ∀ T : SimpleGraph (Fin k), T.Connected →
      Nat.card (T →g G) = Nat.card (T →g H) := by
  constructor
  · rintro ⟨e⟩ _ _ T _; exact Nat.card_congr ((Iso.refl : T ≃g T).homCongr e)
  · intro h
    by_cases pos : 1 ≤ max (Nat.card V) (Nat.card W)
    · exact (iso_iff_connected_hom_counts_min G H).mpr fun k hk ↦
        h k (hk.trans (max_le pos ((min_le_left ..).trans (le_max_left ..))))
    · exact iso_of_connected_tests_le G H (le_max_left ..) (le_max_right ..) h

/-- **Lovász's homomorphism-count isomorphism theorem.** Two finite simple graphs are
isomorphic if and only if every finite simple graph has the same number of homomorphisms to
the two targets. Test graphs are labelled by an initial segment of the natural numbers.

Source: A. Dawar, T. Jakl and L. Reggio, *Lovász-Type Theorems and Game Comonads*,
[§1, p. 1](https://arxiv.org/pdf/2105.03274#page=1), for Lovász's 1967 theorem, stated there
for finite graphs and more generally for finite relational structures. -/
public theorem iso_iff_hom_counts [Finite V] [Finite W] : Nonempty (G ≃g H) ↔
    ∀ k : ℕ, ∀ T : SimpleGraph (Fin k), Nat.card (T →g G) = Nat.card (T →g H) := by
  classical
  refine ⟨fun ⟨e⟩ _ T => Nat.card_congr ((Iso.refl : T ≃g T).homCongr e), fun h => ?_⟩
  exact (iso_iff_connected_hom_counts G H).mpr fun k _ T _ => h k T

private def padEquiv (j : ℕ) :
    ((F ⊕g (⊥ : SimpleGraph (Fin j))) →g G) ≃ (F →g G) × (Fin j → V) where
  toFun h := ⟨h.comp Embedding.sumInl.toHom, fun x => h (.inr x)⟩
  invFun p := ⟨Sum.elim p.1 p.2, by
    rintro (x | x) (y | y) h
    · exact p.1.map_adj h
    · simp at h
    · simp at h
    · exact False.elim h⟩
  left_inv f := by ext (x | x) <;> rfl
  right_inv _ := rfl

private lemma pad_count (j : ℕ) :
    Nat.card ((F ⊕g (⊥ : SimpleGraph (Fin j))) →g G) = Nat.card (F →g G) * Nat.card V ^ j := by
  rw [Nat.card_congr (padEquiv F G j), Nat.card_prod, Nat.card_fun, Nat.card_fin]

/-- **Tests of exactly the common target order suffice.** Two finite simple graphs on $n$
vertices each are isomorphic exactly when their homomorphism counts agree for every simple
source on exactly $n$ vertices. The sources in this version need not be connected.

Source: Y. Chen, J. Flum, M. Liu and Z. Xun, *On Algorithms Based on Finitely Many Homomorphism
Counts*, [§2, Theorem 2.2 and (1)–(2), p. 4](https://arxiv.org/pdf/2111.13269v2#page=4), for
bounded recognition of nonempty targets, the singleton count and the disjoint-union product.
The statement for sources of exactly the common order, including order zero, is a corollary
obtained here. -/
public theorem iso_iff_hom_counts_at_order [Finite V] [Finite W] {n : ℕ}
    (v : Nat.card V = n) (w : Nat.card W = n) : Nonempty (G ≃g H) ↔
      ∀ T : SimpleGraph (Fin n), Nat.card (T →g G) = Nat.card (T →g H) := by
  classical
  refine ⟨fun ⟨e⟩ T => Nat.card_congr ((Iso.refl : T ≃g T).homCongr e), fun tests => ?_⟩
  apply (iso_iff_connected_hom_counts G H).mpr; rw [v, w, max_self]
  intro k le T _
  let P := T ⊕g (⊥ : SimpleGraph (Fin (n - k)))
  let e : (Fin k ⊕ Fin (n - k)) ≃ Fin n := Fintype.equivFinOfCardEq (by simp; omega)
  have eq := (relabel P G _ (Iso.map e P)).trans
    ((tests _).trans (relabel P H _ (Iso.map e P)).symm)
  dsimp only [P] at eq
  rw [pad_count, pad_count, v, w] at eq
  have pos : 0 < n ^ (n - k) := by rcases Nat.eq_zero_or_pos n with rfl | h <;> simp [*]
  exact Nat.eq_of_mul_eq_mul_right pos eq

end SimpleGraph
