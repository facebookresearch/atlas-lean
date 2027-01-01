/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Ramsey
import MathlibExt.Combinatorics.SimpleGraph.CutRank

/-!
# Vertex-minor-closed classes of graphs are chi-bounded

For every class of finite graphs that is closed under vertex-minors and is not the class of all
finite graphs, there is a function `f` such that every graph of the class whose cliques have at
most `k` vertices is `f k`-colourable. The arguments below are derived here.

## Main declarations

* `IsLocalComplStep`, `LocallyEquivalent`, `IsVertexMinor`: local complementation, local
  equivalence and vertex-minors.
* `IsVertexMinorClosed`, `IsProperGraphClass`, `IsChiBounded`: the properties of classes of graphs.
* `vertex_minor_chi_bounded_holds`: every proper vertex-minor-closed class is chi-bounded.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.AreVertexMinorClosedClassesChiBoundedWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OPG-36939`), CC BY 4.0 (Open Problem Garden: Are vertex minor closed classes
chi-bounded?). -/

/-- Single local-complementation step at some vertex `v`: edges incident to `v`
are unchanged, while edges among distinct neighbours of `v` are toggled
(OPG-36939). -/
def IsLocalComplStep {V : Type*} (G G' : SimpleGraph V) : Prop :=
  ∃ v : V, ∀ u w : V, G'.Adj u w ↔
    (u ≠ w ∧
      ((u ≠ v ∧ w ≠ v ∧ G.Adj u v ∧ G.Adj w v ∧ ¬ G.Adj u w) ∨
        (G.Adj u w ∧ ¬ (u ≠ v ∧ w ≠ v ∧ G.Adj u v ∧ G.Adj w v))))

/-- Local equivalence: reflexive-transitive closure of single
local-complementation steps (OPG-36939). -/
def LocallyEquivalent {V : Type*} (G G' : SimpleGraph V) : Prop :=
  Relation.ReflTransGen IsLocalComplStep G G'

/-- Vertex minor: `H` is isomorphic to an induced subgraph of some graph locally
equivalent to `G` (local complementations plus vertex deletions, up to the
injective embedding `f`). `H` and `G` may have different (finite) vertex types
(OPG-36939). -/
def IsVertexMinor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ G' : SimpleGraph V, LocallyEquivalent G G' ∧ ∃ f : W → V,
    Function.Injective f ∧ ∀ u v : W, H.Adj u v ↔ G'.Adj (f u) (f v)

/-- A class of (finite) graphs is vertex-minor closed if it contains every vertex minor
of each of its members (OPG-36939). -/
def IsVertexMinorClosed
    (C : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop) : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V), C G → ∀ (H : SimpleGraph W), IsVertexMinor H G → C H

/-- A class of (finite) graphs is proper if some (finite) graph lies outside it
(OPG-36939). -/
def IsProperGraphClass
    (C : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop) : Prop :=
  ∃ (V : Type) (hF : Fintype V) (hD : DecidableEq V) (G : SimpleGraph V),
    ¬ @C V hF hD G

/-- A class of (finite) graphs is chi-bounded if some function `f` bounds the chromatic
number by `f` of the clique-number bound: whenever every clique (finset of
pairwise-adjacent vertices) of `G` has at most `k` vertices, `G` admits a
colouring with `f k` colours (OPG-36939). -/
def IsChiBounded
    (C : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop) : Prop :=
  ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    C G → ∀ k : ℕ,
    (∀ s : Finset V, (∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) → s.card ≤ k) →
    ∃ c : V → Fin (f k), ∀ u v : V, G.Adj u v → c u ≠ c v

/-- OPG-36939: is every proper vertex-minor closed class of graphs
chi-bounded? -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def vertex_minor_chi_bounded : Prop :=
  ∀ (C : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop),
    IsVertexMinorClosed C → IsProperGraphClass C →
    IsChiBounded C

variable {V : Type*}

/-! ### Local complementation along an induced path -/

open scoped Classical in
/-- The adjacency matrix of `G` over the two-element field. -/
private noncomputable def ad (G : SimpleGraph V) (u v : V) : ZMod 2 := if G.Adj u v then 1 else 0

private theorem ad_eq_one {G : SimpleGraph V} {u v : V} : ad G u v = 1 ↔ G.Adj u v := by
  simp [ad]

private theorem ad_eq_zero {G : SimpleGraph V} {u v : V} : ad G u v = 0 ↔ ¬ G.Adj u v := by
  simp [ad]

private theorem ad_congr {G : SimpleGraph V} {u v x y : V} (h : G.Adj u v ↔ G.Adj x y) :
    ad G u v = ad G x y := by
  by_cases h' : G.Adj x y
  · rw [ad_eq_one.2 h', ad_eq_one.2 (h.2 h')]
  · rw [ad_eq_zero.2 h', ad_eq_zero.2 (mt h.1 h')]

private theorem ad_comm (G : SimpleGraph V) (u v : V) : ad G u v = ad G v u :=
  ad_congr (G.adj_comm u v)

private theorem ad_localComplement (G : SimpleGraph V) (a : V) {u w : V} (h : u ≠ w) :
    ad (G.localComplement a) u w = ad G u w + ad G u a * ad G w a := by
  have key : (G.localComplement a).Adj u w ↔ (G.Adj u w ↔ ¬ (G.Adj u a ∧ G.Adj w a)) := by
    rw [SimpleGraph.localComplement_adj, G.adj_comm a u, G.adj_comm a w, and_iff_right h]
  by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj u a <;> by_cases h3 : G.Adj w a <;>
    simp [ad, key, h1, h2, h3, CharTwo.add_self_eq_zero]

private theorem isLocalComplStep_localComplement (G : SimpleGraph V) (a : V) :
    IsLocalComplStep G (G.localComplement a) := by
  refine ⟨a, fun u w => ?_⟩
  have h1 : G.Adj u a → u ≠ a := fun h => h.ne
  have h2 : G.Adj w a → w ≠ a := fun h => h.ne
  rw [SimpleGraph.localComplement_adj, G.adj_comm a u, G.adj_comm a w]
  tauto

/-- Local complementations at the members of a list, in order. -/
private def complementAlong (G : SimpleGraph V) (L : List V) : SimpleGraph V :=
  L.foldl SimpleGraph.localComplement G

private theorem locallyEquivalent_complementAlong : ∀ (L : List V) (G : SimpleGraph V),
    LocallyEquivalent G (complementAlong G L)
  | [], _ => Relation.ReflTransGen.refl
  | a :: L, G => Relation.ReflTransGen.head (isLocalComplStep_localComplement G a)
      (locallyEquivalent_complementAlong L (G.localComplement a))

/-- The list has no repetition and two of its members are adjacent in `G` exactly when they are
consecutive. -/
private def IsInducedPath (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: L => G.Adj b a ∧ (∀ c ∈ L, ¬ G.Adj c a) ∧ a ∉ b :: L ∧ IsInducedPath G (b :: L)

private theorem IsInducedPath.tail {G : SimpleGraph V} {a : V} {L : List V}
    (h : IsInducedPath G (a :: L)) : IsInducedPath G L := by
  cases L with
  | nil => trivial
  | cons b L => exact h.2.2.2

private theorem IsInducedPath.of_append {G : SimpleGraph V} : ∀ {L₁ L₂ : List V},
    IsInducedPath G (L₁ ++ L₂) → IsInducedPath G L₁
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: L, L₂, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, fun c hc => h2 c (List.mem_append_left _ hc),
      fun h => h3 (List.mem_append_left L₂ h),
      IsInducedPath.of_append (L₁ := b :: L) (L₂ := L₂) h4⟩

private theorem IsInducedPath.congr {G H : SimpleGraph V} : ∀ {L : List V},
    (∀ b ∈ L, ∀ c ∈ L, b ≠ c → (H.Adj b c ↔ G.Adj b c)) → IsInducedPath G L → IsInducedPath H L
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: L, hGH, ⟨h1, h2, h3, h4⟩ =>
    ⟨(hGH b (by simp) a (by simp) h1.ne).2 h1,
      fun c hc hca => h2 c hc ((hGH c (by simp [hc]) a (by simp) hca.ne).1 hca), h3,
      IsInducedPath.congr (fun x hx y hy => hGH x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy)) h4⟩

private theorem IsInducedPath.localComplement {G : SimpleGraph V} {a : V} {L : List V}
    (h : IsInducedPath G (a :: L)) : IsInducedPath (G.localComplement a) L := by
  refine IsInducedPath.congr (fun b hb c hc hbc => ?_) h.tail
  suffices ad G b a * ad G c a = 0 by
    rw [← ad_eq_one, ← ad_eq_one, ad_localComplement G a hbc, this, add_zero]
  cases L with
  | nil => simp at hb
  | cons d L =>
    obtain ⟨-, h2, -, -⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd rfl hbc
      · rw [ad_eq_zero.2 (h2 c hc), mul_zero]
    · rw [ad_eq_zero.2 (h2 b hb), zero_mul]

/-- The sum of the products of the partial sums of two sequences, shifted by `x` and `y`. -/
private def pathSum (x y : ZMod 2) : List (ZMod 2 × ZMod 2) → ZMod 2
  | [] => 0
  | p :: L => (x + p.1) * (y + p.2) + pathSum (x + p.1) (y + p.2) L

/-- Adjacency outside an induced path after local complementation along the path. -/
private theorem ad_complementAlong : ∀ (L : List V) (G : SimpleGraph V), IsInducedPath G L →
    ∀ {u v : V}, u ≠ v → u ∉ L → v ∉ L →
    ad (complementAlong G L) u v = ad G u v + pathSum 0 0 (L.map fun a => (ad G u a, ad G v a))
  | [], G, _, u, v, _, _, _ => by simp [complementAlong, pathSum]
  | [a], G, _, u, v, huv, _, _ => by simp [complementAlong, pathSum, ad_localComplement G a huv]
  | a :: b :: L, G, h, u, v, huv, hu, hv => by
    have ih := ad_complementAlong (b :: L) (G.localComplement a) h.localComplement huv
      (fun h => hu (List.mem_cons_of_mem _ h)) (fun h => hv (List.mem_cons_of_mem _ h))
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hb : ∀ w : V, w ∉ a :: b :: L →
        ad (G.localComplement a) w b = ad G w a + ad G w b := by
      intro w hw
      rw [ad_localComplement G a (by rintro rfl; simp at hw), ad_eq_one.2 h1, mul_one, add_comm]
    have hc : ∀ w : V, w ∉ a :: b :: L → ∀ c ∈ L,
        ad (G.localComplement a) w c = ad G w c := by
      intro w hw c hc
      rw [ad_localComplement G a (by rintro rfl; simp [hc] at hw), ad_eq_zero.2 (h2 c hc),
        mul_zero, add_zero]
    have hmap : L.map (fun c => (ad (G.localComplement a) u c, ad (G.localComplement a) v c)) =
        L.map (fun c => (ad G u c, ad G v c)) :=
      List.map_congr_left fun c hcL => by rw [hc u hu c hcL, hc v hv c hcL]
    change ad (complementAlong (G.localComplement a) (b :: L)) u v = _
    rw [ih]
    simp only [List.map_cons, pathSum, hmap, hb u hu, hb v hv, ad_localComplement G a huv, zero_add]
    ring

private theorem pathSum_append_two (L : List (ZMod 2 × ZMod 2)) (b c : ZMod 2 × ZMod 2) :
    ∀ x y : ZMod 2, pathSum x y (L ++ [b, c]) = pathSum x y L +
      ((x + (L.map Prod.fst).sum + b.1) * (y + (L.map Prod.snd).sum + b.2) +
        (x + (L.map Prod.fst).sum + b.1 + c.1) * (y + (L.map Prod.snd).sum + b.2 + c.2)) := by
  induction L with
  | nil => intro x y; simp [pathSum]
  | cons a L ih =>
    intro x y
    simp only [List.cons_append, pathSum, ih, List.map_cons, List.sum_cons]
    ring

private theorem pathSum_eq_zero : ∀ (L : List (ZMod 2 × ZMod 2)) (y : ZMod 2),
    (∀ p ∈ L, p.1 = 0) → pathSum 0 y L = 0
  | [], _, _ => rfl
  | p :: L, y, h => by
    have h1 : p.1 = 0 := h p (by simp)
    simp only [pathSum, h1, add_zero, zero_mul, zero_add]
    exact pathSum_eq_zero L _ fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem pathSum_pair (f g : ZMod 2 × ZMod 2) :
    pathSum 0 0 [f, g] + pathSum 0 0 [g] = f.1 * g.2 + g.1 * f.2 := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨g1, g2⟩ := g
  simp only [pathSum]
  revert f1 f2 g1 g2
  decide

/-- Four subpaths of a path determine the symmetrised product of its end vectors. -/
private theorem pathSum_four (f b g : ZMod 2 × ZMod 2) (L : List (ZMod 2 × ZMod 2)) :
    pathSum 0 0 (f :: (L ++ [b, g])) + pathSum 0 0 (f :: L) + pathSum 0 0 (L ++ [b, g]) +
      pathSum 0 0 L = f.1 * g.2 + g.1 * f.2 := by
  have h := pathSum_append_two (f :: L) b g 0 0
  rw [List.cons_append] at h
  rw [h, pathSum_append_two L b g 0 0]
  simp only [List.map_cons, List.sum_cons]
  generalize pathSum 0 0 (f :: L) = A
  generalize pathSum 0 0 L = B
  generalize (L.map Prod.fst).sum = S
  generalize (L.map Prod.snd).sum = T
  obtain ⟨f1, f2⟩ := f
  obtain ⟨b1, b2⟩ := b
  obtain ⟨g1, g2⟩ := g
  have two : (2 : ZMod 2) = 0 := by decide
  linear_combination (A + B + (S + b1) * (T + b2) + (f1 + S + b1) * (f2 + T + b2) +
    S * g2 + b1 * g2 + T * g1 + b2 * g1 + g1 * g2) * two

/-! ### Sets of symmetric matrices over the two-element field -/

/-- In an increasing sequence of subsets of a finite type `X`, two consecutive members agree at some
index at most the cardinality of `X`. -/
private theorem exists_succ_eq {X : Type*} [Finite X] (S : ℕ → Set X)
    (hS : ∀ j, S j ⊆ S (j + 1)) : ∃ j ≤ Nat.card X, S (j + 1) = S j := by
  by_contra hcon
  push Not at hcon
  have key : ∀ j, j ≤ Nat.card X + 1 → j ≤ (S j).ncard := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : S j ⊂ S (j + 1) := lt_of_le_of_ne (hS j) fun h => hcon j (by omega) h.symm
      have h3 := Set.ncard_lt_ncard h2 (Set.toFinite _)
      omega
  have h1 := key (Nat.card X + 1) le_rfl
  have h2 := Set.ncard_le_ncard (Set.subset_univ (S (Nat.card X + 1))) (Set.toFinite _)
  rw [Set.ncard_univ] at h2
  omega

private theorem sum_mem_of_add_mem {ι M : Type*} [AddCommMonoid M] {U : Set M} (h0 : 0 ∈ U)
    (hadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (s : Finset ι) {f : ι → M} (hf : ∀ i ∈ s, f i ∈ U) :
    ∑ i ∈ s, f i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hadd _ (hf a (by simp)) _ (ih fun i hi => hf i (by simp [hi]))

/-- A set of vectors that contains zero, is closed under addition and contains a unitriangular
family contains every vector. -/
private theorem mem_of_triangular {n : ℕ} {U : Set (Fin n → ZMod 2)} (h0 : 0 ∈ U)
    (hadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (u : Fin n → Fin n → ZMod 2)
    (hu : ∀ j, u j ∈ U) (h1 : ∀ j, u j j = 1) (h2 : ∀ j j', j < j' → u j j' = 0)
    (x : Fin n → ZMod 2) : x ∈ U := by
  have hsingle : ∀ (j : Fin n) (z : ZMod 2), Pi.single j 1 ∈ U → Pi.single j z ∈ U := by
    intro j z hj
    obtain rfl | rfl : z = 0 ∨ z = 1 := by revert z; decide
    · rwa [Pi.single_zero]
    · exact hj
  have hbasis : ∀ j : Fin n, Pi.single j (1 : ZMod 2) ∈ U := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      have e : Pi.single j (1 : ZMod 2) = u j + ∑ i ∈ Finset.univ.erase j, Pi.single i (u j i) := by
        have e1 := Finset.add_sum_erase Finset.univ
          (fun i => (Pi.single i (u j i) : Fin n → ZMod 2)) (Finset.mem_univ j)
        rw [Finset.univ_sum_single, h1] at e1
        have e2 : ∀ a b c : Fin n → ZMod 2, a + b = c → a = c + b := by
          rintro a b _ rfl
          ext l
          simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        exact e2 _ _ _ e1
      rw [e]
      refine hadd _ (hu j) _ (sum_mem_of_add_mem h0 hadd _ fun i hi => ?_)
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
      · exact hsingle i _ (ih i h)
      · rwa [h2 j i h, Pi.single_zero]
  rw [← Finset.univ_sum_single x]
  exact sum_mem_of_add_mem h0 hadd _ fun i _ => hsingle i _ (hbasis i)

/-- The symmetrised product of two vectors. -/
private def sym {n : ℕ} (x y : Fin n → ZMod 2) : Fin n → Fin n → ZMod 2 :=
  fun i j => x i * y j + y i * x j

private theorem sym_comm {n : ℕ} (x y : Fin n → ZMod 2) : sym x y = sym y x := by
  ext i j
  exact add_comm _ _

/-- An additively closed set of matrices that contains the diagonal matrices and the symmetrised
products of a unitriangular family contains every symmetric matrix. -/
private theorem symmetric_mem_of_triangular {n : ℕ} {L : Set (Fin n → Fin n → ZMod 2)}
    (hadd : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L)
    (hdiag : ∀ D : Fin n → Fin n → ZMod 2, (∀ i j, i ≠ j → D i j = 0) → D ∈ L)
    (u : Fin n → Fin n → ZMod 2) (hu : ∀ j j', sym (u j) (u j') ∈ L)
    (h1 : ∀ j, u j j = 1) (h2 : ∀ j j', j < j' → u j j' = 0)
    {D : Fin n → Fin n → ZMod 2} (hD : ∀ i j, D i j = D j i) : D ∈ L := by
  have h0 : (0 : Fin n → Fin n → ZMod 2) ∈ L := hdiag 0 fun _ _ _ => rfl
  -- the vectors whose products with a fixed vector belong to `L` form an additively closed set
  have key : ∀ x : Fin n → ZMod 2, (∀ j, sym x (u j) ∈ L) → ∀ y, sym x y ∈ L := by
    intro x hx
    refine mem_of_triangular (U := {y | sym x y ∈ L}) ?_ (fun y hy z hz => ?_) u hx h1 h2
    · have e : sym x 0 = 0 := by ext; simp [sym]
      change sym x 0 ∈ L
      exact e ▸ h0
    · have e : sym x (y + z) = sym x y + sym x z := by
        ext; simp only [sym, Pi.add_apply]; ring
      change sym x (y + z) ∈ L
      exact e ▸ hadd _ hy _ hz
  have hsym : ∀ x y : Fin n → ZMod 2, sym x y ∈ L := fun x =>
    key x fun j => sym_comm (u j) x ▸ key (u j) (hu j) x
  have e : D = (fun i j => if i = j then D i i else 0) +
      ∑ s, sym (Pi.single s 1) (fun t => if s < t then D s t else 0) := by
    ext i j
    have e1 : ∀ (g : Fin n → Fin n → ZMod 2) (i j : Fin n),
        ∑ s, (Pi.single s 1 : Fin n → ZMod 2) i * g s j = g i j := by
      intro g i j
      simp [Pi.single_apply]
    have e2 := e1 (fun s t => if s < t then D s t else 0)
    simp only [Pi.add_apply, Finset.sum_apply, sym, Finset.sum_add_distrib, e2,
      mul_comm (ite _ _ _)]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt, hD i j]
  rw [e]
  exact hadd _ (hdiag _ fun i j hij => by simp [hij]) _
    (sum_mem_of_add_mem h0 hadd _ fun s _ => hsym _ _)

/-- A set of matrices that contains a symmetric matrix and is stable under adding diagonal matrices
and the symmetrised products of a unitriangular family contains every symmetric matrix. -/
private theorem symmetric_mem_of_stable {n : ℕ} {S : Set (Fin n → Fin n → ZMod 2)}
    (hdiag : ∀ D ∈ S, ∀ M : Fin n → Fin n → ZMod 2, (∀ i j, i ≠ j → M i j = 0) → D + M ∈ S)
    (u : Fin n → Fin n → ZMod 2) (hu : ∀ j j', ∀ D ∈ S, D + sym (u j) (u j') ∈ S)
    (h1 : ∀ j, u j j = 1) (h2 : ∀ j j', j < j' → u j j' = 0) {D₀ D : Fin n → Fin n → ZMod 2}
    (h₀ : D₀ ∈ S) (hD₀ : ∀ i j, D₀ i j = D₀ j i) (hD : ∀ i j, D i j = D j i) : D ∈ S := by
  have h := symmetric_mem_of_triangular (L := {M | ∀ D ∈ S, D + M ∈ S})
    (fun x hx y hy D hD => add_assoc D x y ▸ hy _ (hx _ hD)) (fun M hM D hD => hdiag D hD M hM) u
    (fun j j' D hD => hu j j' D hD) h1 h2 (D := D₀ + D)
    (fun i j => by rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hD₀, hD]) D₀ h₀
  convert h using 1
  ext i j
  simp only [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-! ### Induced paths in connected sets -/

private theorem exists_adj_dist_eq {H : SimpleGraph V} {a b : V} {l : ℕ} (hr : H.Reachable a b)
    (hd : H.dist a b = l + 1) : ∃ a', H.Adj a a' ∧ H.Reachable a' b ∧ H.dist a' b = l := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => simp at hd
  | @cons _ a' _ h p =>
    refine ⟨a', h, p.reachable, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hp
    have h1 := SimpleGraph.dist_le p
    obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons h q)
    rw [SimpleGraph.Walk.length_cons] at h2
    omega

private theorem dist_le_dist_add_one {H : SimpleGraph V} {a a' b : V} (h : H.Adj a a')
    (hr : H.Reachable a' b) : H.dist a b ≤ H.dist a' b + 1 := by
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons h q)
  rwa [SimpleGraph.Walk.length_cons, hq] at h2

private theorem exists_isInducedPath_aux {H : SimpleGraph V} {b : V} : ∀ (l : ℕ) (a : V),
    H.Reachable a b → H.dist a b = l + 1 → ∃ L : List V, IsInducedPath H (a :: (L ++ [b])) ∧
      ∀ x ∈ L ++ [b], H.Reachable x b ∧ H.dist x b ≤ l
  | 0, a, hr, hd => by
    have h := SimpleGraph.dist_eq_one_iff_adj.1 hd
    refine ⟨[], ⟨h.symm, by simp, by simpa using h.ne, trivial⟩, fun x hx => ?_⟩
    rw [List.nil_append, List.mem_singleton] at hx
    subst hx
    exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
  | l + 1, a, hr, hd => by
    obtain ⟨a', h1, h2, h3⟩ := exists_adj_dist_eq hr hd
    obtain ⟨L, h4, h5⟩ := exists_isInducedPath_aux l a' h2 h3
    refine ⟨a' :: L, ⟨h1.symm, fun c hc hca => ?_, fun hmem => ?_, h4⟩, fun x hx => ?_⟩
    · have h6 := dist_le_dist_add_one hca.symm (h5 c hc).1
      have h7 := (h5 c hc).2
      omega
    · rcases List.mem_cons.1 hmem with h | h
      · exact h1.ne h
      · have h6 := (h5 a h).2
        omega
    · rw [List.cons_append] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h2, h3.le⟩
      · exact ⟨(h5 x hx).1, (h5 x hx).2.trans l.le_succ⟩

private theorem IsInducedPath.map {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (hadj : ∀ b c, H.Adj b c ↔ G.Adj (f b) (f c)) : ∀ {L : List W},
    IsInducedPath H L → IsInducedPath G (L.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: L, ⟨h1, h2, h3, h4⟩ => by
    refine ⟨(hadj _ _).1 h1, fun c hc h => ?_, fun h => ?_, h4.map hf hadj⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exact h2 d hd ((hadj _ _).2 h)
    · obtain ⟨d, hd, h5⟩ := (List.mem_map (l := b :: L)).1 h
      exact h3 (hf h5 ▸ hd)

/-- Two distinct vertices of a connected set are joined by an induced path inside the set. -/
private theorem exists_isInducedPath {G : SimpleGraph V} {A : Set V}
    (hA : (G.induce A).Preconnected) {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    ∃ L : List V, IsInducedPath G (a :: (L ++ [b])) ∧ ∀ x ∈ L, x ∈ A := by
  have hr := hA ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero fun h =>
    hab (congrArg Subtype.val (hr.dist_eq_zero_iff.1 h))
  obtain ⟨L, h1, -⟩ := exists_isInducedPath_aux l _ hr hl
  refine ⟨L.map Subtype.val, ?_, fun x hx => ?_⟩
  · simpa using h1.map (G := G) Subtype.val_injective fun _ _ => Iff.rfl
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.2

/-! ### Graphs with many rows contain all small graphs as vertex-minors -/

/-- Let `m` pairwise disjoint and pairwise nonadjacent connected sets avoid the `n` distinct
vertices `t j`, where `m` exceeds the number of `n × n` matrices over the two-element field, and
suppose that each of them has, for every `j`, a vertex adjacent to `t j` and to no later `t j'`.
Then every graph on `n` vertices is a vertex-minor of `G`. -/
private theorem isVertexMinor_of_rows {n m : ℕ} (G : SimpleGraph V) (t : Fin n → V)
    (A : Fin m → Set V) (hm : Nat.card (Fin n → Fin n → ZMod 2) < m)
    (ht : Function.Injective t) (hA : ∀ i, (G.induce (A i)).Preconnected)
    (hAA : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, ¬ G.Adj a b ∧ a ≠ b) (htA : ∀ i j, t j ∉ A i)
    (tri : ∀ i j, ∃ a ∈ A i, G.Adj a (t j) ∧ ∀ j', j < j' → ¬ G.Adj a (t j'))
    (F : SimpleGraph (Fin n)) : IsVertexMinor F G := by
  -- the graphs on the vertices `t j` obtained while the sets of index at least `j` are intact
  let S : ℕ → Set (Fin n → Fin n → ZMod 2) := fun j => {D | ∃ G' : SimpleGraph V,
    LocallyEquivalent G G' ∧ (∀ i i', i ≠ i' → ad G' (t i) (t i') = D i i') ∧
    ∀ k : Fin m, j ≤ k.val → ∀ a ∈ A k, ∀ b,
      ((∃ i, t i = b) ∨ ∃ k' : Fin m, j ≤ k'.val ∧ b ∈ A k') → a ≠ b → ad G' a b = ad G a b}
  have hmono : ∀ j, S j ⊆ S (j + 1) := by
    rintro j D ⟨G', h1, h2, h3⟩
    exact ⟨G', h1, h2, fun k hk a ha b hb => h3 k (by omega) a ha b
      (hb.imp_right fun ⟨k', hk', hb⟩ => ⟨k', by omega, hb⟩)⟩
  obtain ⟨j, hj, hS⟩ := exists_succ_eq S hmono
  set k₀ : Fin m := ⟨j, hj.trans_lt hm⟩ with hk₀
  have hne : ∀ k : Fin m, j + 1 ≤ k.val → k ≠ k₀ := by
    rintro k hk rfl
    exact absurd hk (by simp [hk₀])
  -- adding the effect of an induced path in the set of index `j`
  have hpath : ∀ P : List V, IsInducedPath G P → (∀ x ∈ P, x ∈ A k₀) → ∀ D ∈ S j,
      D + (fun i i' => pathSum 0 0 (P.map fun a => (ad G (t i) a, ad G (t i') a))) ∈ S j := by
    rintro P hP hPA D ⟨G', h1, h2, h3⟩
    rw [← hS]
    have hP' : IsInducedPath G' P := hP.congr fun b hb c hc hbc => by
      rw [← ad_eq_one, ← ad_eq_one,
        h3 k₀ le_rfl b (hPA b hb) c (Or.inr ⟨k₀, le_rfl, hPA c hc⟩) hbc]
    have htP : ∀ i, t i ∉ P := fun i hi => htA _ _ (hPA _ hi)
    have hterm : ∀ i, ∀ a ∈ P, ad G' (t i) a = ad G (t i) a := by
      intro i a ha
      rw [ad_comm, h3 k₀ le_rfl a (hPA a ha) (t i) (Or.inl ⟨i, rfl⟩)
        (by rintro rfl; exact htP i ha), ad_comm]
    refine ⟨complementAlong G' P, h1.trans (locallyEquivalent_complementAlong P G'), ?_, ?_⟩
    · intro i i' hii
      rw [ad_complementAlong P G' hP' (fun h => hii (ht h)) (htP i) (htP i'), h2 i i' hii,
        Pi.add_apply, Pi.add_apply]
      congr 2
      exact List.map_congr_left fun a ha => by rw [hterm i a ha, hterm i' a ha]
    · intro k hk a ha b hb hab
      have haP : ∀ c ∈ P, ¬ G.Adj a c ∧ a ≠ c := fun c hc => hAA k k₀ (hne k hk) a ha c (hPA c hc)
      have hbP : b ∉ P := by
        rcases hb with ⟨i, rfl⟩ | ⟨k', hk', hb⟩
        · exact htP i
        · exact fun h => (hAA k' k₀ (hne k' hk') b hb b (hPA b h)).2 rfl
      rw [ad_complementAlong P G' hP' hab (fun h => (haP a h).2 rfl) hbP, pathSum_eq_zero, add_zero]
      · exact h3 k (by omega) a ha b
          (hb.imp_right fun ⟨k', hk', hb⟩ => ⟨k', by omega, hb⟩) hab
      · intro p hp
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
        rw [h3 k (by omega) a ha c (Or.inr ⟨k₀, le_rfl, hPA c hc⟩) (haP c hc).2, ad_eq_zero]
        exact (haP c hc).1
  have hdiag : ∀ D ∈ S j, ∀ M : Fin n → Fin n → ZMod 2, (∀ i j, i ≠ j → M i j = 0) →
      D + M ∈ S j := by
    rintro D ⟨G', h1, h2, h3⟩ M hM
    exact ⟨G', h1, fun i i' hii => by
      rw [h2 i i' hii, Pi.add_apply, Pi.add_apply, hM i i' hii, add_zero], h3⟩
  have hsym : ∀ a ∈ A k₀, ∀ b ∈ A k₀, ∀ D ∈ S j,
      D + sym (fun i => ad G (t i) a) (fun i => ad G (t i) b) ∈ S j := by
    intro a ha b hb D hD
    by_cases hab : a = b
    · subst hab
      exact hdiag D hD _ fun i i' _ => CharTwo.add_self_eq_zero _
    obtain ⟨M, hM, hMA⟩ := exists_isInducedPath (hA k₀) ha hb hab
    rcases List.eq_nil_or_concat M with rfl | ⟨M', c, rfl⟩
    · convert hpath [b] trivial (by simpa using hb) _ (hpath [a, b] hM (by simp [ha, hb]) D hD)
        using 1
      ext i i'
      have h := pathSum_pair (ad G (t i) a, ad G (t i') a) (ad G (t i) b, ad G (t i') b)
      simp only [Pi.add_apply, List.map_cons, List.map_nil, add_assoc, h, sym]
    · rw [List.concat_eq_append, List.append_assoc, List.singleton_append] at hM
      have hMA' : ∀ x ∈ M' ++ [c, b], x ∈ A k₀ := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hMA x (by simp [hx])
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hMA x (by simp)
          · rw [List.mem_singleton.1 hx]; exact hb
      have hM' : ∀ x ∈ M', x ∈ A k₀ := fun x hx => hMA' x (List.mem_append_left _ hx)
      have hM1 : IsInducedPath G (a :: M') := IsInducedPath.of_append (L₂ := [c, b]) (by simpa)
      convert hpath _ hM1.tail hM' _ (hpath _ hM.tail hMA' _ (hpath _ hM1
        (by simpa [ha] using hM') _ (hpath _ hM (by simpa [ha] using hMA') D hD))) using 1
      ext i i'
      have h := pathSum_four (ad G (t i) a, ad G (t i') a) (ad G (t i) c, ad G (t i') c)
        (ad G (t i) b, ad G (t i') b) (M'.map fun a => (ad G (t i) a, ad G (t i') a))
      simp only [Pi.add_apply, List.map_cons, List.map_append, List.map_nil, add_assoc, sym] at h ⊢
      rw [h]
  choose a haA ha1 ha2 using tri k₀
  have h₀ : ∀ j, (fun i i' => ad G (t i) (t i')) ∈ S j := fun j => Nat.rec
    ⟨G, Relation.ReflTransGen.refl, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    (fun j ih => hmono j ih) j
  obtain ⟨G', h1, h2, -⟩ := symmetric_mem_of_stable hdiag (fun j i => ad G (t i) (a j))
    (fun j j' => hsym _ (haA j) _ (haA j')) (fun j => by rw [ad_comm, ad_eq_one]; exact ha1 j)
    (fun j j' hjj => by rw [ad_comm, ad_eq_zero]; exact ha2 j j' hjj) (h₀ j)
    (fun i i' => ad_comm G _ _) (ad_comm F)
  refine ⟨G', h1, t, ht, fun i i' => ?_⟩
  by_cases hii : i = i'
  · subst hii; simp
  · rw [← ad_eq_one, ← ad_eq_one, h2 i i' hii]

/-- Let `m` exceed the number of `n × n` matrices over the two-element field, let the vertex `x i`
be adjacent to each `y i t`, and suppose that `x l` for `l > i` is adjacent to all or to none of the
`y i t`, that there are no other edges among the vertices `x i` and `y i t`, that the vertices `x i`
are not adjacent to the `n` vertices `c j`, and that `y i 0` is adjacent to no `c j` while
`y i t.succ` is adjacent to `c t` and to no later `c t'`, all these vertices being distinct. Then
every graph on `n` vertices is a vertex-minor of `G`. -/
private theorem isVertexMinor_of_stars {n m : ℕ} (G : SimpleGraph V) (x : Fin m → V)
    (y : Fin m → Fin (n + 1) → V) (c : Fin n → V)
    (hm : Nat.card (Fin n → Fin n → ZMod 2) < m) (hc : Function.Injective c)
    (hxx' : Function.Injective x) (hxy' : ∀ i j t, x i ≠ y j t)
    (hyy' : ∀ i j t s, y i t = y j s → i = j ∧ t = s) (hxc' : ∀ i j, x i ≠ c j)
    (hyc' : ∀ i t j, y i t ≠ c j)
    (hxy : ∀ i t, G.Adj (x i) (y i t)) (hxx : ∀ i j, ¬ G.Adj (x i) (x j))
    (hxyl : ∀ i l t, l < i → ¬ G.Adj (x l) (y i t))
    (hunif : ∀ i l t t', i < l → (G.Adj (x l) (y i t) ↔ G.Adj (x l) (y i t')))
    (hyy : ∀ i t j s, ¬ G.Adj (y i t) (y j s)) (hxc : ∀ i j, ¬ G.Adj (x i) (c j))
    (tri : ∀ i (t : Fin n), G.Adj (y i t.succ) (c t) ∧ ∀ t', t < t' → ¬ G.Adj (y i t.succ) (c t'))
    (h0 : ∀ i t, ¬ G.Adj (y i 0) (c t)) (F : SimpleGraph (Fin n)) : IsVertexMinor F G := by
  -- the graphs on the vertices `c j` obtained while the stars of index below `m - j` are intact, up
  -- to adding a common vector `sh i` to the adjacencies between the vertices `y i t` and the `c j`
  let S : ℕ → Set (Fin n → Fin n → ZMod 2) := fun j => {D | ∃ (G' : SimpleGraph V)
    (sh : Fin m → Fin n → ZMod 2),
    LocallyEquivalent G G' ∧ (∀ i i', i ≠ i' → ad G' (c i) (c i') = D i i') ∧
    (∀ i : Fin m, i.val + j < m → ∀ i' : Fin m, i'.val + j < m → ∀ t,
      ad G' (x i) (y i' t) = ad G (x i) (y i' t)) ∧
    (∀ i : Fin m, i.val + j < m → ∀ i' : Fin m, i'.val + j < m → i ≠ i' → ad G' (x i) (x i') = 0) ∧
    (∀ i : Fin m, i.val + j < m → ∀ i' : Fin m, i'.val + j < m → ∀ t s, y i t ≠ y i' s →
      ad G' (y i t) (y i' s) = 0) ∧
    (∀ i : Fin m, i.val + j < m → ∀ s, ad G' (x i) (c s) = 0) ∧
    (∀ i : Fin m, i.val + j < m → ∀ t s, ad G' (y i t) (c s) = ad G (y i t) (c s) + sh i s)}
  have hmono : ∀ j, S j ⊆ S (j + 1) := by
    rintro j D ⟨G', sh, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨G', sh, h1, h2, fun i hi i' hi' => h3 i (by omega) i' (by omega),
      fun i hi i' hi' => h4 i (by omega) i' (by omega),
      fun i hi i' hi' => h5 i (by omega) i' (by omega), fun i hi => h6 i (by omega),
      fun i hi => h7 i (by omega)⟩
  obtain ⟨j, hj, hS⟩ := exists_succ_eq S hmono
  have hjm : j < m := hj.trans_lt hm
  set k₀ : Fin m := ⟨m - 1 - j, by omega⟩ with hk₀
  have hk₀v : k₀.val + j + 1 = m := by simp only [hk₀]; omega
  have hk₀j : k₀.val + j < m := by omega
  have ne₀ : ∀ i : Fin m, i.val + (j + 1) < m → i ≠ k₀ := by
    rintro i hi rfl; omega
  have lt₀ : ∀ i : Fin m, i.val + (j + 1) < m → i < k₀ := fun i hi => by
    rw [Fin.lt_def]; omega
  have hdiag : ∀ D ∈ S j, ∀ M : Fin n → Fin n → ZMod 2, (∀ i j, i ≠ j → M i j = 0) →
      D + M ∈ S j := by
    rintro D ⟨G', sh, h1, h2, h3⟩ M hM
    exact ⟨G', sh, h1, fun i i' hii => by
      rw [h2 i i' hii, Pi.add_apply, Pi.add_apply, hM i i' hii, add_zero], h3⟩
  -- adding the effect of the path through `y k₀ s`, `x k₀` and `y k₀ t`
  have hstar : ∀ s t : Fin (n + 1), ∀ D ∈ S j,
      D + (fun i i' => (ad G (y k₀ s) (c i) + ad G (y k₀ t) (c i)) *
        (ad G (y k₀ s) (c i') + ad G (y k₀ t) (c i'))) ∈ S j := by
    intro s t D hD
    by_cases hst : s = t
    · subst hst
      exact hdiag D hD _ fun i i' _ => by rw [CharTwo.add_self_eq_zero, zero_mul]
    obtain ⟨G', sh, h1, h2, h3, h4, h5, h6, h7⟩ := hD
    rw [← hS]
    have yne : y k₀ s ≠ y k₀ t := fun h => hst (hyy' _ _ _ _ h).2
    set P := [y k₀ s, x k₀, y k₀ t] with hPdef
    have hP : IsInducedPath G' P := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · rw [← ad_eq_one, h3 k₀ hk₀j k₀ hk₀j, ad_eq_one]; exact hxy k₀ s
      · intro b hb
        rw [List.mem_singleton.1 hb, ← ad_eq_zero]
        exact h5 k₀ hk₀j k₀ hk₀j t s yne.symm
      · simp [yne, (hxy' k₀ k₀ s).symm]
      · rw [← ad_eq_one, ad_comm, h3 k₀ hk₀j k₀ hk₀j, ad_eq_one]; exact hxy k₀ t
      · simp
      · simp [hxy' k₀ k₀ t]
    have cP : ∀ i, c i ∉ P := fun i => by
      simp [hPdef, (hyc' k₀ s i).symm, (hxc' k₀ i).symm, (hyc' k₀ t i).symm]
    have xP : ∀ i, i ≠ k₀ → x i ∉ P := by
      intro i hi
      simp only [hPdef, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hxy' i k₀ s, fun h => hi (hxx' h), hxy' i k₀ t⟩
    have yP : ∀ i, i ≠ k₀ → ∀ t', y i t' ∉ P := by
      intro i hi t'
      simp only [hPdef, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hi (hyy' _ _ _ _ h).1, (hxy' k₀ i t').symm, fun h => hi (hyy' _ _ _ _ h).1⟩
    -- the adjacencies of the remaining centres do not change
    have hx : ∀ i : Fin m, i.val + (j + 1) < m → ∀ v, x i ≠ v → v ∉ P →
        ad (complementAlong G' P) (x i) v = ad G' (x i) v := by
      intro i hi v hv hvP
      rw [ad_complementAlong _ G' hP hv (xP i (ne₀ i hi)) hvP, pathSum_eq_zero, add_zero]
      intro p hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      simp only [hPdef, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · rw [h3 i (by omega) k₀ hk₀j, ad_eq_zero]; exact hxyl k₀ i s (lt₀ i hi)
      · exact h4 i (by omega) k₀ hk₀j (ne₀ i hi)
      · rw [h3 i (by omega) k₀ hk₀j, ad_eq_zero]; exact hxyl k₀ i t (lt₀ i hi)
    have hy : ∀ i : Fin m, i.val + (j + 1) < m → ∀ t' s', ad G' (y i t') (y k₀ s') = 0 :=
      fun i hi t' s' => h5 i (by omega) k₀ hk₀j t' s' fun h => ne₀ i hi (hyy' _ _ _ _ h).1
    refine ⟨complementAlong G' P,
      fun i s' => sh i s' + ad G (x k₀) (y i 0) * ad G' (y k₀ t) (c s'),
      h1.trans (locallyEquivalent_complementAlong _ G'), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i i' hii
      rw [ad_complementAlong _ G' hP (fun h => hii (hc h)) (cP i) (cP i'), h2 i i' hii]
      simp only [hPdef, Pi.add_apply, List.map_cons, List.map_nil, pathSum]
      rw [ad_comm G' (c i) (y k₀ s), ad_comm G' (c i') (y k₀ s), ad_comm G' (c i) (y k₀ t),
        ad_comm G' (c i') (y k₀ t), ad_comm G' (c i) (x k₀), ad_comm G' (c i') (x k₀),
        h6 k₀ hk₀j, h6 k₀ hk₀j, h7 k₀ hk₀j, h7 k₀ hk₀j, h7 k₀ hk₀j, h7 k₀ hk₀j]
      generalize ad G (y k₀ s) (c i) = a1
      generalize ad G (y k₀ s) (c i') = a2
      generalize ad G (y k₀ t) (c i) = b1
      generalize ad G (y k₀ t) (c i') = b2
      generalize sh k₀ i = e1
      generalize sh k₀ i' = e2
      congr 1
      revert a1 a2 b1 b2 e1 e2
      decide
    · intro i hi i' hi' t'
      rw [hx i hi _ (hxy' _ _ _) (yP i' (ne₀ i' hi') t')]
      exact h3 i (by omega) i' (by omega) t'
    · intro i hi i' hi' hii
      rw [hx i hi _ (fun h => hii (hxx' h)) (xP i' (ne₀ i' hi'))]
      exact h4 i (by omega) i' (by omega) hii
    · intro i hi i' hi' t' s' hne
      rw [ad_complementAlong _ G' hP hne (yP i (ne₀ i hi) t') (yP i' (ne₀ i' hi') s'),
        h5 i (by omega) i' (by omega) t' s' hne]
      simp only [hPdef, List.map_cons, List.map_nil, pathSum, hy i hi, hy i' hi']
      generalize ad G' (y i t') (x k₀) = a1
      generalize ad G' (y i' s') (x k₀) = a2
      revert a1 a2
      decide
    · intro i hi s'
      rw [hx i hi _ (hxc' _ _) (cP s')]
      exact h6 i (by omega) s'
    · intro i hi t' s'
      rw [ad_complementAlong _ G' hP (hyc' _ _ _) (yP i (ne₀ i hi) t') (cP s'),
        h7 i (by omega) t' s']
      have hw : ad G' (y i t') (x k₀) = ad G (x k₀) (y i 0) := by
        rw [ad_comm, h3 k₀ hk₀j i (by omega), ad_congr (hunif i k₀ t' 0 (lt₀ i hi))]
      simp only [hPdef, List.map_cons, List.map_nil, pathSum, hy i hi]
      rw [hw, ad_comm G' (c s') (x k₀), h6 k₀ hk₀j, ad_comm G' (c s') (y k₀ t),
        ad_comm G' (c s') (y k₀ s)]
      generalize ad G (y i t') (c s') = a1
      generalize sh i s' = a2
      generalize ad G (x k₀) (y i 0) = a3
      generalize ad G' (y k₀ t) (c s') = a4
      generalize ad G' (y k₀ s) (c s') = a5
      revert a1 a2 a3 a4 a5
      decide
  have hsym : ∀ s t : Fin (n + 1), ∀ D ∈ S j,
      D + sym (fun i => ad G (y k₀ s) (c i)) (fun i => ad G (y k₀ t) (c i)) ∈ S j := by
    intro s t D hD
    have z : ∀ i, ad G (y k₀ 0) (c i) = 0 := fun i => ad_eq_zero.2 (h0 k₀ i)
    convert hstar t 0 _ (hstar s 0 _ (hstar s t D hD)) using 1
    ext i i'
    simp only [Pi.add_apply, sym, z, add_zero]
    ring_nf
    simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]
  have h₀ : ∀ j, (fun i i' => ad G (c i) (c i')) ∈ S j := fun j => Nat.rec
    ⟨G, 0, Relation.ReflTransGen.refl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => ad_eq_zero.2 (hxx _ _), fun _ _ _ _ _ _ _ => ad_eq_zero.2 (hyy _ _ _ _),
      fun _ _ _ => ad_eq_zero.2 (hxc _ _), fun _ _ _ _ => by simp⟩ (fun j ih => hmono j ih) j
  obtain ⟨G', -, h1, h2, -⟩ := symmetric_mem_of_stable hdiag (fun j i => ad G (y k₀ j.succ) (c i))
    (fun j j' => hsym _ _) (fun j => ad_eq_one.2 (tri k₀ j).1)
    (fun j j' hjj => ad_eq_zero.2 ((tri k₀ j).2 j' hjj)) (h₀ j) (fun i i' => ad_comm G _ _)
    (ad_comm F)
  refine ⟨G', h1, c, hc, fun i i' => ?_⟩
  by_cases hii : i = i'
  · subst hii; simp
  · rw [← ad_eq_one, ← ad_eq_one, h2 i i' hii]

/-! ### Colouring sets of vertices -/

/-- The subgraph of `G` induced on `X` can be properly coloured with `q` colours. -/
private def ColorableOn (G : SimpleGraph V) (X : Set V) (q : ℕ) : Prop := (G.induce X).Colorable q

private theorem colorableOn_iff {G : SimpleGraph V} {X : Set V} {q : ℕ} : ColorableOn G X q ↔
    ∃ c : V → ℕ, (∀ u ∈ X, c u < q) ∧ ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → c u ≠ c v := by
  classical
  constructor
  · rintro ⟨C⟩
    refine ⟨fun u => if h : u ∈ X then (C ⟨u, h⟩).val else 0, fun u hu => ?_,
      fun u hu v hv huv => ?_⟩
    · simp only [hu, dite_true, Fin.is_lt]
    · simp only [hu, hv, dite_true]
      exact fun h => C.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv (Fin.ext h)
  · rintro ⟨c, h1, h2⟩
    exact ⟨SimpleGraph.Coloring.mk (fun u => ⟨c u, h1 u u.2⟩)
      fun {u v} h heq => h2 u u.2 v v.2 h (congrArg Fin.val heq)⟩

private theorem ColorableOn.mono {G : SimpleGraph V} {X Y : Set V} {p q : ℕ}
    (h : ColorableOn G X p) (hY : Y ⊆ X) (hpq : p ≤ q) : ColorableOn G Y q := by
  obtain ⟨c, h1, h2⟩ := colorableOn_iff.1 h
  exact colorableOn_iff.2 ⟨c, fun u hu => (h1 u (hY hu)).trans_le hpq,
    fun u hu v hv => h2 u (hY hu) v (hY hv)⟩

private theorem nonempty_of_not_colorableOn {G : SimpleGraph V} {X : Set V} {q : ℕ}
    (h : ¬ ColorableOn G X q) : X.Nonempty := by
  by_contra h'
  exact h (colorableOn_iff.2 ⟨fun _ => 0, fun u hu => absurd ⟨u, hu⟩ h',
    fun u hu => absurd ⟨u, hu⟩ h'⟩)

private theorem ColorableOn.singleton (G : SimpleGraph V) (v : V) : ColorableOn G {v} 1 :=
  colorableOn_iff.2 ⟨fun _ => 0, fun _ _ => Nat.one_pos, fun _ hu _ hw huw =>
    absurd (hu.trans hw.symm) huw.ne⟩

private theorem ColorableOn.union {G : SimpleGraph V} {X Y : Set V} {p q : ℕ}
    (hX : ColorableOn G X p) (hY : ColorableOn G Y q) : ColorableOn G (X ∪ Y) (p + q) := by
  classical
  obtain ⟨c, h1, h2⟩ := colorableOn_iff.1 hX
  obtain ⟨d, h3, h4⟩ := colorableOn_iff.1 hY
  refine colorableOn_iff.2 ⟨fun u => if u ∈ X then c u else p + d u, fun u hu => ?_,
    fun u hu v hv huv => ?_⟩
  · by_cases h : u ∈ X
    · simp only [h, ite_true]
      exact Nat.lt_add_right q (h1 u h)
    · simp only [h, ite_false]
      exact Nat.add_lt_add_left (h3 u (hu.resolve_left h)) p
  · by_cases h : u ∈ X <;> by_cases h' : v ∈ X <;> simp only [h, h', ite_true, ite_false]
    · exact h2 u h v h' huv
    · have := h1 u h
      omega
    · have := h1 v h'
      omega
    · have := h4 u (hu.resolve_left h) v (hv.resolve_left h') huv
      omega

private theorem ColorableOn.iUnion {G : SimpleGraph V} {ι : Type*} [Finite ι] {X : ι → Set V}
    {q : ℕ} (h : ∀ i, ColorableOn G (X i) q) : ColorableOn G (⋃ i, X i) (Nat.card ι * q) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact colorableOn_iff.2 ⟨fun _ => 0, by simp, by simp⟩
  choose c h1 h2 using fun i => colorableOn_iff.1 (h i)
  let e := Finite.equivFin ι
  choose! g hg using fun u (hu : ∃ j, u ∈ X j) => hu
  have hdiv : ∀ u, (∃ j, u ∈ X j) → ((e (g u)).val * q + c (g u) u) / q = (e (g u)).val := by
    intro u hu
    have h3 := h1 _ u (hg u hu)
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h3, add_zero]
  refine colorableOn_iff.2 ⟨fun u => (e (g u)).val * q + c (g u) u, fun u hu => ?_,
    fun u hu v hv huv heq => ?_⟩
  · have h3 := h1 _ u (hg u (Set.mem_iUnion.1 hu))
    calc (e (g u)).val * q + c (g u) u < ((e (g u)).val + 1) * q := by rw [add_mul]; omega
      _ ≤ Nat.card ι * q := Nat.mul_le_mul_right _ (e (g u)).isLt
  · beta_reduce at heq
    have hu' := Set.mem_iUnion.1 hu
    have hv' := Set.mem_iUnion.1 hv
    have h3 : g u = g v := e.injective (Fin.ext (by rw [← hdiv u hu', ← hdiv v hv', heq]))
    have hv2 := hg v hv'
    rw [← h3] at heq hv2
    exact h2 _ u (hg u hu') v hv2 huv (by omega)

private theorem ColorableOn.of_fibers {G : SimpleGraph V} {ι : Type*} {X : Set V} {q : ℕ}
    (g : V → ι) (h : ∀ i, ColorableOn G (X ∩ g ⁻¹' {i}) q)
    (hg : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → g u = g v) : ColorableOn G X q := by
  choose c h1 h2 using fun i => colorableOn_iff.1 (h i)
  refine colorableOn_iff.2 ⟨fun u => c (g u) u, fun u hu => h1 _ u ⟨hu, rfl⟩,
    fun u hu v hv huv => ?_⟩
  have h3 := hg u hu v hv huv
  simp only [h3]
  exact h2 _ u ⟨hu, h3⟩ v ⟨hv, rfl⟩ huv

private theorem not_colorableOn_diff {G : SimpleGraph V} {X Y : Set V} {p q : ℕ}
    (hX : ¬ ColorableOn G X (p + q)) (hY : ColorableOn G Y p) : ¬ ColorableOn G (X \ Y) q :=
  fun h => hX ((hY.union h).mono (fun u hu => (em (u ∈ Y)).imp_right fun h => ⟨hu, h⟩) le_rfl)

/-- One of finitely many labels occurs on a set of large chromatic number. -/
private theorem exists_not_colorableOn_fiber {G : SimpleGraph V} {κ : Type*} [Finite κ]
    {X : Set V} {q : ℕ} (T : V → κ) (h : ¬ ColorableOn G X (Nat.card κ * q)) :
    ∃ k, ∃ Y ⊆ X, ¬ ColorableOn G Y q ∧ ∀ u ∈ Y, T u = k := by
  by_contra hcon
  push Not at hcon
  refine h ((ColorableOn.iUnion (X := fun k => X ∩ T ⁻¹' {k}) fun k => ?_).mono
    (fun u hu => Set.mem_iUnion.2 ⟨T u, hu, rfl⟩) le_rfl)
  by_contra h'
  obtain ⟨u, hu, hne⟩ := hcon k _ Set.inter_subset_left h'
  exact hne hu.2

/-- A set of large chromatic number contains a sequence that avoids the sets of small chromatic
number attached to its earlier members. -/
private theorem exists_seq_notMem {G : SimpleGraph V} {q : ℕ} (Bad : V → Set V) :
    ∀ (n : ℕ) (X : Set V), (∀ v ∈ X, ColorableOn G (Bad v) q) → ¬ ColorableOn G X (n * q) →
      ∃ c : Fin n → V, (∀ t, c t ∈ X) ∧ ∀ t t', t < t' → c t' ∉ Bad (c t)
  | 0, _, _, _ => ⟨Fin.elim0, fun t => t.elim0, fun t => t.elim0⟩
  | n + 1, X, hB, hX => by
    obtain ⟨v, hv⟩ := nonempty_of_not_colorableOn hX
    obtain ⟨c, h2, h3⟩ := exists_seq_notMem Bad n (X \ Bad v) (fun u hu => hB u hu.1)
      (not_colorableOn_diff (p := q) (by rwa [add_comm, ← Nat.succ_mul]) (hB v hv))
    refine ⟨Fin.cons v c, fun t => Fin.cases hv (fun t => (h2 t).1) t, fun t t' => ?_⟩
    refine Fin.cases ?_ (fun t => ?_) t <;> refine Fin.cases ?_ (fun t' => ?_) t'
    · exact fun h => absurd h (lt_irrefl _)
    · exact fun _ => (h2 t').2
    · exact fun h => absurd h (Fin.not_lt_zero _)
    · exact fun h => h3 t t' (Fin.succ_lt_succ_iff.1 h)

/-! ### Covers by distance layers -/

/-- The sets `A`, `N` and `C` are pairwise disjoint subsets of `X`, the set `A` is connected, every
vertex of `N` has a neighbour in `A`, every vertex of `C` has a neighbour in `N`, and no vertex of
`C` has a neighbour in `A`. -/
private structure Cover (G : SimpleGraph V) (X A N C : Set V) : Prop where
  subA : A ⊆ X
  subN : N ⊆ X
  subC : C ⊆ X
  conn : (G.induce A).Preconnected
  exists_A : ∀ n ∈ N, ∃ a ∈ A, G.Adj n a
  exists_N : ∀ c ∈ C, ∃ n ∈ N, G.Adj n c
  not_adj : ∀ a ∈ A, ∀ c ∈ C, ¬ G.Adj a c
  disjAN : ∀ a ∈ A, a ∉ N
  disjAC : ∀ a ∈ A, a ∉ C
  disjNC : ∀ n ∈ N, n ∉ C

/-- The graph on `V` whose edges are the edges of `G` with both ends in `X`. -/
private def within (G : SimpleGraph V) (X : Set V) : SimpleGraph V where
  Adj u v := u ∈ X ∧ v ∈ X ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.2.2⟩

/-- Let `1 ≤ q`. If `X` is not `2 * q`-colourable and the neighbourhoods of its vertices in `X` are
`q`-colourable, then `X` contains a cover whose last set is not `q`-colourable. -/
private theorem exists_cover {G : SimpleGraph V} {X : Set V} {q : ℕ} (hq : 1 ≤ q)
    (hloc : ∀ v ∈ X, ColorableOn G (X ∩ G.neighborSet v) q) (hX : ¬ ColorableOn G X (2 * q)) :
    ∃ A N C, Cover G X A N C ∧ ¬ ColorableOn G C q := by
  set H := within G X with hH
  obtain ⟨κ, hκ⟩ : ∃ κ : H.ConnectedComponent,
      ¬ ColorableOn G (X ∩ H.connectedComponentMk ⁻¹' {κ}) (2 * q) := by
    by_contra hcon
    push Not at hcon
    exact hX (ColorableOn.of_fibers H.connectedComponentMk hcon fun u hu v hv huv =>
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ⟨hu, hv, huv⟩)
  obtain ⟨r, hrX, hrκ⟩ := nonempty_of_not_colorableOn hκ
  -- the vertices at distance `j` from `r`
  let L : ℕ → Set V := fun j => {v | v ∈ X ∧ H.Reachable v r ∧ H.dist v r = j}
  have hadj : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → H.Reachable v r → H.dist u r ≤ H.dist v r + 1 :=
    fun u hu v hv huv hr => dist_le_dist_add_one (H := H) ⟨hu, hv, huv⟩ hr
  obtain ⟨j, hj⟩ : ∃ j, ¬ ColorableOn G (L j) q := by
    by_contra hcon
    push Not at hcon
    have hpar : ∀ ε, ColorableOn G {v | v ∈ X ∧ H.Reachable v r ∧ H.dist v r % 2 = ε} q := by
      intro ε
      refine ColorableOn.of_fibers (fun v => H.dist v r) (fun j => (hcon j).mono ?_ le_rfl) ?_
      · exact fun v hv => ⟨hv.1.1, hv.1.2.1, hv.2⟩
      · rintro u ⟨h1, h2, h3⟩ v ⟨h4, h5, h6⟩ huv
        have h7 := hadj u h1 v h4 huv h5
        have h8 := hadj v h4 u h1 huv.symm h2
        change H.dist u r = H.dist v r
        omega
    refine hκ (((hpar 0).union (hpar 1)).mono ?_ (by omega))
    rintro v ⟨hv, hvκ⟩
    have hreach : H.Reachable v r := SimpleGraph.ConnectedComponent.exact (hvκ.trans hrκ.symm)
    exact (Nat.mod_two_eq_zero_or_one (H.dist v r)).imp (fun h => ⟨hv, hreach, h⟩)
      fun h => ⟨hv, hreach, h⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hj ((ColorableOn.singleton G r).mono (fun v hv => hv.2.1.dist_eq_zero_iff.1 hv.2.2) hq)
  have hj1 : j ≠ 1 := by
    rintro rfl
    exact hj ((hloc r hrX).mono
      (fun v hv => ⟨hv.1, (SimpleGraph.dist_eq_one_iff_adj.1 hv.2.2).2.2.symm⟩) le_rfl)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  let A : Set V := {v | v ∈ X ∧ H.Reachable v r ∧ H.dist v r ≤ i}
  have hrA : r ∈ A := ⟨hrX, SimpleGraph.Reachable.refl _, by simp⟩
  have hreach : ∀ l, ∀ v (hv : v ∈ A), H.dist v r = l →
      (G.induce A).Reachable ⟨v, hv⟩ ⟨r, hrA⟩ := by
    intro l
    induction l with
    | zero =>
      intro v hv h
      have h' : (⟨v, hv⟩ : A) = ⟨r, hrA⟩ := Subtype.ext (hv.2.1.dist_eq_zero_iff.1 h)
      rw [h']
    | succ l ih =>
      intro v hv h
      obtain ⟨v', h5, h6, h7⟩ := exists_adj_dist_eq hv.2.1 h
      have hv' : v' ∈ A := ⟨h5.2.1, h6, by have := hv.2.2; omega⟩
      exact (SimpleGraph.Adj.reachable (G := G.induce A) (u := ⟨v, hv⟩) (v := ⟨v', hv'⟩)
        h5.2.2).trans (ih v' hv' h7)
  refine ⟨A, L (i + 1), L (i + 2), ⟨fun v h => h.1, fun v h => h.1, fun v h => h.1,
    fun a b => (hreach _ a a.2 rfl).trans (hreach _ b b.2 rfl).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩, hj⟩
  · rintro v ⟨h1, h2, h3⟩
    obtain ⟨v', h5, h6, h7⟩ := exists_adj_dist_eq h2 h3
    exact ⟨v', ⟨h5.2.1, h6, h7.le⟩, h5.2.2⟩
  · rintro v ⟨h1, h2, h3⟩
    obtain ⟨v', h5, h6, h7⟩ := exists_adj_dist_eq h2 h3
    exact ⟨v', ⟨h5.2.1, h6, h7⟩, h5.2.2.symm⟩
  · rintro a ⟨h1, h2, h3⟩ c ⟨h4, h5, h6⟩ hac
    have h7 := hadj c h4 a h1 hac.symm h2
    omega
  all_goals
    rintro a ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    omega

/-- `A i`, `N i` for `i < m` and `C` come from `m` covers, each inside the last set of the previous
one, and every `A i` has the property `Q`. -/
private structure NestedCover (G : SimpleGraph V) (Q : Set V → Prop) (X : Set V) (m : ℕ)
    (A N : Fin m → Set V) (C : Set V) : Prop where
  subA : ∀ i, A i ⊆ X
  subN : ∀ i, N i ⊆ X
  subC : C ⊆ X
  prop : ∀ i, Q (A i)
  conn : ∀ i, (G.induce (A i)).Preconnected
  exists_A : ∀ i, ∀ n ∈ N i, ∃ a ∈ A i, G.Adj n a
  exists_N : ∀ i, ∀ c ∈ C, ∃ n ∈ N i, G.Adj n c
  not_adj : ∀ i, ∀ a ∈ A i, ∀ c ∈ C, ¬ G.Adj a c
  disjAN : ∀ i, ∀ a ∈ A i, a ∉ N i
  disjAC : ∀ i, ∀ a ∈ A i, a ∉ C
  disjNC : ∀ i, ∀ n ∈ N i, n ∉ C
  AA : ∀ i l, i < l → ∀ a ∈ A i, ∀ b ∈ A l, ¬ G.Adj a b ∧ a ≠ b
  AN : ∀ i l, i < l → ∀ a ∈ A i, ∀ b ∈ N l, ¬ G.Adj a b ∧ a ≠ b
  NA : ∀ i l, i < l → ∀ n ∈ N i, ∀ b ∈ A l, n ≠ b
  NN : ∀ i l, i < l → ∀ n ∈ N i, ∀ b ∈ N l, n ≠ b

/-- If every subset of `X₀` that is not `Φ q`-colourable contains a cover whose first set has the
property `Q` and whose last set is not `q`-colourable, then every subset of `X₀` that is not
`Φ^[m] q`-colourable contains `m` nested covers whose last set is not `q`-colourable. -/
private theorem exists_nestedCover {G : SimpleGraph V} {Q : Set V → Prop} {Φ : ℕ → ℕ} {X₀ : Set V}
    (hstep : ∀ q, ∀ X ⊆ X₀, ¬ ColorableOn G X (Φ q) →
      ∃ A N C, Cover G X A N C ∧ Q A ∧ ¬ ColorableOn G C q) (q : ℕ) :
    ∀ (m : ℕ) (X : Set V), X ⊆ X₀ → ¬ ColorableOn G X (Φ^[m] q) →
      ∃ (A N : Fin m → Set V) (C : Set V), NestedCover G Q X m A N C ∧ ¬ ColorableOn G C q
  | 0, X, _, hX => by
    refine ⟨Fin.elim0, Fin.elim0, X, ?_, hX⟩
    constructor
    case subC => exact subset_rfl
    all_goals exact fun i => i.elim0
  | m + 1, X, hXX, hX => by
    rw [Function.iterate_succ_apply'] at hX
    obtain ⟨A₀, N₀, C₀, h0, hQ0, hC0⟩ := hstep _ X hXX hX
    obtain ⟨A, N, C, h1, h2⟩ := exists_nestedCover hstep q m C₀ (h0.subC.trans hXX) hC0
    refine ⟨Fin.cons A₀ A, Fin.cons N₀ N, C, ?_, h2⟩
    -- the pairs `i < l` with `i = 0` compare the first cover with subsets of its last set
    have hpair : ∀ {R : Fin (m + 1) → Fin (m + 1) → Prop}, (∀ l : Fin m, R 0 l.succ) →
        (∀ i l : Fin m, i < l → R i.succ l.succ) → ∀ i l, i < l → R i l := by
      intro R h h' i l
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) l
      · exact fun h => absurd h (lt_irrefl _)
      · exact fun _ => h l
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h => h' i l (Fin.succ_lt_succ_iff.1 h)
    constructor
    · exact fun i => Fin.cases h0.subA (fun i => (h1.subA i).trans h0.subC) i
    · exact fun i => Fin.cases h0.subN (fun i => (h1.subN i).trans h0.subC) i
    · exact h1.subC.trans h0.subC
    · exact fun i => Fin.cases hQ0 h1.prop i
    · exact fun i => Fin.cases h0.conn h1.conn i
    · exact fun i => Fin.cases h0.exists_A h1.exists_A i
    · exact fun i => Fin.cases (fun c hc => h0.exists_N c (h1.subC hc)) h1.exists_N i
    · exact fun i => Fin.cases (fun a ha c hc => h0.not_adj a ha c (h1.subC hc)) h1.not_adj i
    · exact fun i => Fin.cases h0.disjAN h1.disjAN i
    · exact fun i => Fin.cases (fun a ha hc => h0.disjAC a ha (h1.subC hc)) h1.disjAC i
    · exact fun i => Fin.cases (fun a ha hc => h0.disjNC a ha (h1.subC hc)) h1.disjNC i
    · exact hpair (fun l a ha b hb => ⟨h0.not_adj a ha b (h1.subA l hb),
        fun h => h0.disjAC a ha (h ▸ h1.subA l hb)⟩) h1.AA
    · exact hpair (fun l a ha b hb => ⟨h0.not_adj a ha b (h1.subN l hb),
        fun h => h0.disjAC a ha (h ▸ h1.subN l hb)⟩) h1.AN
    · exact hpair (fun l a ha b hb h => h0.disjNC a ha (h ▸ h1.subA l hb)) h1.NA
    · exact hpair (fun l a ha b hb h => h0.disjNC a ha (h ▸ h1.subN l hb)) h1.NN

private theorem NestedCover.exists_choice {G : SimpleGraph V} {Q : Set V → Prop} {X : Set V}
    {m : ℕ} {A N : Fin m → Set V} {C : Set V} (h : NestedCover G Q X m A N C) :
    ∃ f : Fin m → V → V, (∀ i, ∀ c ∈ C, f i c ∈ N i) ∧ ∀ i, ∀ c ∈ C, G.Adj (f i c) c := by
  choose! f hf using h.exists_N
  exact ⟨f, fun i c hc => (hf i c hc).1, fun i c hc => (hf i c hc).2⟩

/-! ### Choosing rows and columns -/

/-- Ramsey's theorem for a finite colouring of the pairs `i < l`: a large set of indices has a
subset of `r` indices on which the colour is constant. -/
private theorem exists_strictMono_const (κ : Type) [Finite κ] [Nonempty κ] (r : ℕ) :
    ∃ N : ℕ, ∀ φ : Fin N → Fin N → κ,
      ∃ ι : Fin r → Fin N, StrictMono ι ∧ ∃ c, ∀ i l, i < l → φ (ι i) (ι l) = c := by
  classical
  have hpos : 0 < Nat.card κ := Nat.card_pos
  obtain ⟨N, hN⟩ := MathlibExt.Combinatorics.Ramsey.ramsey_two_uniform (k := r) hpos
  let e := Finite.equivFin κ
  refine ⟨N, fun φ => ?_⟩
  obtain ⟨S, hS, c, hc⟩ := hN fun T =>
    if h : T.Nonempty then e (φ (T.min' h) (T.max' h)) else ⟨0, hpos⟩
  let ι := S.orderEmbOfFin hS
  refine ⟨ι, ι.strictMono, e.symm c, fun i l hil => ?_⟩
  have hab : ι i < ι l := ι.strictMono hil
  have hT := hc {ι i, ι l} (Finset.mem_powersetCard.2 ⟨Finset.insert_subset
    (S.orderEmbOfFin_mem hS i) (Finset.singleton_subset_iff.2 (S.orderEmbOfFin_mem hS l)),
    Finset.card_pair hab.ne⟩)
  rw [dite_eq_left (Finset.insert_nonempty _ _), Finset.min'_pair, Finset.max'_pair,
    min_eq_left hab.le, max_eq_right hab.le] at hT
  rw [← hT, Equiv.symm_apply_apply]

/-- A colour bound for the choice of `M` columns in `exists_columns`. -/
private noncomputable def columnBound (m τ : ℕ) : ℕ → ℕ
  | 0 => 0
  | M + 1 => m * τ + Nat.card (Fin m → Fin m → Prop) * columnBound m τ M

/-- If the vertices `f i c` with `c ∈ C` have neighbourhoods of small chromatic number in a set `C`
of large chromatic number, then `C` contains a sequence `c` such that `f i (c t)` has no neighbour
`c t'` with `t < t'`, and its adjacency to `f l (c t')` does not depend on `t' > t`. -/
private theorem exists_columns {G : SimpleGraph V} {m τ : ℕ} (f : Fin m → V → V) :
    ∀ (M : ℕ) (C : Set V), (∀ i, ∀ c ∈ C, ColorableOn G (C ∩ G.neighborSet (f i c)) τ) →
      ¬ ColorableOn G C (columnBound m τ M) →
      ∃ (c : Fin M → V) (D : Fin M → Fin m → Fin m → Prop), (∀ t, c t ∈ C) ∧
        (∀ t t', t < t' → ∀ i, ¬ G.Adj (f i (c t)) (c t')) ∧
        ∀ t t', t < t' → ∀ i l, (G.Adj (f i (c t)) (f l (c t')) ↔ D t i l)
  | 0, _, _, _ => ⟨Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  | M + 1, C, hloc, hC => by
    obtain ⟨c₀, hc₀⟩ := nonempty_of_not_colorableOn hC
    have hY : ColorableOn G (⋃ i, C ∩ G.neighborSet (f i c₀)) (m * τ) := by
      simpa only [Nat.card_fin] using ColorableOn.iUnion fun i => hloc i c₀ hc₀
    obtain ⟨D₀, Y, hYC, hYcol, hYD⟩ := exists_not_colorableOn_fiber
      (fun u i l => G.Adj (f i c₀) (f l u)) (not_colorableOn_diff hC hY)
    obtain ⟨c, D, h3, h4, h5⟩ := exists_columns f M Y (fun i c hc => (hloc i c (hYC hc).1).mono
      (Set.inter_subset_inter_left _ fun u hu => (hYC hu).1) le_rfl) hYcol
    refine ⟨Fin.cons c₀ c, Fin.cons D₀ D, fun t => Fin.cases hc₀ (fun t => (hYC (h3 t)).1) t,
      fun t t' => ?_, fun t t' => ?_⟩
    · refine Fin.cases ?_ (fun t => ?_) t <;> refine Fin.cases ?_ (fun t' => ?_) t'
      · exact fun h => absurd h (lt_irrefl _)
      · exact fun _ i hi => (hYC (h3 t')).2 (Set.mem_iUnion.2 ⟨i, (hYC (h3 t')).1, hi⟩)
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h => h4 t t' (Fin.succ_lt_succ_iff.1 h)
    · refine Fin.cases ?_ (fun t => ?_) t <;> refine Fin.cases ?_ (fun t' => ?_) t'
      · exact fun h => absurd h (lt_irrefl _)
      · exact fun _ i l => iff_of_eq (congrFun (congrFun (hYD _ (h3 t')) i) l)
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h => h5 t t' (Fin.succ_lt_succ_iff.1 h)

private theorem not_pairwise_adj {G : SimpleGraph V} {X : Set V} {k : ℕ}
    (h : G.CliqueFreeOn X k) (g : Fin k → V) (hg : ∀ i, g i ∈ X) :
    ¬ ∀ i j, i < j → G.Adj (g i) (g j) := by
  classical
  intro hadj
  have hadj' : ∀ i j, i ≠ j → G.Adj (g i) (g j) := fun i j hij =>
    (lt_or_gt_of_ne hij).elim (hadj i j) fun h => (hadj j i h).symm
  have hinj : Function.Injective g := fun i j hij => by_contra fun hne => (hadj' i j hne).ne hij
  refine h (t := Finset.univ.image g) (by simpa [Set.range_subset_iff] using hg) ⟨?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact hadj' i j fun h => huv (congrArg g h)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Let `X` contain no clique of `k` vertices. If there are many functions `f i` that send every
vertex `c` of a set `C` of large chromatic number to a vertex of `X` whose neighbourhood in `C` has
small chromatic number, then for `r` of them, in increasing order, and for `n'` vertices `c t` of
`C`, the chosen vertices `f i (c t)` are pairwise nonadjacent, and `f i (c t)` is not adjacent to
`c t'` for `t < t'`. The colour `ρ` of the pairs of chosen indices can be made constant. -/
private theorem exists_rows_columns (k r n' τ : ℕ) (κ : Type) [Finite κ] [Nonempty κ] :
    ∃ m B : ℕ, ∀ (V : Type) (G : SimpleGraph V) (X : Set V), G.CliqueFreeOn X k →
      ∀ (f : Fin m → V → V) (C : Set V), (∀ i, ∀ c ∈ C, f i c ∈ X) →
      (∀ i, ∀ c ∈ C, ColorableOn G (C ∩ G.neighborSet (f i c)) τ) → ∀ ρ : Fin m → Fin m → κ,
      ¬ ColorableOn G C B →
      ∃ ι : Fin r → Fin m, StrictMono ι ∧ (∃ c₀, ∀ i l, i < l → ρ (ι i) (ι l) = c₀) ∧
        ∃ c : Fin n' → V, (∀ t, c t ∈ C) ∧
          (∀ t t', t < t' → ∀ i, ¬ G.Adj (f (ι i) (c t)) (c t')) ∧
          ∀ i l t t', ¬ G.Adj (f (ι i) (c t)) (f (ι l) (c t')) := by
  obtain ⟨m, hm⟩ := exists_strictMono_const (κ × Prop × Prop × Prop) (max r k)
  set N := max n' (k + 1) with hN
  set K := Nat.card (Fin m → Fin m → Prop) with hK
  refine ⟨m, K * columnBound m τ (K * N), fun V G X hω f C hfX hloc ρ hC => ?_⟩
  -- a set `C₁` on which the adjacencies between `f i c` and `f l c` are constant
  obtain ⟨E, C₁, hC₁, hC₁col, hE⟩ := exists_not_colorableOn_fiber
    (fun u i l => G.Adj (f i u) (f l u)) hC
  obtain ⟨c, D, h1, h2, h3⟩ := exists_columns f (K * N) C₁ (fun i c hc => (hloc i c (hC₁ hc)).mono
    (Set.inter_subset_inter_left _ hC₁) le_rfl) hC₁col
  have hE' : ∀ t i l, (G.Adj (f i (c t)) (f l (c t)) ↔ E i l) := fun t i l =>
    iff_of_eq (congrFun (congrFun (hE _ (h1 t)) i) l)
  -- `N` columns with the same relation `D₀`
  obtain ⟨D₀, J, hJ, hJD⟩ : ∃ (D₀ : Fin m → Fin m → Prop) (J : Finset (Fin (K * N))),
      J.card = N ∧ ∀ t ∈ J, D t = D₀ := by
    classical
    have := Fintype.ofFinite (Fin m → Fin m → Prop)
    obtain ⟨D₀, hD₀⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := D) (n := N) (by
      rw [Fintype.card_fin, hK, Nat.card_eq_fintype_card])
    obtain ⟨J, hJ1, hJ2⟩ := Finset.exists_subset_card_eq hD₀
    exact ⟨D₀, J, hJ2, fun t ht => (Finset.mem_filter.1 (hJ1 ht)).2⟩
  let e := J.orderEmbOfFin hJ
  have hD : ∀ t t' : Fin N, t < t' → ∀ i l,
      (G.Adj (f i (c (e t))) (f l (c (e t'))) ↔ D₀ i l) := fun t t' htt i l => by
    rw [h3 (e t) (e t') (e.strictMono htt) i l, hJD _ (J.orderEmbOfFin_mem hJ t)]
  -- `max r k` rows on which all relations are constant
  obtain ⟨ι, hι, ⟨c₀, e₀, d₁, d₂⟩, hφ⟩ := hm fun i l => (ρ i l, E i l, D₀ i l, D₀ l i)
  have hφ1 : ∀ i l, i < l → ρ (ι i) (ι l) = c₀ := fun i l h => congrArg Prod.fst (hφ i l h)
  have hφ2 : ∀ i l, i < l → (E (ι i) (ι l) ↔ e₀) := fun i l h =>
    iff_of_eq (congrArg (fun p => p.2.1) (hφ i l h))
  have hφ3 : ∀ i l, i < l → (D₀ (ι i) (ι l) ↔ d₁) := fun i l h =>
    iff_of_eq (congrArg (fun p => p.2.2.1) (hφ i l h))
  have hφ4 : ∀ i l, i < l → (D₀ (ι l) (ι i) ↔ d₂) := fun i l h =>
    iff_of_eq (congrArg (fun p => p.2.2.2) (hφ i l h))
  have hkR : k ≤ max r k := le_max_right _ _
  have hkN' : k + 1 ≤ N := le_max_right _ _
  have hkN : k ≤ N := k.le_succ.trans hkN'
  -- a relation that holds would give `k` pairwise adjacent vertices of `X`
  have hcX : ∀ i t, f i (c t) ∈ X := fun i t => hfX i _ (hC₁ (h1 t))
  have ne₀ : ¬ e₀ := fun h => not_pairwise_adj hω
    (fun a => f (ι (Fin.castLE hkR a)) (c (e (Fin.castLE hkN' 0)))) (fun a => hcX _ _)
    fun a b hab => (hE' _ _ _).2 ((hφ2 _ _ (by simpa using hab)).2 h)
  have nd₁ : ¬ d₁ := fun h => not_pairwise_adj hω
    (fun a => f (ι (Fin.castLE hkR a)) (c (e (Fin.castLE hkN a)))) (fun a => hcX _ _)
    fun a b hab => (hD _ _ (by simpa using hab) _ _).2 ((hφ3 _ _ (by simpa using hab)).2 h)
  have nd₂ : ¬ d₂ := fun h => not_pairwise_adj hω
    (fun a => f (ι (Fin.castLE hkR a)) (c (e (Fin.castLE hkN (Fin.rev a))))) (fun a => hcX _ _)
    fun a b hab =>
      ((hD _ _ (by simpa using hab) _ _).2 ((hφ4 _ _ (by simpa using hab)).2 h)).symm
  have ndd : ∀ i, ¬ D₀ i i := fun i h => not_pairwise_adj hω
    (fun a => f i (c (e (Fin.castLE hkN a)))) (fun a => hcX _ _)
    fun a b hab => (hD _ _ (by simpa using hab) _ _).2 h
  have hD₀ : ∀ i l, ¬ D₀ (ι i) (ι l) := by
    intro i l h
    rcases lt_trichotomy i l with h' | rfl | h'
    · exact nd₁ ((hφ3 _ _ h').1 h)
    · exact ndd _ h
    · exact nd₂ ((hφ4 _ _ h').1 h)
  have hE₀ : ∀ i l t, ¬ G.Adj (f (ι i) (c t)) (f (ι l) (c t)) := by
    intro i l t h
    rcases lt_trichotomy i l with h' | rfl | h'
    · exact ne₀ ((hφ2 _ _ h').1 ((hE' _ _ _).1 h))
    · exact G.irrefl h
    · exact ne₀ ((hφ2 _ _ h').1 ((hE' _ _ _).1 h.symm))
  have hr : r ≤ max r k := le_max_left _ _
  have hn : n' ≤ N := le_max_left _ _
  refine ⟨fun i => ι (Fin.castLE hr i), fun i j hij => hι (by simpa using hij),
    ⟨c₀, fun i l hil => hφ1 _ _ (by simpa using hil)⟩, fun t => c (e (Fin.castLE hn t)),
    fun t => hC₁ (h1 _), fun t t' htt i => h2 _ _ (e.strictMono (by simpa using htt)) _,
    fun i l t t' h => ?_⟩
  rcases lt_trichotomy t t' with h' | rfl | h'
  · exact hD₀ _ _ ((hD _ _ (by simpa using h') _ _).1 h)
  · exact hE₀ _ _ _ h
  · exact hD₀ _ _ ((hD _ _ (by simpa using h') _ _).1 h.symm)

/-! ### Large chromatic number forces all small graphs as vertex-minors -/

/-- Let `X` contain no clique of `k` vertices and let all neighbourhoods and all second
neighbourhoods in `X` have small chromatic number. If `X` has large chromatic number, then every
graph on `n` vertices is a vertex-minor of `G`. -/
private theorem isVertexMinor_of_second_nbhds (n k τ s : ℕ) : ∃ Φ : ℕ,
    ∀ (V : Type) (G : SimpleGraph V) (X : Set V), G.CliqueFreeOn X k →
    (∀ v ∈ X, ColorableOn G (X ∩ G.neighborSet v) τ) →
    (∀ v ∈ X, ColorableOn G {u | u ∈ X ∧ ∃ w ∈ X, G.Adj v w ∧ G.Adj w u} s) →
    ¬ ColorableOn G X Φ → ∀ F : SimpleGraph (Fin n), IsVertexMinor F G := by
  set P := Nat.card (Fin n → Fin n → ZMod 2) + 1 with hP
  obtain ⟨m, B, hsel⟩ := exists_rows_columns k (P + 1) n τ Prop
  set q₀ := max τ 1 with hq₀
  set K := Nat.card (Fin m → Fin m → Prop) with hK
  refine ⟨(fun q => 2 * max q q₀)^[m] (K * max B (n * (P * s))), fun V G X hω hloc hN2 hX F => ?_⟩
  obtain ⟨A, N, C, hAN, hC⟩ := exists_nestedCover (G := G) (Q := fun _ => True) (X₀ := X)
    (fun q X' hX' hcol => by
      obtain ⟨A, N, C, h1, h2⟩ := exists_cover ((le_max_right τ 1).trans (le_max_right q q₀))
        (fun v hv => (hloc v (hX' hv)).mono (Set.inter_subset_inter_left _ hX')
          ((le_max_left τ 1).trans (le_max_right q q₀))) hcol
      exact ⟨A, N, C, h1, trivial, fun h => h2 (h.mono subset_rfl (le_max_left _ _))⟩)
    _ m X subset_rfl hX
  obtain ⟨f, hfN, hfadj⟩ := hAN.exists_choice
  -- a set `C'` on which it is constant which of the sets `A l` are seen by `f i c`
  obtain ⟨a₀, C', hC', hC'col, ha₀⟩ := exists_not_colorableOn_fiber
    (fun c i l => ∃ a ∈ A l, G.Adj (f i c) a) hC
  have htype : ∀ c ∈ C', ∀ i l, ((∃ a ∈ A l, G.Adj (f i c) a) ↔ a₀ i l) := fun c hc i l =>
    iff_of_eq (congrFun (congrFun (ha₀ c hc) i) l)
  have hC'X : C' ⊆ X := hC'.trans hAN.subC
  obtain ⟨ι, hι, ⟨c₀, hc₀⟩, c, h1, h2, h3⟩ := hsel V G X hω f C'
    (fun i c hc => hAN.subN i (hfN i c (hC' hc)))
    (fun i c hc => (hloc _ (hAN.subN i (hfN i c (hC' hc)))).mono
      (Set.inter_subset_inter_left _ hC'X) le_rfl)
    a₀ (fun h => hC'col (h.mono subset_rfl (le_max_left _ _)))
  have hAA : ∀ i l, i ≠ l → ∀ a ∈ A i, ∀ b ∈ A l, ¬ G.Adj a b ∧ a ≠ b := fun i l hil a ha b hb =>
    (lt_or_gt_of_ne hil).elim (fun h => hAN.AA i l h a ha b hb) fun h =>
      (hAN.AA l i h b hb a ha).imp (fun h => h ∘ G.symm.symm _ _) Ne.symm
  by_cases hc : c₀
  · -- the vertices `f (ι 0) c` see all the sets `A (ι l)` with `0 < l`
    have hb : ∀ j : Fin P, ∀ c ∈ C', ∃ a ∈ A (ι j.succ), G.Adj (f (ι 0) c) a := fun j c hc' =>
      (htype c hc' _ _).2 ((hc₀ 0 j.succ (Fin.succ_pos j)).symm ▸ hc)
    choose! b hbA hbadj using hb
    obtain ⟨c', h4, h5⟩ := exists_seq_notMem (G := G) (q := P * s)
      (fun c => ⋃ j : Fin P, {u | u ∈ X ∧ ∃ w ∈ X, G.Adj (b j c) w ∧ G.Adj w u}) n C'
      (fun v hv => by
        simpa only [Nat.card_fin] using
          ColorableOn.iUnion fun j : Fin P => hN2 (b j v) (hAN.subA _ (hbA j v hv)))
      (fun h => hC'col (h.mono subset_rfl (le_max_right _ _)))
    have hnot : ∀ j t t', t < t' → ¬ G.Adj (b j (c' t)) (f (ι 0) (c' t')) := fun j t t' htt h =>
      h5 t t' htt (Set.mem_iUnion.2 ⟨j, hC'X (h4 t'), f (ι 0) (c' t'),
        hAN.subN _ (hfN _ _ (hC' (h4 t'))), h, hfadj _ _ (hC' (h4 t'))⟩)
    have hinj : Function.Injective fun t => f (ι 0) (c' t) := by
      refine Function.Injective.of_lt_imp_ne fun t t' h htt => hnot 0 t t' h ?_
      have h6 := (hbadj 0 (c' t) (h4 t)).symm
      rwa [htt] at h6
    exact isVertexMinor_of_rows G (fun t => f (ι 0) (c' t)) (fun j : Fin P => A (ι j.succ))
      (Nat.lt_succ_self _) hinj (fun j => hAN.conn _)
      (fun i j hij => hAA _ _ fun h => hij (Fin.succ_injective _ (hι.injective h)))
      (fun i j h => hAN.NA (ι 0) (ι i.succ) (hι (Fin.succ_pos i)) _ (hfN _ _ (hC' (h4 j))) _ h rfl)
      (fun i t => ⟨b i (c' t), hbA i _ (h4 t), (hbadj i _ (h4 t)).symm, fun t' => hnot i t t'⟩) F
  · -- the sets `A (ι i)` together with the vertices `f (ι i) (c t)` are pairwise nonadjacent
    have hinj : Function.Injective c := Function.Injective.of_lt_imp_ne fun t t' h htt =>
      h2 t t' h 0 (htt ▸ hfadj (ι 0) (c t) (hC' (h1 t)))
    have hfN' : ∀ i t, f (ι i) (c t) ∈ N (ι i) := fun i t => hfN _ _ (hC' (h1 t))
    let R : Fin P → Set V := fun i => A (ι i.castSucc) ∪ Set.range fun t => f (ι i.castSucc) (c t)
    have hιne : ∀ i j : Fin P, i ≠ j → ι i.castSucc ≠ ι j.castSucc := fun i j hij h =>
      hij (Fin.castSucc_injective _ (hι.injective h))
    have hAf : ∀ i j : Fin P, i ≠ j → ∀ a ∈ A (ι i.castSucc), ∀ t,
        ¬ G.Adj a (f (ι j.castSucc) (c t)) ∧ a ≠ f (ι j.castSucc) (c t) := by
      intro i j hij a ha t
      rcases lt_or_gt_of_ne hij with h | h
      · exact hAN.AN _ _ (hι (by simpa using h)) a ha _ (hfN' _ t)
      · refine ⟨fun h' => hc ?_, (hAN.NA _ _ (hι (by simpa using h)) _ (hfN' _ t) a ha).symm⟩
        exact hc₀ j.castSucc i.castSucc (by simpa using h) ▸
          (htype _ (h1 t) (ι j.castSucc) (ι i.castSucc)).1 ⟨a, ha, h'.symm⟩
    have hff : ∀ i j : Fin P, i ≠ j → ∀ t t', f (ι i.castSucc) (c t) ≠ f (ι j.castSucc) (c t') :=
      fun i j hij t t' => (lt_or_gt_of_ne hij).elim
        (fun h => hAN.NN _ _ (hι (by simpa using h)) _ (hfN' _ t) _ (hfN' _ t'))
        fun h => (hAN.NN _ _ (hι (by simpa using h)) _ (hfN' _ t') _ (hfN' _ t)).symm
    refine isVertexMinor_of_rows G c R (Nat.lt_succ_self _) hinj (fun i => ?_) ?_ ?_
      (fun i t => ⟨f (ι i.castSucc) (c t), Or.inr ⟨t, rfl⟩, hfadj _ _ (hC' (h1 t)),
        fun t' htt => h2 t t' htt _⟩) F
    · have hto : ∀ x : R i, ∃ a : A (ι i.castSucc),
          (G.induce (R i)).Reachable x ⟨a, Or.inl a.2⟩ := by
        rintro ⟨x, hx | ⟨t, rfl⟩⟩
        · exact ⟨⟨x, hx⟩, SimpleGraph.Reachable.refl _⟩
        · obtain ⟨a, ha, hadj⟩ := hAN.exists_A _ _ (hfN' i.castSucc t)
          exact ⟨⟨a, ha⟩, SimpleGraph.Adj.reachable (G := G.induce (R i)) hadj⟩
      intro x y
      obtain ⟨a, h4⟩ := hto x
      obtain ⟨b, h5⟩ := hto y
      exact (h4.trans ((hAN.conn _ a b).map (G.induceHomOfLE Set.subset_union_left).toHom)).trans
        h5.symm
    · rintro i j hij a (ha | ⟨t, rfl⟩) b (hb | ⟨t', rfl⟩)
      · exact hAA _ _ (hιne i j hij) a ha b hb
      · exact hAf i j hij a ha t'
      · exact (hAf j i hij.symm b hb t).imp (fun h => h ∘ G.symm.symm _ _) Ne.symm
      · exact ⟨h3 _ _ _ _, hff i j hij t t'⟩
    · rintro i t (h | ⟨t', ht'⟩)
      · exact hAN.disjAC _ _ h (hC' (h1 t))
      · have h4 := hC' (h1 t)
        rw [← ht'] at h4
        exact hAN.disjNC _ _ (hfN' i.castSucc t') h4

/-- Let `X` contain no clique of `k` vertices and let all neighbourhoods in `X` have small chromatic
number. If `X` has large chromatic number, then every graph on `n` vertices is a vertex-minor of
`G`. -/
private theorem isVertexMinor_of_nbhds (n k τ : ℕ) : ∃ Ψ : ℕ,
    ∀ (V : Type) (G : SimpleGraph V) (X : Set V), G.CliqueFreeOn X k →
    (∀ v ∈ X, ColorableOn G (X ∩ G.neighborSet v) τ) → ¬ ColorableOn G X Ψ →
    ∀ F : SimpleGraph (Fin n), IsVertexMinor F G := by
  choose Φ hΦ using isVertexMinor_of_second_nbhds n k τ
  obtain ⟨m, B, hsel⟩ :=
    exists_rows_columns k (Nat.card (Fin n → Fin n → ZMod 2) + 1) (n + 1) τ Unit
  set K := Nat.card (Fin m → Fin m → Prop) with hK
  refine ⟨(fun q => Φ (τ + 1 + q))^[m] (K * B), fun V G X hω hloc hX => ?_⟩
  by_contra hU
  -- otherwise every set of large chromatic number contains a cover with a one-vertex set `A`
  obtain ⟨A, N, C, hAN, hC⟩ := exists_nestedCover (G := G) (Q := fun A => ∃ x, A = {x}) (X₀ := X)
    (fun q X' hX' hcol => by
      have hloc' : ∀ v ∈ X', ColorableOn G (X' ∩ G.neighborSet v) τ := fun v hv =>
        (hloc v (hX' hv)).mono (Set.inter_subset_inter_left _ hX') le_rfl
      obtain ⟨x, hx, hxs⟩ : ∃ x ∈ X',
          ¬ ColorableOn G {u | u ∈ X' ∧ ∃ w ∈ X', G.Adj x w ∧ G.Adj w u} (τ + 1 + q) := by
        by_contra hcon
        push Not at hcon
        exact hU (hΦ _ V G X' (SimpleGraph.CliqueFreeOn.subset G hX' hω) hloc' hcon hcol)
      refine ⟨{x}, X' ∩ G.neighborSet x,
        {u | u ∈ X' ∧ ∃ w ∈ X', G.Adj x w ∧ G.Adj w u} \ (X' ∩ G.neighborSet x ∪ {x}), ?_, ⟨x, rfl⟩,
        not_colorableOn_diff hxs ((hloc' x hx).union (ColorableOn.singleton G x))⟩
      constructor
      · exact Set.singleton_subset_iff.2 hx
      · exact Set.inter_subset_left
      · exact fun u hu => hu.1.1
      · exact SimpleGraph.Preconnected.of_subsingleton
      · exact fun w hw => ⟨x, rfl, hw.2.symm⟩
      · exact fun u ⟨⟨_, w, h2, h3, h4⟩, _⟩ => ⟨w, ⟨h2, h3⟩, h4⟩
      · rintro a rfl u ⟨⟨h1, -⟩, h2⟩ h3
        exact h2 (Or.inl ⟨h1, h3⟩)
      · rintro a rfl h
        exact G.irrefl h.2
      · rintro a rfl h
        exact h.2 (Or.inr rfl)
      · exact fun w hw h => h.2 (Or.inl hw)) (K * B) m X subset_rfl hX
  choose x hx using hAN.prop
  have hxA : ∀ i, x i ∈ A i := fun i => hx i ▸ rfl
  obtain ⟨f, hfN, hfadj⟩ := hAN.exists_choice
  -- a set `C'` on which the adjacencies between `f i c` and `x l` are constant
  obtain ⟨a₀, C', hC', hC'col, ha₀⟩ := exists_not_colorableOn_fiber
    (fun c i l => G.Adj (f i c) (x l)) hC
  have htype : ∀ c ∈ C', ∀ i l, (G.Adj (f i c) (x l) ↔ a₀ i l) := fun c hc i l =>
    iff_of_eq (congrFun (congrFun (ha₀ c hc) i) l)
  have hC'X : C' ⊆ X := hC'.trans hAN.subC
  obtain ⟨ι, hι, -, c, h1, h2, h3⟩ := hsel V G X hω f C'
    (fun i c hc => hAN.subN i (hfN i c (hC' hc)))
    (fun i c hc => (hloc _ (hAN.subN i (hfN i c (hC' hc)))).mono
      (Set.inter_subset_inter_left _ hC'X) le_rfl) (fun _ _ => ()) hC'col
  have hfN' : ∀ i t, f (ι i) (c t) ∈ N (ι i) := fun i t => hfN _ _ (hC' (h1 t))
  have hfc : ∀ i t, G.Adj (f (ι i) (c t)) (c t) := fun i t => hfadj _ _ (hC' (h1 t))
  have hinj : Function.Injective c := Function.Injective.of_lt_imp_ne fun t t' h htt =>
    h2 t t' h 0 (htt ▸ hfc 0 t)
  have hxx : ∀ i l, i ≠ l → ¬ G.Adj (x i) (x l) ∧ x i ≠ x l := fun i l hil =>
    (lt_or_gt_of_ne hil).elim (fun h => hAN.AA i l h _ (hxA i) _ (hxA l)) fun h =>
      (hAN.AA l i h _ (hxA l) _ (hxA i)).imp (fun h => h ∘ G.symm.symm _ _) Ne.symm
  refine hU (isVertexMinor_of_stars G (fun i => x (ι i)) (fun i t => f (ι i) (c t))
    (fun t => c t.succ) (Nat.lt_succ_self _) (fun t t' h => Fin.succ_injective _ (hinj h))
    ?_ ?_ ?_ (fun i j h => hAN.disjAC _ _ (hxA (ι i)) (h ▸ hC' (h1 j.succ)))
    (fun i t j h => hAN.disjNC _ _ (hfN' i t) (h ▸ hC' (h1 j.succ))) ?_ ?_
    (fun i l t hli => (hAN.AN _ _ (hι hli) _ (hxA _) _ (hfN' i t)).1) ?_
    (fun i t j s => h3 _ _ _ _) (fun i j => hAN.not_adj _ _ (hxA _) _ (hC' (h1 _)))
    (fun i t => ⟨hfc i t.succ, fun t' htt => h2 _ _ (Fin.succ_lt_succ_iff.2 htt) _⟩)
    (fun i t => h2 _ _ (Fin.succ_pos t) _))
  · intro i l h
    by_contra hne
    exact (hxx _ _ fun h => hne (hι.injective h)).2 h
  · intro i j t h
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact (hAN.AN _ _ (hι h') _ (hxA _) _ (hfN' j t)).2 h
    · exact hAN.disjAN _ _ (hxA (ι i)) (h ▸ hfN' i t)
    · exact hAN.NA _ _ (hι h') _ (hfN' j t) _ (hxA _) h.symm
  · intro i j t s h
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact absurd h (hAN.NN _ _ (hι h') _ (hfN' i t) _ (hfN' j s))
    · refine ⟨rfl, ?_⟩
      rcases lt_trichotomy t s with h' | h' | h'
      · exact absurd (hfc i s) (h ▸ h2 t s h' i)
      · exact h'
      · exact absurd (hfc i t) (h ▸ h2 s t h' i)
    · exact absurd h.symm (hAN.NN _ _ (hι h') _ (hfN' j s) _ (hfN' i t))
  · intro i t
    obtain ⟨a, ha, hadj⟩ := hAN.exists_A _ _ (hfN' i t)
    rw [hx (ι i)] at ha
    exact ha ▸ hadj.symm
  · intro i j
    by_cases hij : i = j
    · exact hij ▸ G.irrefl
    · exact (hxx _ _ fun h => hij (hι.injective h)).1
  · intro i l t t' _
    rw [G.adj_comm, htype _ (h1 t), G.adj_comm, htype _ (h1 t')]

/-- For every `n` and `k` there is a number of colours that suffices for every set `X` of vertices
without cliques of more than `k` vertices in a graph that does not have every graph on `n` vertices
as a vertex-minor. -/
private theorem exists_colorableOn (n : ℕ) : ∀ k : ℕ, ∃ q : ℕ, ∀ (V : Type) (G : SimpleGraph V)
    (X : Set V), (¬ ∀ F : SimpleGraph (Fin n), IsVertexMinor F G) → G.CliqueFreeOn X (k + 1) →
    ColorableOn G X q
  | 0 => ⟨0, fun V G X _ hω => by
      by_contra h
      obtain ⟨v, hv⟩ := nonempty_of_not_colorableOn h
      exact hω (t := {v}) (by simpa using hv) ⟨by simp, by simp⟩⟩
  | k + 1 => by
    obtain ⟨τ, hτ⟩ := exists_colorableOn n k
    obtain ⟨Ψ, hΨ⟩ := isVertexMinor_of_nbhds n (k + 1 + 1) τ
    exact ⟨Ψ, fun V G X hU hω => by_contra fun h =>
      hU (hΨ V G X hω (fun v hv => hτ V G _ hU (SimpleGraph.CliqueFreeOn.of_succ G hω hv)) h)⟩

-- Carried source audit `OPG-36939` (see the Moved/ record).

/--
Resolved true: Holds. Davies proves Geelen's conjecture that every proper vertex-minor-closed
class of graphs is chi-bounded. Encoding checked: local complementation toggles exactly the
edges among distinct neighbours of v, vertex minor is an induced subgraph of a locally
equivalent graph via an injective map, and closure implies isomorphism- and instance-invariance.
Proper means some finite graph is excluded; chi-bounded means a colouring with f(k) colours
whenever cliques have size <= k. An arbitrary f can be made monotone, and k=0 forces an empty
vertex set. This is the standard notion. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: J. Davies, Vertex-minor-closed classes
are chi-bounded, Combinatorica 42 (2022) 1049-1079 (DOI 10.1007/s00493-021-4767-3, confirmed via
Crossref), https://arxiv.org/abs/2008.05069. Moved from
`OpenConjectures/GraphTheory/AreVertexMinorClosedClassesChiBounded`.
-/
public theorem vertex_minor_chi_bounded_holds : vertex_minor_chi_bounded := by
  intro C hclosed ⟨V₀, hF₀, hD₀, H₀, hH₀⟩
  choose f hf using exists_colorableOn (Fintype.card V₀)
  refine ⟨f, fun V _ _ G hG k hk => ?_⟩
  have hU : ¬ ∀ F : SimpleGraph (Fin (Fintype.card V₀)), IsVertexMinor F G := by
    intro hU
    let e := Fintype.equivFin V₀
    obtain ⟨G', h1, t, h2, h3⟩ := hU (H₀.comap e.symm)
    refine hH₀ (hclosed V V₀ G hG H₀ ⟨G', h1, t ∘ e, h2.comp e.injective, fun u v => ?_⟩)
    rw [Function.comp_apply, Function.comp_apply, ← h3]
    simp
  obtain ⟨c, h1, h2⟩ := colorableOn_iff.1 (hf k V G Set.univ hU fun s _ hs =>
    absurd (hk s fun u hu v hv => hs.isClique hu hv) (by have := hs.card_eq; omega))
  exact ⟨fun v => ⟨c v, h1 v trivial⟩, fun u v huv h =>
    h2 u trivial v trivial huv (congrArg Fin.val h)⟩

end MathlibExt.GraphTheory.AreVertexMinorClosedClassesChiBoundedWanted
