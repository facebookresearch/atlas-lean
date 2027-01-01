/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-16931-006`), CC BY 4.0.
# The Conlon–Lee conjecture on extremal numbers of subdivisions

Combinatorics, Probability and Computing (2020), Oberwolfach Reports, DOI 10.4171/owr/2019/19, pp.
1113--1189.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted

/-- **The $(k-1)$-subdivision of a graph.** For a simple graph $H$ on the vertex set
$\{0, \dots, m - 1\}$ and a natural number $k \ge 2$, the $(k-1)$-subdivision $H^{k-1}$ is the
graph obtained from $H$ by replacing each edge $ij$ with $i < j$ by a path
$i, (ij, 0), (ij, 1), \dots, (ij, k - 2), j$ of length $k$ through $k - 1$ new vertices, the paths
of different edges sharing no new vertices. For $k \le 1$ there are no new vertices and the
resulting graph has no edges. -/
def subdivision {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) :
    SimpleGraph (Fin m ⊕ ({p : Fin m × Fin m // p.1 < p.2 ∧ H.Adj p.1 p.2} × Fin (k - 1))) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl i, .inr (e, t) => e.1.1 = i ∧ (t : ℕ) = 0
    | .inr (e, t), .inr (e', t') => e = e' ∧ (t' : ℕ) = t + 1
    | .inr (e, t), .inl j => e.1.2 = j ∧ (t : ℕ) = k - 2
    | _, _ => False

/-- **Containing a copy of a graph.** A simple graph $G$ contains a copy of a simple graph $F$ if
there is an injective map $f$ from the vertices of $F$ to the vertices of $G$ such that $f(u)$ and
$f(v)$ are adjacent in $G$ whenever $u$ and $v$ are adjacent in $F$; the copy need not be induced.
-/
def ContainsCopy {V W : Type} (F : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ f : V ↪ W, ∀ u v, F.Adj u v → G.Adj (f u) (f v)

open Classical in
/-- **The extremal number of a graph.** For a natural number $n$ and a simple graph $F$, the
extremal number $\mathrm{ex}(n, F)$ is the maximum number of edges of a simple graph on the vertex
set $\{0, \dots, n - 1\}$ that contains no copy of $F$. It is $0$ when every simple graph on these
$n$ vertices contains a copy of $F$. -/
noncomputable def ex {V : Type} (n : ℕ) (F : SimpleGraph V) : ℕ :=
  sSup {e | ∃ G : SimpleGraph (Fin n), ¬ ContainsCopy F G ∧ G.edgeFinset.card = e}

/-- **The Conlon–Lee subdivision conjecture.** For a simple graph $H$ and a natural number $k$,
write $H^{k-1}$ for the $(k-1)$-subdivision of $H$, and for a simple graph $F$ and a natural
number $n$ write $\mathrm{ex}(n, F)$ for the extremal number of $F$ on $n$ vertices. The
conjecture is the statement that for every even natural number $k \ge 2$, every natural number
$m$ and every simple graph $H$ on the vertex set $\{0, \dots, m - 1\}$, there are real numbers
$\delta > 0$ and $C$ such that $\mathrm{ex}(n, H^{k-1}) \le C \cdot n^{1 + 1/k - \delta}$ for
every natural number $n$. In other words, $\mathrm{ex}(n, H^{k-1}) = O(n^{1 + 1/k - \delta})$
for some $\delta > 0$. -/
def conjecture : Prop :=
  ∀ (k m : ℕ) (H : SimpleGraph (Fin m)), 2 ≤ k → Even k → ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ,
    (ex n (subdivision H k) : ℝ) ≤ C * (n : ℝ) ^ (1 + 1 / (k : ℝ) - δ)

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted

end

-- Paths with forbidden internal vertices

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

open Finset

variable {V : Type} {G : SimpleGraph V} {k n m : ℕ} {x y z : V} {Z : Finset V}

private structure Line (G : SimpleGraph V) (n : ℕ) (x y : V) (Z : Finset V) (p : ℕ → V) : Prop where
  src : p 0 = x
  dst : p n = y
  adj : ∀ i, i < n → G.Adj (p i) (p (i + 1))
  inj : ∀ i j, i ≤ n → j ≤ n → p i = p j → i = j
  fresh : ∀ i, 0 < i → i < n → p i ∉ Z

private noncomputable def body (n : ℕ) (p : ℕ → V) : Finset V := by
  classical
  exact (Ioo 0 n).image p

private theorem body_size (p : ℕ → V) : (body n p).card ≤ n := by
  classical
  exact card_image_le.trans (by simp)

private theorem mem_body {p : ℕ → V} {i : ℕ} (hi : 0 < i) (hin : i < n) : p i ∈ body n p := by
  classical
  exact mem_image.mpr ⟨i, mem_Ioo.mpr ⟨hi, hin⟩, rfl⟩

private theorem Line.mono {p : ℕ → V} (h : Line G n x y Z p) {Z' : Finset V} (hs : Z' ⊆ Z) :
    Line G n x y Z' p :=
  { h with fresh := fun i hi hj hm => h.fresh i hi hj (hs hm) }

private theorem Line.rev {p : ℕ → V} (h : Line G n x y Z p) :
    Line G n y x Z (fun i => p (n - i)) where
  src := by simp [h.dst]
  dst := by simp [h.src]
  adj i hi := by
    have ha := (h.adj (n - (i + 1)) (by omega)).symm
    rwa [show n - (i + 1) + 1 = n - i by omega] at ha
  inj i j hi hj e := by
    have := h.inj _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) e
    omega
  fresh i hi hj := h.fresh _ (by omega) (by omega)

private def Link (G : SimpleGraph V) (n : ℕ) (x y : V) (Z : Finset V) : Prop :=
  ∃ p, Line G n x y Z p

private theorem Link.symm (h : Link G n x y Z) : Link G n y x Z := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, hp.rev⟩

private theorem Link.mono (h : Link G n x y Z) {Z' : Finset V} (hs : Z' ⊆ Z) : Link G n x y Z' := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, hp.mono hs⟩

private theorem Line.glue {p q : ℕ → V} (h : Line G n x y Z p) (g : Line G m y z Z q)
    (hy : y ∉ Z) (sep : ∀ i j, i < n → 0 < j → j ≤ m → p i ≠ q j) :
    Link G (n + m) x z Z := by
  let r := fun i => if i ≤ n then p i else q (i - n)
  have hl : ∀ i, i ≤ n → r i = p i := fun i hi => ite_eq_left hi
  have hr : ∀ i, n ≤ i → r i = q (i - n) := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · simp [r, h.dst, g.src]
    · exact ite_eq_right (by omega)
  refine ⟨r, (hl _ (by omega)).trans h.src, ?_, ?_, ?_, ?_⟩
  · rw [hr _ (by omega), Nat.add_sub_cancel_left, g.dst]
  · intro i hi
    by_cases hi' : i < n
    · rw [hl _ (by omega), hl _ (by omega)]; exact h.adj _ hi'
    · rw [hr _ (by omega), hr _ (by omega), show i + 1 - n = i - n + 1 by omega]
      exact g.adj _ (by omega)
  · intro i j hi hj he
    rcases lt_trichotomy i n with il | rfl | ir
    · by_cases jl : j ≤ n
      · rw [hl _ il.le, hl _ jl] at he; exact h.inj i j il.le jl he
      · rw [hl _ il.le, hr _ (by omega)] at he; exact (sep _ _ il (by omega) (by omega) he).elim
    · by_cases jl : j ≤ i
      · rw [hl _ le_rfl, hl _ jl] at he; exact h.inj i j le_rfl jl he
      · rw [hr _ le_rfl, hr _ (by omega)] at he
        have := g.inj _ _ (by omega) (by omega) he
        omega
    · by_cases jl : j < n
      · rw [hr _ ir.le, hl _ jl.le] at he
        exact (sep _ _ jl (by omega) (by omega) he.symm).elim
      · rw [hr _ ir.le, hr _ (by omega)] at he
        have := g.inj _ _ (by omega) (by omega) he
        omega
  · intro i hi hj
    rcases lt_trichotomy i n with il | rfl | ir
    · rw [hl _ il.le]; exact h.fresh i hi il
    · rw [hl _ le_rfl, h.dst]; exact hy
    · rw [hr _ ir.le]; exact g.fresh _ (by omega) (by omega)

private theorem Line.join [DecidableEq V] {p : ℕ → V} (h : Line G n x y (insert z Z) p)
    (g : Link G m y z (insert x (Z ∪ body n p))) (hy : y ∉ Z) (hxz : x ≠ z) :
    Link G (n + m) x z Z := by
  obtain ⟨q, hq⟩ := g
  apply (h.mono (subset_insert _ _)).glue
    (hq.mono (Subset.trans subset_union_left (subset_insert _ _))) hy
  intro i j hi hj hj' e
  rcases hj'.eq_or_lt with rfl | hlt
  · rw [hq.dst] at e
    by_cases h0 : i = 0
    · rw [h0, h.src] at e; contradiction
    · exact h.fresh i (by omega) hi (mem_insert.mpr (.inl e))
  · apply hq.fresh j hj hlt
    rw [← e]
    by_cases h0 : i = 0
    · rw [h0, h.src]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_right _ (mem_body (by omega) hi))

private def Rich (G : SimpleGraph V) (n B : ℕ) (x y : V) : Prop :=
  ∀ Z : Finset V, Z.card ≤ B → Link G n x y Z

private theorem Rich.symm {B : ℕ} (h : Rich G n B x y) : Rich G n B y x :=
  fun Z hZ => (h Z hZ).symm

private theorem Rich.ne {B : ℕ} (h : Rich G n B x y) (hn : 0 < n) : x ≠ y := by
  obtain ⟨p, hp⟩ := h ∅ (by simp)
  intro e
  exact hn.ne (hp.inj 0 n (by omega) le_rfl (by rw [hp.src, hp.dst, e]))

private theorem Rich.trans {B b : ℕ} (h : Rich G n B x y) (g : Rich G m B y z)
    (hy : y ∉ Z) (hZ : Z.card ≤ b) (hxz : x ≠ z) (hb : b + n + 1 ≤ B) :
    Link G (n + m) x z Z := by
  classical
  obtain ⟨p, hp⟩ := h (insert z Z) ((card_insert_le _ _).trans (by omega))
  apply hp.join (g _ _) hy hxz
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add hZ (body_size _))) _ |>.trans hb)

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Reachable sets and counting lemmas

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {k n m : ℕ} {x y z : V} {Z : Finset V} {p : ℕ → V}

private theorem Line.part (h : Line G n x y Z p) {i r : ℕ} (hir : i + r ≤ n) :
    Line G r (p i) (p (i + r)) Z (fun j => p (i + j)) where
  src := by simp
  dst := rfl
  adj j hj := by simpa only [Nat.add_assoc] using h.adj (i + j) (by omega)
  inj j l hj hl e := Nat.add_left_cancel (h.inj _ _ (by omega) (by omega) e)
  fresh j hj hj' := h.fresh _ (by omega) (by omega)

private theorem Line.left (h : Line G n x y Z p) {i : ℕ} (hi : i ≤ n) : Line G i x (p i) Z p where
  src := h.src
  dst := rfl
  adj j hj := h.adj j (hj.trans_le hi)
  inj j l hj hl := h.inj j l (hj.trans hi) (hl.trans hi)
  fresh j hj hj' := h.fresh j hj (hj'.trans_le hi)

private theorem Line.right (h : Line G n x y Z p) {i r : ℕ} (hir : i + r = n) :
    Line G r (p i) y Z (fun j => p (i + j)) := by
  have e := h.part hir.le
  rwa [hir, h.dst] at e

private theorem Line.ne (h : Line G n x y Z p) (hn : 0 < n) : x ≠ y := by
  intro e; exact hn.ne (h.inj 0 n (by omega) le_rfl (by rw [h.src, h.dst, e]))

private theorem Line.add_end [DecidableEq V] (h : Line G n x y Z p) :
    Line G n x y (insert x (insert y Z)) p := by
  refine { h with fresh := ?_ }
  intro i hi hi' hmem
  simp only [mem_insert] at hmem
  rcases hmem with hx | hy | hm
  · exact hi.ne' (h.inj _ _ hi'.le (Nat.zero_le _) (hx.trans h.src.symm))
  · exact hi'.ne (h.inj _ _ hi'.le le_rfl (hy.trans h.dst.symm))
  · exact h.fresh _ hi hi' hm

private noncomputable def reach [Fintype V] (G : SimpleGraph V) (x : V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter fun y => ∃ p : ℕ → V, p 0 = x ∧ p n = y ∧
    ∀ i, i < n → G.Adj (p i) (p (i + 1))

private theorem mem_reach [Fintype V] (h0 : p 0 = x) (hn : p n = y)
    (ha : ∀ i, i < n → G.Adj (p i) (p (i + 1))) : y ∈ reach G x n := by
  classical
  exact mem_filter.mpr ⟨mem_univ _, p, h0, hn, ha⟩

private theorem Line.mem [Fintype V] (h : Line G n x y Z p) : y ∈ reach G x n :=
  mem_reach h.src h.dst h.adj

private theorem card_reach [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (x : V) (n : ℕ) : (reach G x n).card ≤ D ^ n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    refine card_le_one_iff.mpr ?_
    intro a b ha hb
    obtain ⟨_, p, hp, hpa, _⟩ := mem_filter.mp ha
    obtain ⟨_, q, hq, hqb, _⟩ := mem_filter.mp hb
    exact hpa.symm.trans (hp.trans (hq.symm.trans hqb))
  | succ n ih =>
    have hs : reach G x (n + 1) ⊆ (reach G x n).biUnion (fun v => G.neighborFinset v) := by
      intro y hy
      obtain ⟨_, p, hp, hpy, hadj⟩ := mem_filter.mp hy
      refine mem_biUnion.mpr ⟨p n, mem_reach hp rfl (fun i hi => hadj i (by omega)), ?_⟩
      rw [SimpleGraph.mem_neighborFinset, ← hpy]
      exact hadj _ (by omega)
    refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _ ∈ reach G x n, D := sum_le_sum fun v _ => by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hD _
      _ = (reach G x n).card * D := by simp
      _ ≤ _ := by rw [pow_succ]; gcongr

private theorem card_cover {α β : Type*} (s : Finset α) (b : Finset β) (R : α → β → Prop)
    [∀ a i, Decidable (R a i)] {M : ℕ}
    (h : ∀ a ∈ s, ∃ i ∈ b, R a i)
    (hb : ∀ i ∈ b, (s.filter fun a => R a i).card ≤ M) : s.card ≤ b.card * M := by
  classical
  have hs : s ⊆ b.biUnion (fun i => s.filter fun a => R a i) := by
    intro a ha
    obtain ⟨i, hi, hai⟩ := h a ha
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨ha, hai⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum hb).trans (by simp)))

private theorem card_fiber {α β : Type*} {s : Finset α} (f : α → β) (b : Finset β)
    {M : ℕ} (h : ∀ a ∈ s, f a ∈ b)
    (hb : ∀ (w : Finset α), w ⊆ s → ∀ i ∈ b, (∀ a ∈ w, f a = i) → w.card ≤ M) :
    s.card ≤ b.card * M := by
  classical
  apply card_cover s b (fun a i => f a = i) (fun a ha => ⟨_, h a ha, rfl⟩)
  exact fun i hi => hb _ (filter_subset _ _) i hi (fun a ha => (mem_filter.mp ha).2)

private theorem count_inc {α β : Type*} (s : Finset α) (b : Finset β) (R : α → β → Prop)
    [∀ a i, Decidable (R a i)] {L M : ℕ}
    (h : ∀ a ∈ s, L ≤ (b.filter (R a)).card)
    (hb : ∀ i ∈ b, (s.filter fun a => R a i).card ≤ M) : s.card * L ≤ b.card * M := by
  calc
    _ = ∑ _ ∈ s, L := by simp
    _ ≤ ∑ a ∈ s, (b.filter (R a)).card := sum_le_sum h
    _ = ∑ i ∈ b, (s.filter fun a => R a i).card := by simp only [card_filter]; exact sum_comm
    _ ≤ ∑ _ ∈ b, M := sum_le_sum hb
    _ = _ := by simp

private theorem card_hit [Fintype V] [DecidableRel G.Adj] {D r : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (hD1 : 1 ≤ D) (x : V) (T Y : Finset V)
    (h : ∀ y ∈ Y, ∃ p, Line G r x y ∅ p ∧ ∃ i, 0 < i ∧ i ≤ r ∧ p i ∈ T) :
    Y.card ≤ T.card * r * D ^ (r - 1) := by
  classical
  have hs : Y ⊆ (T ×ˢ range r).biUnion (fun zi => reach G zi.1 zi.2) := by
    intro y hy
    obtain ⟨p, hp, i, hi, hir, hT⟩ := h y hy
    exact mem_biUnion.mpr ⟨(p i, r - i), mem_product.mpr ⟨hT, mem_range.mpr (by omega)⟩,
      (hp.right (show i + (r - i) = r by omega)).mem⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ T ×ˢ range r, D ^ (r - 1) := by
      refine sum_le_sum fun zi hzi => ?_
      exact (card_reach hD _ _).trans (Nat.pow_le_pow_right hD1 (by
        have := mem_range.mp (mem_product.mp hzi).2; omega))
    _ = _ := by simp

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Short paths with many alternative routes

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {l B L r D P : ℕ} {x x' y y' : V} {Z : Finset V}

private theorem bridge [DecidableEq V] (h : Rich G l L x y) (h' : Rich G l L x' y')
    (hmid : Link G r y y' (insert x (insert x' Z))) (hxx : x ≠ x')
    (hy : y ∉ insert x' Z) (hy' : y' ∉ Z) (hyx : y' ≠ x)
    (hL : Z.card + r + l + 2 ≤ L) : Link G (l + (r + l)) x x' Z := by
  classical
  obtain ⟨p, hp⟩ := hmid
  obtain ⟨q, hq⟩ : Link G (r + l) y x' (insert x Z) := by
    have hp' : Line G r y y' (insert x' (insert x Z)) p := by rwa [insert_comm]
    apply hp'.join (h'.symm _ _) (by simp [hyx, hy'])
      (ne_of_mem_of_not_mem (mem_insert_self x' Z) hy).symm
    have h1 := card_insert_le x Z
    have h2 := card_union_le (insert x Z) (body r p)
    have h3 := body_size (n := r) p
    exact (card_insert_le _ _).trans (by omega)
  rw [Nat.add_comm l]
  apply Link.symm
  apply hq.rev.join (h.symm _ _) (fun e => hy (mem_insert_of_mem e)) hxx.symm
  refine (card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl (body_size _))) _).trans ?_
  omega

private theorem two_tails [Fintype V] [DecidableRel G.Adj] (hD : ∀ v, G.degree v ≤ D) (hD1 : 1 ≤ D)
    (hr : 0 < r) (w : V) (hw : w ∉ Z) (Y : Finset V)
    (hY : ∀ y ∈ Y, Link G r w y Z)
    (hbig : (Z.card + r) * r * D ^ (r - 1) < Y.card) :
    ∃ y ∈ Y, ∃ y' ∈ Y, y ∉ Z ∧ y' ∉ Z ∧ Link G (r + r) y y' Z := by
  classical
  have hex : ∀ T : Finset V, T.card ≤ Z.card + r →
      ∃ y ∈ Y, ∃ p, Line G r w y Z p ∧ ∀ i, 0 < i → i ≤ r → p i ∉ T := by
    intro T hT
    by_contra! hn
    refine hbig.not_ge ((card_hit hD hD1 w T Y ?_).trans (by gcongr))
    intro y hy
    obtain ⟨p, hp⟩ := hY _ hy
    exact ⟨p, hp.mono (empty_subset _), hn y hy p hp⟩
  obtain ⟨y, hy, p, hp, hpT⟩ := hex Z (by omega)
  let W := (Ioc 0 r).image p
  have hW : W.card ≤ r := card_image_le.trans (by simp)
  obtain ⟨z, hz, q, hq, hqT⟩ := hex (Z ∪ W) ((card_union_le _ _).trans (by omega))
  refine ⟨y, hy, z, hz, ?_, ?_, hp.rev.glue hq hw ?_⟩
  · rw [← hp.dst]; exact hpT _ hr le_rfl
  · rw [← hq.dst]; exact fun e => hqT _ hr le_rfl (mem_union_left _ e)
  · intro i j hi hj hj' e
    exact hqT j hj hj' (mem_union_right _ (mem_image.mpr
      ⟨r - i, mem_Ioc.mpr ⟨by omega, by omega⟩, e⟩))

open Classical in
private theorem many_splits [Fintype V] (h : Rich G l L x y)
    (hr : 0 < r) (hrl : r < l) {M : ℕ} (hL : Z.card + M ≤ L) :
    M ≤ ((reach G x (l - r)).filter fun w => w ∉ Z ∧ Link G r w y Z).card := by
  classical
  by_contra! hn
  let S := (reach G x (l - r)).filter fun w => w ∉ Z ∧ Link G r w y Z
  obtain ⟨p, hp⟩ := h (Z ∪ S) ((card_union_le _ _).trans (Nat.add_le_add_left hn.le _ |>.trans hL))
  have hw := hp.fresh (l - r) (by omega) (by omega)
  apply hw
  refine mem_union_right _ (mem_filter.mpr ⟨(hp.left (Nat.sub_le _ _)).mem,
    fun hz => hw (mem_union_left _ hz), ?_⟩)
  exact ⟨_, (hp.right (show l - r + r = l by omega)).mono subset_union_left⟩

private def budget (l B P : ℕ) := (B + 2 + l) * l * P + B + 4 * l + 5

private theorem common_rich [Fintype V] [DecidableRel G.Adj] (hD : ∀ v, G.degree v ≤ D)
    (hD1 : 1 ≤ D) (hl : 2 ≤ l) (hxx : x ≠ x') (Y : Finset V)
    (hY : ∀ y ∈ Y, Rich G l L x y ∧ Rich G l L x' y)
    (hbig : D ^ (l - 1) < Y.card * P) (hsize : B * P ≤ D) (hL : budget l B P ≤ L)
    (hrl : r < l) : Rich G (2 * (l + r)) B x x' := by
  classical
  unfold budget at hL
  intro Z hZ
  by_cases hr : r = 0
  · have hYbig : Z.card < Y.card := by
      by_contra! hn
      exact hbig.not_ge (((Nat.mul_le_mul_right P (hn.trans hZ)).trans hsize).trans
        (le_self_pow₀ hD1 (by omega)))
    obtain ⟨y, hy, hyZ⟩ := exists_mem_notMem_of_card_lt_card hYbig
    rw [hr, add_zero, two_mul]
    exact (hY _ hy).1.trans (hY _ hy).2.symm hyZ hZ hxx (by omega)
  have hr0 : 0 < r := by omega
  let W := insert x (insert x' Z)
  have hW : W.card ≤ B + 2 := (card_insert_le _ _).trans
    ((Nat.add_le_add_right (card_insert_le _ _) _).trans (by omega))
  let R := fun y w => w ∉ W ∧ Link G r w y W
  let M := (B + 2 + l) * l * P
  have hex : ∃ w ∈ reach G x (l - r),
      (W.card + r) * r * D ^ (r - 1) < (Y.filter fun y => R y w).card := by
    by_contra! hn
    have hc := count_inc Y (reach G x (l - r)) R (L := M)
      (fun y hy => many_splits (hY _ hy).1 hr0 hrl (by unfold M; omega)) hn
    have hm : 0 < (B + 2 + l) * l := by positivity
    apply (Nat.mul_lt_mul_of_pos_left hbig hm).not_ge
    calc
      _ = Y.card * M := by unfold M; ring
      _ ≤ _ := hc
      _ ≤ D ^ (l - r) * ((B + 2 + l) * l * D ^ (r - 1)) := by
        have ht := card_reach hD x (l - r)
        gcongr
      _ = _ := by
        rw [show l - 1 = l - r + (r - 1) by omega, pow_add]; ring
  obtain ⟨w, hw, hc⟩ := hex
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hc)
  have hn : w ∉ W := (mem_filter.mp hy).2.1
  obtain ⟨a, ha, b, hb, haW, hbW, hab⟩ := two_tails hD hD1 hr0 w hn _
    (fun _ h => (mem_filter.mp h).2.2) hc
  rw [show 2 * (l + r) = l + (r + r + l) by omega]
  apply bridge (hY a (mem_filter.mp ha).1).1 (hY b (mem_filter.mp hb).1).2 hab hxx
  · exact fun e => haW (mem_insert_of_mem e)
  · exact fun e => hbW (mem_insert_of_mem (mem_insert_of_mem e))
  · exact fun e => hbW (mem_insert.mpr (.inl e))
  · omega

private theorem chain (S : Finset V) (hx : x ∈ S) (hx' : x' ∈ S) (hxx : x ≠ x')
    (hl : 0 < l) (hR : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∀ r < l, Rich G (2 * (l + r)) L u v)
    {h : ℕ} (hh : l ≤ h) (hc : Z.card + 2 * h + 2 ≤ S.card)
    (hL : Z.card + 2 * h + 2 ≤ L) : Link G (2 * h) x x' Z := by
  classical
  induction h using Nat.strong_induction_on generalizing x Z with
  | ind h ih =>
    by_cases hs : h < l + l
    · have e := hR x hx x' hx' hxx (h - l) (by omega) Z (by omega)
      rwa [show l + (h - l) = h by omega] at e
    have hc' : (insert x (insert x' Z)).card < S.card := by
      have h1 := card_insert_le x (insert x' Z)
      have h2 := card_insert_le x' Z
      omega
    obtain ⟨w, hw, hwZ⟩ := exists_mem_notMem_of_card_lt_card hc'
    simp only [mem_insert, not_or] at hwZ
    obtain ⟨p, hp⟩ := hR x hx w hw (Ne.symm hwZ.1) 0 hl (insert x' Z)
      ((card_insert_le _ _).trans (by omega))
    rw [add_zero] at hp
    let A := insert x (Z ∪ body (2 * l) p)
    have hbody : (body (2 * l) p).card ≤ 2 * l - 1 := by
      unfold body; exact card_image_le.trans (by simp)
    have hA : A.card ≤ Z.card + (2 * l - 1) + 1 := (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add le_rfl hbody)) _)
    have hq := ih (h - l) (by omega) (x := w) (Z := A) hw hwZ.2.1 (by omega) (by omega) (by omega)
    rw [show 2 * h = 2 * l + 2 * (h - l) by omega]
    exact hp.join hq hwZ.2.2 hxx

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Clique-free relations and finite Ramsey bounds

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {α β : Type} {R : α → α → Prop} {t : ℕ}

private def Free (t : ℕ) (R : α → α → Prop) : Prop :=
  ∀ S : Finset α, t ≤ S.card → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y) → False

open Classical in
private noncomputable def misses (R : α → α → Prop) (S : Finset α) :=
  (S ×ˢ S).filter fun p => ¬ R p.1 p.2

private theorem misses_mono {S T : Finset α} (h : S ⊆ T) : misses R S ⊆ misses R T := by
  classical
  exact filter_subset_filter _ (product_subset_product h h)

private theorem density_on (hs : ∀ x y, R x y → R y x) (hn : ∀ x, ¬ R x x) (S : Finset α)
    (hf : ∀ U : Finset α, U ⊆ S → t ≤ U.card →
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R a b) → False) :
    S.card ^ 2 ≤ 4 ^ t * (misses R S).card := by
  classical
  induction t generalizing S with
  | zero => exact (hf ∅ (empty_subset _) le_rfl (by simp)).elim
  | succ t ih =>
    by_cases h : ∃ x ∈ S, S.card ≤ 2 * (S.filter (R x)).card
    · obtain ⟨x, hx, ht⟩ := h
      let T := S.filter (R x)
      have hg : ∀ U : Finset α, U ⊆ T → t ≤ U.card →
          (∀ a ∈ U, ∀ b ∈ U, a ≠ b → R a b) → False := by
        intro U hU hu hc
        have hxU : x ∉ U := fun e => hn _ (mem_filter.mp (hU e)).2
        apply hf (insert x U) (insert_subset hx (hU.trans (filter_subset _ _)))
          (by rw [card_insert_of_notMem hxU]; omega)
        intro a ha b hb hab
        rcases mem_insert.mp ha with e | ha' <;> rcases mem_insert.mp hb with f | hb'
        · exact (hab (e.trans f.symm)).elim
        · rw [e]; exact (mem_filter.mp (hU hb')).2
        · rw [f]; exact hs _ _ (mem_filter.mp (hU ha')).2
        · exact hc _ ha' _ hb' hab
      have hsub : misses R T ⊆ misses R S := misses_mono (filter_subset _ _)
      have hsq := ih T hg
      calc
        _ ≤ (2 * T.card) ^ 2 := Nat.pow_le_pow_left ht _
        _ = 4 * T.card ^ 2 := by ring
        _ ≤ 4 * (4 ^ t * (misses R S).card) :=
          Nat.mul_le_mul_left _ (hsq.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))
        _ = _ := by ring
    · push Not at h
      have hc : (misses R S).card = ∑ x ∈ S, (S.filter fun y => ¬ R x y).card := by
        simp only [misses, card_filter, sum_product]
      have hle : S.card ^ 2 ≤ 2 * (misses R S).card := by
        rw [hc, mul_sum, sq, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun x hx => by
          have := card_filter_add_card_filter_not (s := S) (R x)
          have := h x hx
          omega
      have h4 : 2 ≤ 4 ^ (t + 1) := (by decide : 2 ≤ 4 ^ 1).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      exact hle.trans (Nat.mul_le_mul_right _ h4)

private theorem Free.density (hf : Free t R) (hs : ∀ x y, R x y → R y x) (hn : ∀ x, ¬ R x x)
    (S : Finset α) : S.card ^ 2 ≤ 4 ^ t * (misses R S).card :=
  density_on hs hn S (fun U _ => hf U)

private theorem Free.pull (hf : Free t R) (hn : ∀ x, ¬ R x x) (f : β → α) :
    Free t (fun a b => R (f a) (f b)) := by
  classical
  intro S hS hR
  have hi : Set.InjOn f S := by
    intro x hx y hy he
    by_contra e
    have h : R (f x) (f y) := hR _ hx _ hy e
    rw [he] at h; exact hn _ h
  apply hf (S.image f) (by rwa [card_image_of_injOn hi])
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  exact hR a ha b hb (fun e => hxy (congrArg f e))

private theorem ramsey_aux {c : ℕ} (hc : 0 < c) (R : ℕ → α → α → Prop)
    (hs : ∀ i, ∀ x y, R i x y → R i y x) (hn : ∀ i, ∀ x, ¬ R i x x)
    (a : ℕ → ℕ) (S : Finset α)
    (hf : ∀ i < c, ∀ U : Finset α, U ⊆ S → a i ≤ U.card →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → R i x y) → False)
    (hall : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i < c, R i x y) :
    S.card < (c + 1) ^ (∑ i ∈ range c, a i) := by
  classical
  generalize he : (∑ i ∈ range c, a i) = m
  induction m generalizing S a with
  | zero =>
    have h0 := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hc)
    exact (hf 0 hc ∅ (empty_subset _) (by rw [he] at h0; exact h0) (by simp)).elim
  | succ m ih =>
    by_cases hem : S.Nonempty
    · obtain ⟨x, hx⟩ := hem
      let T := fun i => S.filter (R i x)
      have hT : ∀ i ∈ range c, (T i).card < (c + 1) ^ m := by
        intro i hi
        let b := fun j => a j - if j = i then 1 else 0
        have hpos : 0 < a i := by
          by_contra! h
          exact hf i (mem_range.mp hi) ∅ (empty_subset _) (by simp [h]) (by simp)
        have hsum : (∑ j ∈ range c, b j) = m := by
          have h1 : ∑ j ∈ range c, a j = ∑ j ∈ range c, (b j + if j = i then 1 else 0) := by
            refine sum_congr rfl fun j _ => ?_
            unfold b; split_ifs with h <;> first | subst j; omega | omega
          rw [sum_add_distrib, sum_ite_eq' _ i, ite_eq_left hi] at h1
          omega
        apply ih b (T i) _ _ hsum
        · intro j hj U hU hu hcl
          have hsub : U ⊆ S := hU.trans (filter_subset _ _)
          by_cases hji : j = i
          · subst j
            have hxu : x ∉ U := fun e => hn i x (mem_filter.mp (hU e)).2
            apply hf i hj (insert x U) (insert_subset hx hsub)
            · rw [card_insert_of_notMem hxu]; simp [b] at hu; omega
            intro a ha d hd had
            rcases mem_insert.mp ha with e | ha' <;> rcases mem_insert.mp hd with f | hd'
            · exact (had (e.trans f.symm)).elim
            · rw [e]; exact (mem_filter.mp (hU hd')).2
            · rw [f]; exact hs _ _ _ (mem_filter.mp (hU ha')).2
            · exact hcl _ ha' _ hd' had
          · exact hf _ hj U hsub (by simpa [b, hji] using hu) hcl
        · exact fun y hy z hz => hall _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1
      have hcov : S.erase x ⊆ (range c).biUnion T := by
        intro y hy
        obtain ⟨hne, hy⟩ := mem_erase.mp hy
        obtain ⟨i, hi, hw⟩ := hall x hx y hy (Ne.symm hne)
        exact mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hy, hw⟩⟩
      have hl : (S.erase x).card < c * (c + 1) ^ m := by
        refine (card_le_card hcov).trans_lt (card_biUnion_le.trans_lt ?_)
        have he' : (range c).Nonempty := ⟨0, mem_range.mpr hc⟩
        simpa using sum_lt_sum_of_nonempty he' hT
      rw [card_erase_of_mem hx] at hl
      rw [pow_succ', add_mul, one_mul]
      have : 0 < (c + 1) ^ m := by positivity
      omega
    · rw [not_nonempty_iff_eq_empty.mp hem, card_empty]; positivity

private theorem Free.any {c : ℕ} (hf : Free t R) (hs : ∀ x y, R x y → R y x)
    (hn : ∀ x, ¬ R x x) (hc : 0 < c) (f : ℕ → β → α) :
    Free ((c + 1) ^ (c * t)) (fun x y => ∃ i < c, R (f i x) (f i y)) := by
  intro S hS hall
  have hl := ramsey_aux hc (fun i x y => R (f i x) (f i y)) (fun _ _ _ => hs _ _)
    (fun _ _ => hn _) (fun _ => t) S (fun i _ U _ => hf.pull hn (f i) U) hall
  exact hS.not_gt (by simpa using hl)

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- A bound on incidences with many common partners

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {l B L D P t h H J : ℕ}

open Classical in
private noncomputable def rows (A : Finset V) (R : V → V → Prop) (y : V) :=
  A.filter fun x => R x y

open Classical in
private noncomputable def both (Y : Finset V) (R : V → V → Prop) (x z : V) :=
  Y.filter fun y => R x y ∧ R z y

private theorem incidence (A Y : Finset V) (R F : V → V → Prop) (hs : ∀ x y, F x y → F y x)
    (hn : ∀ x, ¬ F x x) (hf : Free t F)
    (hA : A.card ≤ D) (hY : Y.card ≤ H) (hPD : P ≤ D)
    (hsmall : ∀ x z, x ≠ z → ¬ F x z → (both Y R x z).card * P ≤ H) :
    (∑ y ∈ Y, (rows A R y).card) ^ 2 * P ≤ 4 ^ t * 2 * (D * H) ^ 2 := by
  classical
  let M := misses F A
  have hm : ∀ y, misses F (rows A R y) = M.filter fun p => R p.1 y ∧ R p.2 y := by
    intro y
    ext p
    simp only [M, misses, rows, mem_filter, mem_product]; tauto
  have hsub : M ⊆ A ×ˢ A := filter_subset _ _
  have he : ∑ y ∈ Y, (misses F (rows A R y)).card = ∑ p ∈ M, (both Y R p.1 p.2).card := by
    simp only [hm, both, card_filter]
    exact sum_comm
  have hsum : (∑ p ∈ M, (both Y R p.1 p.2).card) * P ≤ 2 * D ^ 2 * H := by
    have hdiag : (M.filter fun p => p.1 = p.2).card ≤ D := by
      refine le_trans (card_le_card (t := A.image fun x => (x, x)) ?_) (card_image_le.trans hA)
      intro p hp
      obtain ⟨hp, heq⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨_, (mem_product.mp (hsub hp)).1, Prod.ext rfl heq⟩
    have hM : M.card ≤ D ^ 2 := (card_le_card hsub).trans (by rw [card_product, sq]; gcongr)
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ M, (H + if p.1 = p.2 then H * P else 0) := by
        refine sum_le_sum fun p hp => ?_
        split_ifs with e
        · exact (Nat.mul_le_mul_right P ((card_le_card (filter_subset _ _)).trans hY)).trans
            (Nat.le_add_left _ _)
        · rw [add_zero]; exact hsmall _ _ e (mem_filter.mp hp).2
      _ = M.card * H + (M.filter fun p => p.1 = p.2).card * (H * P) := by
        rw [sum_add_distrib, ← sum_filter]; simp
      _ ≤ D ^ 2 * H + D * (H * D) := by gcongr
      _ = _ := by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := Y) (f := fun y => (rows A R y).card)
  calc
    _ ≤ Y.card * (∑ y ∈ Y, (rows A R y).card ^ 2) * P := Nat.mul_le_mul_right _ hcs
    _ ≤ H * (∑ y ∈ Y, 4 ^ t * (misses F (rows A R y)).card) * P := by
      gcongr with y; exact hf.density hs hn _
    _ = H * 4 ^ t * ((∑ p ∈ M, (both Y R p.1 p.2).card) * P) := by
      rw [← mul_sum, he]; ring
    _ ≤ H * 4 ^ t * (2 * D ^ 2 * H) := by gcongr
    _ = _ := by ring

private def overlap (t J : ℕ) := 4 ^ t * 2 * J ^ 2

private theorem short_rows [Fintype V] [DecidableRel G.Adj] (hD : ∀ v, G.degree v ≤ D)
    (hD1 : 1 ≤ D) (hl : 2 ≤ l) (hlh : l ≤ h) (hf : Free t (Rich G (2 * h) B))
    (hT : B + 2 * h + 2 ≤ t) (hsize : t * overlap t J ≤ D)
    (hL : budget l t (overlap t J) ≤ L) (z : V) :
    (∑ y ∈ reach G z (l - 1), (rows (G.neighborFinset z) (Rich G l L) y).card) * J ≤ D ^ l := by
  classical
  let Y := reach G z (l - 1)
  let R := Rich G l L
  let F := fun x x' => x ≠ x' ∧ D ^ (l - 1) < (both Y R x x').card * overlap t J
  have hs : ∀ x y, F x y → F y x := by
    intro x y he
    refine ⟨Ne.symm he.1, ?_⟩
    rw [show both Y R y x = both Y R x y by ext; simp [both, and_comm]]
    exact he.2
  have hFree : Free t F := by
    intro S hS hcl
    apply hf S hS
    intro x hx y hy hxy Z hZ
    apply chain (l := l) (L := t) S hx hy hxy (by omega) _ hlh (by omega) (by omega)
    intro u hu v hv huv r hr
    have hF := hcl u hu v hv huv
    exact common_rich hD hD1 hl huv (both Y R u v) (fun y h => (mem_filter.mp h).2)
      hF.2 hsize hL hr
  have hPD : overlap t J ≤ D := (Nat.le_mul_of_pos_left _ (by omega : 0 < t)).trans hsize
  have hi := incidence (G.neighborFinset z) Y R F hs (fun _ h => h.1 rfl) hFree
    ((G.card_neighborFinset_eq_degree z).le.trans (hD z)) (card_reach hD z (l - 1)) hPD
    (fun x y hne hn => le_of_not_gt (fun e => hn ⟨hne, e⟩))
  unfold overlap at hi
  rw [show D * D ^ (l - 1) = D ^ l by rw [← pow_succ', Nat.sub_add_cancel (by omega)]] at hi
  rw [← mul_assoc, mul_comm _ (4 ^ t * 2), mul_assoc, ← mul_pow] at hi
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
    (Nat.le_of_mul_le_mul_left hi (by positivity))

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Long subpaths and symmetric pairs of vertices

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {k l a b i j L B : ℕ} {p : ℕ → V}

private def Simple (G : SimpleGraph V) (k : ℕ) (p : ℕ → V) : Prop :=
  Line G k (p 0) (p k) ∅ p

private theorem Simple.out (hp : Simple G k p) : Line G k (p 0) (p k) ∅ p := hp

private theorem Simple.ne (hp : Simple G k p) (h : i < j) (hj : j ≤ k) : p i ≠ p j :=
  fun e => h.ne (hp.out.inj i j (h.le.trans hj) hj e)

private theorem rethread (hp : Simple G k p) (Z : Finset V)
    (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b) (hb : b ≤ k)
    (hleft : ∀ u, u ≤ i → p u ∉ Z) (hright : ∀ u, j ≤ u → u ≤ k → p u ∉ Z)
    (hr : Rich G l L (p a) (p b)) (hL : Z.card + (i - a) + (b - j) + 2 ≤ L) :
    Link G (i - a + (b - j + l)) (p i) (p j) Z := by
  classical
  let q := fun u => p (a + (i - a - u))
  let w := fun u => p (j + u)
  have hl : Line G (i - a) (p i) (p a) (insert (p j) Z) q := by
    have h := (hp.out.part (show a + (i - a) ≤ k by omega)).rev
    rw [Nat.add_sub_of_le hai] at h
    refine { h with fresh := ?_ }
    intro u hu hu'
    simp only [mem_insert, not_or]
    exact ⟨hp.ne (by omega) (by omega), hleft _ (by omega)⟩
  let W := insert (p i) (Z ∪ body (i - a) q)
  have hs : ∀ u, j ≤ u → u ≤ k → p u ∉ insert (p a) W := by
    intro u hu huk he
    simp only [W, mem_insert, mem_union] at he
    rcases he with e | e | e | e
    · exact hp.ne (i := a) (by omega) huk e.symm
    · exact hp.ne (i := i) (by omega) huk e.symm
    · exact hright _ hu huk e
    · obtain ⟨v, _, hv⟩ := mem_image.mp e
      exact hp.ne (i := a + (i - a - v)) (by omega) huk hv
  have hw : Line G (b - j) (p j) (p b) (insert (p a) W) w := by
    have h := hp.out.part (show j + (b - j) ≤ k by omega)
    rw [Nat.add_sub_of_le hjb] at h
    exact { h with fresh := fun u _ hu => hs (j + u) (by omega) (by omega) }
  apply hl.join _ (hleft _ hai) (hp.ne hij (by omega))
  apply Link.symm
  apply hw.join (hr.symm _ _) (fun e => hs b hjb hb (mem_insert_of_mem e))
    (hp.ne (i := a) (j := j) (by omega) (by omega)).symm
  have hW : W.card ≤ Z.card + (i - a) + 1 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add le_rfl (body_size _))) _)
  refine (card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add hW (body_size _))) _).trans ?_
  omega

private structure Clean (G : SimpleGraph V) (k B : ℕ) (p : ℕ → V) : Prop where
  simple : Simple G k p
  blocked : ∀ j, k < 2 * j → j ≤ k → ∃ Z : Finset V, Z.card ≤ B ∧
    ¬ Link G k (p (k - j)) (p j) Z ∧ (∀ u, u ≤ k - j → p u ∉ Z) ∧
      (∀ u, j ≤ u → u ≤ k → p u ∉ Z)

private theorem Clean.not_rich (h : Clean G k B p) (hl : k < 2 * l) (hab : a + l = b)
    (hb : b ≤ k) (hL : B + k + 2 ≤ L) : ¬ Rich G l L (p a) (p b) := by
  intro hr
  obtain ⟨Z, hZ, hn, hx, hy⟩ := h.blocked l hl (by omega)
  have he := rethread (i := k - l) (j := l) h.simple Z (by omega) (by omega) (by omega) hb
    hx hy hr (by omega)
  rw [show k - l - a + (b - l + l) = k by omega] at he
  exact hn he

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Counting restrictions of walks

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {k a b i M N D : ℕ} {s t : Finset (ℕ → V)}
  {p q : ℕ → V} {x y : V}

private def clip (a b : ℕ) (p : ℕ → V) := fun j => p (max a (min j b))

private theorem clip_at (h : clip a b p = clip a b q) (hi : a ≤ i) (hj : i ≤ b) : p i = q i := by
  simpa [clip, min_eq_left hj, max_eq_right hi] using congrFun h i

private theorem clip_eq (hab : a ≤ b) (h : ∀ j, a ≤ j → j ≤ b → p j = q j) :
    clip a b p = clip a b q := funext fun _ => h _ (by omega) (by omega)

open Classical in
private def Span (s : Finset (ℕ → V)) (a b M : ℕ) : Prop := (s.image (clip a b)).card ≤ M

private def Sep (s : Finset (ℕ → V)) (k : ℕ) : Prop :=
  Set.InjOn (clip (V := V) 0 k) (↑s : Set (ℕ → V))

private theorem Span.card (h : Span s 0 k M) (hs : Sep s k) : s.card ≤ M := by
  classical
  unfold Span at h
  unfold Sep at hs
  rwa [card_image_of_injOn hs] at h

private theorem Span.mono (h : Span s a b M) (hst : t ⊆ s) : Span t a b M := by
  classical
  exact (card_le_card (image_mono _ hst)).trans h

private theorem Span.le (h : Span s a b M) (hm : M ≤ N) : Span s a b N := le_trans h hm

private theorem span_one (hab : a ≤ b) (h : ∀ p ∈ s, ∀ q ∈ s, ∀ j, a ≤ j → j ≤ b → p j = q j) :
    Span s a b 1 := by
  classical
  unfold Span
  refine card_le_one_iff.mpr ?_
  intro u v hu hv
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
  exact clip_eq hab (h _ hp _ hq)

private theorem span_edge (hab : a ≤ b) (hba : b ≤ a + 1)
    (hx : ∀ p ∈ s, p a = x) (hy : ∀ p ∈ s, p b = y) : Span s a b 1 := by
  refine span_one hab fun p hp q hq j hj hj' => ?_
  rcases (show j = a ∨ j = b by omega) with rfl | rfl
  · exact (hx _ hp).trans (hx _ hq).symm
  · exact (hy _ hp).trans (hy _ hq).symm

private theorem Span.join (h : Span s a i M) (g : Span s i b N) (hai : a ≤ i) (hib : i ≤ b) :
    Span s a b (M * N) := by
  classical
  let f := fun z : (ℕ → V) × (ℕ → V) => clip a b (fun j => if j ≤ i then z.1 j else z.2 j)
  have hs : s.image (clip a b) ⊆ ((s.image (clip a i)) ×ˢ (s.image (clip i b))).image f := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨(clip a i p, clip i b p), mem_product.mpr
      ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩, clip_eq (hai.trans hib) ?_⟩
    intro j hj hj'
    by_cases hji : j ≤ i
    · simp [clip, hji, max_eq_right hj]
    · simp [clip, hji, max_eq_right (le_of_not_ge hji), min_eq_left hj']
  exact (card_le_card hs).trans (card_image_le.trans
    (by rw [card_product]; exact Nat.mul_le_mul h g))

private theorem span_cover {α : Type} (T : Finset α) (R : (ℕ → V) → α → Prop)
    (hc : ∀ p ∈ s, ∃ x ∈ T, R p x)
    (hs : ∀ x ∈ T, ∀ u ⊆ s, (∀ p ∈ u, R p x) → Span u a b M) :
    Span s a b (T.card * M) := by
  classical
  let F := fun x => (s.filter (fun p => R p x)).image (clip a b)
  have hsub : s.image (clip a b) ⊆ T.biUnion F := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨x, hx, he⟩ := hc p hp
    exact mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ (mem_filter.mpr ⟨hp, he⟩)⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ T, M := sum_le_sum fun x hx => hs x hx _ (filter_subset _ _)
      (fun p hp => (mem_filter.mp hp).2)
    _ = _ := by simp

private theorem span_split (h : Span s a i M) (hai : a ≤ i) (hib : i ≤ b)
    (g : ∀ u ⊆ s, ∀ p ∈ s, (∀ q ∈ u, clip a i q = clip a i p) → Span u i b N) :
    Span s a b (M * N) := by
  classical
  refine (span_cover (s := s) (s.image (clip a i)) (fun p x => clip a i p = x)
    (M := N) (a := a) (b := b) (fun p hp => ⟨_, mem_image_of_mem _ hp, rfl⟩) ?_).le
      (Nat.mul_le_mul_right _ h)
  intro x hx u hu he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  have h1 : Span u a i 1 := span_one hai (fun q hq r hr _ h1 h2 =>
    clip_at ((he q hq).trans (he r hr).symm) h1 h2)
  simpa using h1.join (g _ hu _ hp he) hai hib

private def Walks (G : SimpleGraph V) (k : ℕ) (s : Finset (ℕ → V)) : Prop :=
  ∀ p ∈ s, ∀ i, i < k → G.Adj (p i) (p (i + 1))

private theorem Walks.mono (h : Walks G k s) (ht : t ⊆ s) : Walks G k t := fun p hp => h p (ht hp)

section
variable [Fintype V] [DecidableRel G.Adj] (hD : ∀ v, G.degree v ≤ D)
include hD

private theorem span_forward (hw : Walks G k s) (hab : a ≤ b) (hb : b ≤ k) (hx : ∀ p ∈ s, p a = x) :
    Span s a b (D ^ (b - a)) := by
  classical
  induction b, hab using Nat.le_induction generalizing s x with
  | base => simpa using span_edge le_rfl (by omega) hx hx
  | succ b hab ih =>
    have hh := ih hw (by omega) hx
    rw [show b + 1 - a = b - a + 1 by omega, pow_succ]
    apply span_split hh hab (by omega)
    intro u hu p hp he
    refine (span_cover (s := u) (a := b) (b := b + 1) (M := 1) (G.neighborFinset (p b))
      (fun q y => q (b + 1) = y) ?_ ?_).le (by simp [hD])
    · intro q hq
      refine ⟨_, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, ← clip_at (he q hq) hab le_rfl]
      exact hw _ (hu hq) b hb
    · intro y _ v hv hv'
      exact span_edge (by omega) le_rfl (fun q hq => clip_at (he q (hv hq)) hab le_rfl) hv'

private theorem span_backward (hw : Walks G k s) (hab : a ≤ b) (hb : b ≤ k)
    (hx : ∀ p ∈ s, p b = x) :
    Span s a b (D ^ (b - a)) := by
  classical
  induction b, hab using Nat.le_induction generalizing s x with
  | base => simpa using span_edge le_rfl (by omega) hx hx
  | succ b hab ih =>
    rw [show b + 1 - a = b - a + 1 by omega, pow_succ']
    refine (span_cover (s := s) (a := a) (b := b + 1) (M := D ^ (b - a)) (G.neighborFinset x)
      (fun q y => q b = y) ?_ ?_).le (Nat.mul_le_mul_right _ (by simp [hD]))
    · intro q hq
      refine ⟨_, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, ← hx _ hq]
      exact (hw _ hq b hb).symm
    · intro y _ u hu hy
      have hf := ih (hw.mono hu) (by omega) hy
      simpa using hf.join (span_edge (by omega) le_rfl hy (fun q hq => hx q (hu hq))) hab
        (by omega)

private theorem span_extend (hw : Walks G k s) (hab : a ≤ b) (hb : b ≤ k)
    (hx : ∀ p ∈ s, p a = x) (hy : ∀ p ∈ s, p b = y) (h : Span s a b M) :
    Span s 0 k (M * D ^ (k - (b - a))) := by
  have h1 := span_backward hD hw (Nat.zero_le a) (hab.trans hb) hx
  have h2 := span_forward hD hw hb le_rfl hy
  have hh := (h1.join h (Nat.zero_le a) hab).join h2 (Nat.zero_le b) hb
  rw [Nat.sub_zero, mul_comm _ M, mul_assoc, ← pow_add,
    show a + (k - b) = k - (b - a) by omega] at hh
  exact hh

end

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Path multiplicities

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {k h l a b B L M N D J t : ℕ}
  {s u : Finset (ℕ → V)} {x y : V}

private def Light (s : Finset (ℕ → V)) (k l M : ℕ) : Prop :=
  ∀ a b, a ≤ b → b ≤ k → b - a ≤ l → ∀ u ⊆ s, ∀ x y : V,
    (∀ p ∈ u, p a = x) → (∀ p ∈ u, p b = y) → Span u a b M

private theorem Light.mono (hs : Light s k l M) (hu : u ⊆ s) (hM : M ≤ N) : Light u k l N :=
  fun a b ha hb h v hv x y hx hy => (hs a b ha hb h v (hv.trans hu) x y hx hy).le hM

private theorem light_one (s : Finset (ℕ → V)) (k : ℕ) : Light s k 1 1 := by
  intro a b ha _ hl u _ x y hx hy
  exact span_edge ha (by omega) hx hy

private theorem Sep.mono (hs : Sep s k) (hu : u ⊆ s) : Sep u k :=
  Set.InjOn.mono (show (u : Set (ℕ → V)) ⊆ s from hu) hs

private theorem walks_of_clean (hs : ∀ p ∈ s, Clean G k B p) : Walks G k s :=
  fun p hp => (hs p hp).simple.out.adj

private theorem span_block (h : Light s k l M) (hs : ∀ p ∈ s, Simple G k p)
    (hab : a + (l + 1) = b) (hb : b ≤ k)
    (hx : ∀ p ∈ s, p a = x) (hy : ∀ p ∈ s, p b = y)
    (hn : ¬ Rich G (l + 1) L x y) : Span s a b ((k + 1) * L * (M * M)) := by
  classical
  unfold Rich at hn
  push Not at hn
  obtain ⟨Z, hZ, hn⟩ := hn
  let T := range (k + 1) ×ˢ Z
  have hT : T.card ≤ (k + 1) * L := by simp [T, Nat.mul_le_mul_left _ hZ]
  refine (span_cover (s := s) (M := M * M) (a := a) (b := b) T
    (fun p e => a < e.1 ∧ e.1 < b ∧ p e.1 = e.2) ?_ ?_).le (Nat.mul_le_mul_right _ hT)
  · intro p hp
    have hq := (hs p hp).out.part (show a + (l + 1) ≤ k by omega)
    rw [hab, hx _ hp, hy _ hp] at hq
    by_contra! hh
    apply hn
    refine ⟨_, {hq with fresh := ?_}⟩
    intro i hi hi' hm
    exact hh (a + i, p (a + i)) (mem_product.mpr ⟨mem_range.mpr (by omega), hm⟩)
      (by dsimp; omega) (by dsimp; omega) rfl
  · intro e _ u hu he
    by_cases hnu : u.Nonempty
    · obtain ⟨q, hq⟩ := hnu
      obtain ⟨h1, h2, _⟩ := he q hq
      have hz := fun p hp => (he p hp).2.2
      exact (h a e.1 (by omega) (by omega) (by omega) u hu x e.2
        (fun p hp => hx _ (hu hp)) hz).join
        (h e.1 b (by omega) hb (by omega) u hu e.2 y hz (fun p hp => hy _ (hu hp)))
          h1.le h2.le
    · simp [Span, not_nonempty_iff_eq_empty.mp hnu]

private theorem card_split {α β : Type} {s : Finset α} (f : α → β) (T : Finset β) (M : β → ℕ)
    (h : ∀ a ∈ s, f a ∈ T)
    (hg : ∀ y ∈ T, ∀ u ⊆ s, (∀ p ∈ u, f p = y) → u.card ≤ M y) :
    s.card ≤ ∑ y ∈ T, M y := by
  classical
  have e : s ⊆ T.biUnion (fun y => s.filter fun a => f a = y) := by
    intro a ha
    exact mem_biUnion.mpr ⟨_, h a ha, mem_filter.mpr ⟨ha, rfl⟩⟩
  refine (card_le_card e).trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun y hy => hg y hy _ (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2)

private theorem rich_bound [Fintype V] [DecidableRel G.Adj] (hD : ∀ v, G.degree v ≤ D)
    (hD1 : 1 ≤ D) (hsep : Sep s k) (hs : ∀ p ∈ s, Clean G k B p)
    (hm : Light s k l M) (hl : 1 ≤ l) (ha : a + (l + 1) ≤ k)
    (hk : k = 2 * h) (hf : Free t (Rich G k B)) (hT : B + k + 2 ≤ t)
    (hsize : t * overlap t J ≤ D) (hL : budget (l + 1) t (overlap t J) ≤ L)
    (hr : ∀ p ∈ s, Rich G (l + 1) L (p a) (p (a + (l + 1)))) :
    s.card * J ≤ Fintype.card V * D ^ k * M := by
  classical
  by_cases hh : h < l + 1
  · have hem : s = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      exact (hs p hp).not_rich (by omega) rfl ha (by unfold budget at hL; omega) (hr p hp))
    simp [hem]
  let b := a + (l + 1)
  have he : a + 1 + l = b := by unfold b; omega
  have hb : b ≤ k := ha
  let R := Rich G (l + 1) L
  let S := fun z => reach G z l
  let A := fun z y => rows (G.neighborFinset z) R y
  let C := fun z => ∑ y ∈ S z, (A z y).card
  have hC : ∀ z, C z * J ≤ D ^ (l + 1) := by
    intro z
    subst k
    exact short_rows hD hD1 (by omega) (by omega) hf hT hsize hL z
  let W := M * D ^ (k - (l + 1))
  have hw := walks_of_clean hs
  have hc : s.card ≤ ∑ z : V, C z * W := by
    refine card_split (fun p => p (a + 1)) univ (fun z => C z * W) (fun _ _ => mem_univ _) ?_
    intro z _ u hu hz
    unfold C; rw [sum_mul]
    refine card_split (fun p => p b) (S z) (fun y => (A z y).card * W) ?_ ?_
    · intro p hp
      have hq := (hs p (hu hp)).simple.out.part (show a + 1 + l ≤ k by omega)
      rw [he, hz p hp] at hq
      exact hq.mem
    intro y hy v hv hvy
    apply card_fiber (fun p => p a) (A z y)
    · intro p hp
      have hpu := hv hp
      have hps := hu hpu
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset, ← hz _ hpu]; exact (hw p hps a (by omega)).symm
      · rw [← hvy _ hp]; exact hr p hps
    intro w hW x hx hx'
    have hws := hW.trans (hv.trans hu)
    have hz' := fun p hp => hz p (hv (hW hp))
    have hy' := fun p hp => hvy p (hW hp)
    have h1 := span_edge (by omega : a ≤ a + 1) le_rfl hx' hz'
    have h2 := hm (a + 1) b (by omega) hb (by omega) w hws z y hz' hy'
    have h3 := span_extend hD (hw.mono hws) (by omega : a ≤ b) hb hx' hy'
      (h1.join h2 (by omega) (by omega))
    rw [one_mul, show b - a = l + 1 by omega] at h3
    exact h3.card (hsep.mono hws)
  calc
    _ ≤ (∑ z : V, C z * W) * J := Nat.mul_le_mul_right _ hc
    _ = ∑ z : V, C z * J * W := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ _ : V, D ^ (l + 1) * W := sum_le_sum fun z _ => Nat.mul_le_mul_right _ (hC z)
    _ = _ := by
      simp only [W, sum_const, card_univ, smul_eq_mul]
      rw [← mul_assoc (D ^ _) M, mul_right_comm (D ^ _) M, ← pow_add,
        Nat.add_sub_of_le (show l + 1 ≤ k by omega), mul_assoc]

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Polynomial bounds for thinning a family of paths

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

private def Poly (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ q : ℕ, 2 ≤ q → f q ≤ q ^ e

namespace Poly
variable {f g : ℕ → ℕ}

private theorem const (n : ℕ) : Poly (fun _ => n) :=
  ⟨n, fun _ h => (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left h _)⟩

private theorem var : Poly (fun q => q) := ⟨1, fun _ _ => by simp⟩

private theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun q => f q * g q) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨e + d, fun q h => by rw [pow_add]; exact Nat.mul_le_mul (he _ h) (hd _ h)⟩

private theorem add (hf : Poly f) (hg : Poly g) : Poly (fun q => f q + g q) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨e + d + 1, fun q h => ?_⟩
  have h1 : 1 ≤ q := by omega
  rw [pow_succ]
  calc
    _ ≤ q ^ (e + d) + q ^ (e + d) := Nat.add_le_add
      ((he _ h).trans (Nat.pow_le_pow_right h1 (by omega)))
      ((hd _ h).trans (Nat.pow_le_pow_right h1 (by omega)))
    _ ≤ _ := by rw [← mul_two]; gcongr

private theorem pow (hf : Poly f) (n : ℕ) : Poly (fun q => f q ^ n) := by
  obtain ⟨e, he⟩ := hf
  exact ⟨e * n, fun q h => by rw [pow_mul]; exact Nat.pow_le_pow_left (he _ h) _⟩

private theorem comp (hf : Poly f) (hg : Poly g) : Poly (fun q => f (g q + 2)) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨d, hd⟩ := (hg.add (const 2)).pow e
  exact ⟨d, fun q h => (he _ (by omega)).trans (hd q h)⟩

end Poly

variable {V : Type} {G : SimpleGraph V} {k h l B L M D J t : ℕ}
  {s : Finset (ℕ → V)}

open Classical in
private noncomputable def richSet (G : SimpleGraph V) (s : Finset (ℕ → V)) (l L a : ℕ) :=
  s.filter fun p => Rich G l L (p a) (p (a + l))

private theorem thin_step [Fintype V] [DecidableRel G.Adj] (hD : ∀ v, G.degree v ≤ D)
    (hD1 : 1 ≤ D) (hsep : Sep s k) (hs : ∀ p ∈ s, Clean G k B p)
    (hm : Light s k l M) (hl : 1 ≤ l) (hk : k = 2 * h) (hf : Free t (Rich G k B))
    (hT : B + k + 2 ≤ t) (hsize : t * overlap t J ≤ D)
    (hL : budget (l + 1) t (overlap t J) ≤ L)
    (hJ : J = 2 * (k + 1) * M * M) (hM : 1 ≤ M)
    (hc : Fintype.card V * D ^ k ≤ s.card * M) :
    ∃ u ⊆ s, Light u k (l + 1) (M + (k + 1) * L * (M * M)) ∧
      Fintype.card V * D ^ k ≤ u.card * (2 * M) := by
  classical
  let F := richSet G s (l + 1) L
  let T := range (k + 1 - (l + 1))
  let W := T.biUnion F
  have hW : W.card * J ≤ (k + 1) * (Fintype.card V * D ^ k * M) := by
    have hh : ∀ a ∈ T, (F a).card * J ≤ Fintype.card V * D ^ k * M := by
      intro a ha
      have h' := mem_range.mp ha
      have hsub : F a ⊆ s := filter_subset _ _
      exact rich_bound hD hD1 (hsep.mono hsub) (fun p hp => hs _ (hsub hp))
        (hm.mono hsub le_rfl) hl (by omega) hk hf hT hsize hL (fun p hp => (mem_filter.mp hp).2)
    refine (Nat.mul_le_mul_right J card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum hh).trans ?_
    simp only [sum_const, smul_eq_mul, T, card_range]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hw : 2 * W.card ≤ s.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (k + 1) * M * M by positivity)
    calc
      _ = W.card * J := by rw [hJ]; ring
      _ ≤ _ := hW
      _ ≤ (k + 1) * (s.card * M * M) := by gcongr
      _ = _ := by ring
  refine ⟨s \ W, sdiff_subset, ?_, hc.trans ?_⟩
  · intro a b hab hb hd u hu x y hx hy
    have hus : u ⊆ s := hu.trans sdiff_subset
    by_cases hd' : b - a ≤ l
    · exact (hm _ _ hab hb hd' _ hus _ _ hx hy).le (by omega)
    by_cases hne : u.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hn : ¬ Rich G (l + 1) L x y := by
        intro hr
        apply (mem_sdiff.mp (hu hp)).2
        refine mem_biUnion.mpr ⟨a, mem_range.mpr (by omega), mem_filter.mpr ⟨hus hp, ?_⟩⟩
        rw [show a + (l + 1) = b by omega, hx _ hp, hy _ hp]
        exact hr
      exact (span_block (hm.mono hus le_rfl) (fun p hp => (hs p (hus hp)).simple)
        (by omega) hb hx hy hn).le (by omega)
    · simp [Span, not_nonempty_iff_eq_empty.mp hne]
  · rw [← mul_assoc]
    have he := card_sdiff_add_card_inter s W
    have hu : (s ∩ W).card ≤ W.card := card_le_card inter_subset_right
    exact Nat.mul_le_mul_right _ (by omega)

private def loss (k t l m : ℕ) : ℕ :=
  let P := overlap t (2 * (k + 1) * m * m)
  let L := budget (l + 1) t P
  m + (k + 1) * L * (m * m) + 2 * m + t * P

private theorem poly_loss (k t l : ℕ) {f : ℕ → ℕ} (hf : Poly f) :
    Poly (fun q => loss k t l (f q)) := by
  have hP : Poly (fun q => overlap t (2 * (k + 1) * f q * f q)) :=
    (Poly.const _).mul ((((Poly.const _).mul hf).mul hf).pow 2)
  have hL : Poly (fun q => budget (l + 1) t (overlap t (2 * (k + 1) * f q * f q))) :=
    ((((Poly.const _).mul hP).add (Poly.const _)).add (Poly.const _)).add (Poly.const _)
  exact ((hf.add (((Poly.const _).mul hL).mul (hf.mul hf))).add ((Poly.const _).mul hf)).add
    ((Poly.const _).mul hP)

private theorem thinning (k h B t l : ℕ) (hk : k = 2 * h) (hT : B + k + 2 ≤ t) :
    ∃ f : ℕ → ℕ, Poly f ∧ (∀ q, q ≤ f q) ∧ ∀ q ≥ 2, ∀ (V : Type) [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), (∀ v, G.degree v ≤ D) → f q ≤ D →
      Free t (Rich G k B) → ∀ s : Finset (ℕ → V), Sep s k → (∀ p ∈ s, Clean G k B p) →
      Fintype.card V * D ^ k ≤ s.card * q →
      ∃ u ⊆ s, Light u k (l + 1) (f q) ∧ Fintype.card V * D ^ k ≤ u.card * f q := by
  induction l with
  | zero =>
    refine ⟨_, Poly.var, fun _ => le_rfl, ?_⟩
    intro q hq V _ G _ D _ _ _ s _ _ hc
    exact ⟨s, Subset.rfl, (light_one s k).mono Subset.rfl (by omega), hc⟩
  | succ l ih =>
    obtain ⟨f, hf, hqf, ih⟩ := ih
    refine ⟨_, poly_loss k t (l + 1) hf, fun q => (hqf q).trans (by unfold loss; dsimp; omega), ?_⟩
    intro q hq V _ G _ D hD hfD hFree s hsep hs hc
    simp only [loss] at hfD ⊢
    have hfq := hqf q
    obtain ⟨u, hu, hm, huc⟩ := ih q hq V G D hD (by omega) hFree s hsep hs hc
    obtain ⟨w, hw, hl, hcw⟩ := thin_step (J := 2 * (k + 1) * f q * f q) hD (by omega)
      (hsep.mono hu) (fun p hp => hs p (hu hp)) hm (by omega) hk hFree hT (by omega)
      le_rfl rfl (by omega) huc
    exact ⟨w, hw.trans hu, hl.mono Subset.rfl (by omega),
      hcw.trans (Nat.mul_le_mul_left _ (by omega))⟩

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Pairs of walks with a common midpoint

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {k h d B t : ℕ}

private theorem exists_arms [Fintype V] [DecidableRel G.Adj] (hd : ∀ v, d ≤ G.degree v)
    (U : Finset V) (h : ℕ) :
    ∃ s : Finset (ℕ → V), Sep s h ∧ Walks G h s ∧ (∀ p ∈ s, p 0 ∈ U) ∧
      U.card * d ^ h ≤ s.card := by
  classical
  induction h with
  | zero =>
    let f := fun x : V => fun _ : ℕ => x
    refine ⟨U.image f, ?_, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim, ?_, ?_⟩
    · intro p hp q hq he
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      obtain ⟨y, _, rfl⟩ := mem_image.mp hq
      exact congrArg f (clip_at he le_rfl le_rfl)
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      exact hx
    · have hi : Function.Injective f := fun _ _ he => congrFun he 0
      simp [card_image_of_injective _ hi]
  | succ h ih =>
    obtain ⟨s, hsep, hw, hu, hc⟩ := ih
    let f := fun (p : ℕ → V) (x : V) (j : ℕ) => if j ≤ h then p j else x
    let F := fun p : ℕ → V => (G.neighborFinset (p h)).image (f p)
    have hbefore : ∀ p x j, j ≤ h → f p x j = p j := fun _ _ _ hj => ite_eq_left hj
    have hend : ∀ p x, f p x (h + 1) = x := fun _ _ => ite_eq_right (by omega)
    have hi : ∀ p ∈ s, ∀ q ∈ s, ∀ x y, clip 0 (h + 1) (f p x) = clip 0 (h + 1) (f q y) →
        p = q ∧ x = y := by
      intro p hp q hq x y he
      constructor
      · apply hsep hp hq
        apply clip_eq (by omega)
        intro j hj hj'
        simpa only [hbefore _ _ j hj'] using clip_at he hj (by omega)
      · simpa only [hend] using clip_at he (Nat.zero_le _) le_rfl
    refine ⟨s.biUnion F, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb e
      obtain ⟨p, hp, ha⟩ := mem_biUnion.mp ha
      obtain ⟨x, _, rfl⟩ := mem_image.mp ha
      obtain ⟨q, hq, hb⟩ := mem_biUnion.mp hb
      obtain ⟨y, _, rfl⟩ := mem_image.mp hb
      obtain ⟨rfl, rfl⟩ := hi _ hp _ hq x y e
      rfl
    · intro a ha i hih
      obtain ⟨p, hp, ha⟩ := mem_biUnion.mp ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      rw [hbefore _ _ _ (by omega)]
      rcases (show i < h ∨ i = h by omega) with h' | rfl
      · rw [hbefore _ _ _ h']; exact hw p hp _ h'
      · rw [hend]; rwa [SimpleGraph.mem_neighborFinset] at hx
    · intro a ha
      obtain ⟨p, hp, ha⟩ := mem_biUnion.mp ha
      obtain ⟨x, _, rfl⟩ := mem_image.mp ha
      rw [hbefore _ _ _ (by omega)]; exact hu _ hp
    · have hdis : Set.PairwiseDisjoint (↑s : Set (ℕ → V)) F := by
        intro p hp q hq hpq
        apply disjoint_left.mpr
        intro a ha hb
        obtain ⟨x, _, rfl⟩ := mem_image.mp ha
        obtain ⟨y, _, he⟩ := mem_image.mp hb
        exact hpq (hi _ hp _ hq x y (congrArg _ he.symm)).1
      rw [card_biUnion hdis, pow_succ, ← mul_assoc]
      refine (Nat.mul_le_mul_right _ hc).trans ?_
      calc
        _ = ∑ _ ∈ s, d := by simp
        _ ≤ _ := by
          refine sum_le_sum fun p hp => ?_
          have hf : Function.Injective (f p) := fun x y he => by
            simpa [hend] using congrFun he (h + 1)
          unfold F; rw [card_image_of_injective _ hf, SimpleGraph.card_neighborFinset_eq_degree]
          exact hd _

private def Folded (G : SimpleGraph V) (k B : ℕ) (U : Finset V) (p : ℕ → V) : Prop :=
  p 0 ∈ U ∧ p k ∈ U ∧ ∀ j, k < 2 * j → j ≤ k → ¬ Rich G k B (p (k - j)) (p j)

private def ram (h t : ℕ) := 4 ^ ((h + 1) ^ (h * t))

private theorem folded [Fintype V] [DecidableRel G.Adj] (hd : ∀ v, d ≤ G.degree v)
    (hk : k = 2 * h) (hh : 0 < h) (hf : Free t (Rich G k B)) (U : Finset V) :
    ∃ s : Finset (ℕ → V), Sep s k ∧ Walks G k s ∧ (∀ p ∈ s, Folded G k B U p) ∧
      U.card ^ 2 * d ^ k ≤ Fintype.card V * (ram h t * s.card) := by
  classical
  obtain ⟨S, hsep, hw, hu, hc⟩ := exists_arms hd U h
  let A := fun z : V => S.filter fun p => p h = z
  let R := fun p q : ℕ → V => ∃ i < h, Rich G k B (p i) (q i)
  let T := fun z => misses R (A z)
  let f := fun w : (ℕ → V) × (ℕ → V) => fun i => if i ≤ h then w.1 i else w.2 (k - i)
  let F := fun z => (T z).image f
  have hR : Free ((h + 1) ^ (h * t)) R := hf.any (fun _ _ e => e.symm)
    (fun _ h' => h'.ne (by omega) rfl) hh (fun i (p : ℕ → V) => p i)
  have hs : ∀ a b, R a b → R b a := by
    rintro a b ⟨i, hi, hr⟩; exact ⟨i, hi, hr.symm⟩
  have hn : ∀ a, ¬ R a a := by
    rintro a ⟨i, _, hr⟩; exact hr.ne (by omega) rfl
  have hleft : ∀ w i, i ≤ h → f w i = w.1 i := fun _ _ e => ite_eq_left e
  have hmem : ∀ z, ∀ w ∈ T z, w.1 ∈ S ∧ w.2 ∈ S ∧ w.1 h = z ∧ w.2 h = z ∧ ¬ R w.1 w.2 := by
    intro z w hw
    simp only [T, misses, mem_filter, mem_product, A] at hw
    exact ⟨hw.1.1.1, hw.1.2.1, hw.1.1.2, hw.1.2.2, hw.2⟩
  have hright : ∀ z, ∀ w ∈ T z, ∀ i, h ≤ i → f w i = w.2 (k - i) := by
    intro z w hw i hi
    rcases hi.eq_or_lt with rfl | hi
    · obtain ⟨_, _, h1, h2, _⟩ := hmem _ _ hw
      rw [hleft _ _ le_rfl, show k - h = h by omega, h1, h2]
    · exact ite_eq_right (by omega)
  have hmid : ∀ z, ∀ p ∈ F z, p h = z := by
    intro z p hp
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
    rw [hleft _ _ le_rfl]; exact (hmem _ _ hw).2.2.1
  have hi : ∀ z, ∀ w ∈ T z, ∀ v ∈ T z, clip 0 k (f w) = clip 0 k (f v) → w = v := by
    intro z w hw v hv he
    obtain ⟨hw1, hw2, _⟩ := hmem _ _ hw
    obtain ⟨hv1, hv2, _⟩ := hmem _ _ hv
    apply Prod.ext
    · apply hsep hw1 hv1
      apply clip_eq (by omega)
      intro j hj hj'
      simpa only [hleft _ _ hj'] using clip_at he hj (by omega)
    · apply hsep hw2 hv2
      apply clip_eq (by omega)
      intro j hj hj'
      have e := clip_at he (Nat.zero_le (k - j)) (by omega)
      rwa [hright _ _ hw _ (by omega), hright _ _ hv _ (by omega), Nat.sub_sub_self (by omega)] at e
  refine ⟨univ.biUnion F, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq he
    obtain ⟨z, _, hp⟩ := mem_biUnion.mp hp
    obtain ⟨y, _, hq⟩ := mem_biUnion.mp hq
    have e : z = y := by rw [← hmid _ _ hp, ← hmid _ _ hq]; exact clip_at he (by omega) (by omega)
    subst y
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    exact congrArg f (hi _ _ hw _ hv he)
  · intro p hp i hi
    obtain ⟨z, _, hp⟩ := mem_biUnion.mp hp
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hp
    obtain ⟨hw1, hw2, _⟩ := hmem _ _ hw'
    by_cases hil : i < h
    · rw [hleft _ _ (by omega), hleft _ _ (by omega)]; exact hw _ hw1 _ hil
    · rw [hright _ _ hw' _ (by omega), hright _ _ hw' _ (by omega)]
      have e := (hw _ hw2 (k - (i + 1)) (by omega)).symm
      rwa [show k - (i + 1) + 1 = k - i by omega] at e
  · intro p hp
    obtain ⟨z, _, hp⟩ := mem_biUnion.mp hp
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hp
    obtain ⟨hw1, hw2, _, _, hnr⟩ := hmem _ _ hw'
    unfold Folded
    rw [hleft _ _ (by omega), hright _ _ hw' k (by omega), Nat.sub_self]
    refine ⟨hu _ hw1, hu _ hw2, ?_⟩
    intro j hj hj'
    rw [hleft _ _ (by omega), hright _ _ hw' _ (by omega)]
    exact fun e => hnr ⟨k - j, by omega, e⟩
  · have hdis : Set.PairwiseDisjoint (↑(univ : Finset V) : Set V) F := by
      intro x _ y _ hne
      exact disjoint_left.mpr (fun p hx hy => hne ((hmid _ _ hx).symm.trans (hmid _ _ hy)))
    have he : (∑ z, (A z).card) = S.card := by
      exact sum_card_fiberwise_eq_card_filter (s := S) (t := univ) (g := fun p => p h) |>.trans
        (by simp)
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun z => (A z).card)
    rw [he, card_univ] at hcs
    rw [card_biUnion hdis, mul_sum, hk, mul_comm 2 h, pow_mul, ← mul_pow]
    refine (Nat.pow_le_pow_left hc _).trans (hcs.trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)))
    intro z _
    have hin : Set.InjOn f (↑(T z) : Set ((ℕ → V) × (ℕ → V))) := fun w hw v hv e =>
      hi z w hw v hv (congrArg _ e)
    unfold F
    rw [card_image_of_injOn hin]
    exact hR.density hs hn _

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Paths avoiding forbidden sets

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {k a b j D B H h d t : ℕ} {s : Finset (ℕ → V)}

section
variable [Fintype V] [DecidableRel G.Adj] (hD : ∀ v, G.degree v ≤ D)
include hD

private theorem predict (hw : Walks G k s) (hs : Sep s k) (A : V → V → Finset V)
    (hA : ∀ x y, (A x y).card ≤ H) (ha : a ≤ k) (hb : b ≤ k) (hj : j ≤ k)
    (ho : (a < j ∧ b < j) ∨ (j < a ∧ j < b))
    (hp : ∀ p ∈ s, p j ∈ A (p a) (p b)) : s.card ≤ Fintype.card V * H * D ^ (k - 1) := by
  classical
  rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hl : Span s 0 (j - 1) (Fintype.card V * D ^ (j - 1)) := by
      rw [← card_univ]
      refine span_cover univ (fun p x => p 0 = x) (fun p _ => ⟨_, mem_univ _, rfl⟩) ?_
      intro x _ u hu hx
      simpa using span_forward hD (hw.mono hu) (Nat.zero_le (j - 1)) (by omega) hx
    rw [show k - 1 = (j - 1) + (k - j) by omega, pow_add,
      show Fintype.card V * H * (D ^ (j - 1) * D ^ (k - j)) =
        Fintype.card V * D ^ (j - 1) * (H * D ^ (k - j)) by ring]
    refine (span_split hl (Nat.zero_le _) (by omega) ?_).card hs
    intro u hu p _ he
    refine (span_cover (s := u) (a := j - 1) (b := k) (M := D ^ (k - j)) (A (p a) (p b))
      (fun q x => q j = x) ?_ ?_).le (Nat.mul_le_mul_right _ (hA _ _))
    · intro q hq
      rw [← clip_at (he q hq) (Nat.zero_le a) (by omega),
        ← clip_at (he q hq) (Nat.zero_le b) (by omega)]
      exact ⟨_, hp _ (hu hq), rfl⟩
    · intro x _ v hv hx
      have hd := span_edge (a := j - 1) (b := j) (by omega) (by omega)
        (fun q hq => clip_at (he q (hv hq)) (Nat.zero_le _) le_rfl) hx
      have ht := span_forward hD (hw.mono (hv.trans hu)) hj le_rfl hx
      simpa using hd.join ht (by omega) hj
  · have hr : Span s (j + 1) k (Fintype.card V * D ^ (k - (j + 1))) := by
      rw [← card_univ]
      refine span_cover univ (fun p x => p k = x) (fun p _ => ⟨_, mem_univ _, rfl⟩) ?_
      exact fun _ _ _ hu hx => span_backward hD (hw.mono hu) (by omega) le_rfl hx
    have heq : Fintype.card V * H * D ^ (k - 1) =
        Fintype.card V * D ^ (k - (j + 1)) * (H * D ^ j) := by
      rw [show k - 1 = (k - (j + 1)) + j by omega, pow_add]; ring
    rw [heq]
    refine card_fiber (clip (j + 1) k) (s.image (clip (j + 1) k))
      (M := H * D ^ j) (fun _ h => mem_image_of_mem _ h) ?_ |>.trans (Nat.mul_le_mul_right _ hr)
    intro u hu p hp' he
    obtain ⟨p, _, rfl⟩ := mem_image.mp hp'
    refine (card_fiber (fun q => q j) (A (p a) (p b)) (M := D ^ j) ?_ ?_).trans
      (Nat.mul_le_mul_right _ (hA _ _))
    · intro q hq
      rw [← clip_at (he q hq) h1 ha, ← clip_at (he q hq) h2 hb]
      exact hp _ (hu hq)
    · intro v hv x _ hx
      have ht := span_backward hD (hw.mono (hv.trans hu)) (Nat.zero_le j) hj hx
      have hr' : Span v j k 1 := by
        apply span_one hj
        intro q hq r hr i hi hi'
        rcases hi.eq_or_lt with rfl | hi
        · exact (hx q hq).trans (hx r hr).symm
        · exact clip_at ((he q (hv hq)).trans (he r (hv hr)).symm) hi hi'
      simpa using (ht.join hr' (Nat.zero_le j) hj).card (hs.mono (hv.trans hu))

end

private def Safe (A : V → V → Finset V) (k : ℕ) (p : ℕ → V) : Prop :=
  ∀ a b j, a ≤ k → b ≤ k → j ≤ k → (a < j ∧ b < j) ∨ (j < a ∧ j < b) → p j ∉ A (p a) (p b)

private theorem unsafe_bound [Fintype V] [DecidableRel G.Adj] (hD : ∀ v, G.degree v ≤ D)
    (hw : Walks G k s) (hs : Sep s k) (A : V → V → Finset V)
    (hA : ∀ x y, (A x y).card ≤ H) (hbad : ∀ p ∈ s, ¬ Safe A k p) :
    s.card ≤ Fintype.card V * ((k + 1) ^ 3 * H) * D ^ (k - 1) := by
  classical
  let T := range (k + 1) ×ˢ range (k + 1) ×ˢ range (k + 1)
  let R := fun p : ℕ → V => fun e : ℕ × ℕ × ℕ =>
    ((e.1 < e.2.2 ∧ e.2.1 < e.2.2) ∨ (e.2.2 < e.1 ∧ e.2.2 < e.2.1)) ∧
      p e.2.2 ∈ A (p e.1) (p e.2.1)
  refine (card_cover s T R (M := Fintype.card V * H * D ^ (k - 1)) ?_ ?_).trans
    (by simp only [T, card_product, card_range]; exact le_of_eq (by ring))
  · intro p hp
    have hn := hbad p hp
    unfold Safe at hn
    push Not at hn
    obtain ⟨a, b, j, ha, hb, hj, ho, hm⟩ := hn
    exact ⟨(a, b, j), by simp [T, ha, hb, hj], ho, hm⟩
  · rintro ⟨a,b,j⟩ he
    simp only [T, mem_product, mem_range, Nat.lt_succ_iff] at he
    by_cases ho : (a < j ∧ b < j) ∨ (j < a ∧ j < b)
    · exact predict hD (hw.mono (filter_subset _ _)) (hs.mono (filter_subset _ _)) A hA
        he.1 he.2.1 he.2.2 ho (fun p hp => (mem_filter.mp hp).2.2)
    · simp [R, ho]

private theorem blockers (G : SimpleGraph V) (k B : ℕ) :
    ∃ Z : V → V → Finset V, (∀ x y, (Z x y).card ≤ B) ∧
      ∀ x y, ¬ Rich G k B x y → x ∉ Z x y ∧ y ∉ Z x y ∧ ¬ Link G k x y (Z x y) := by
  classical
  suffices ∀ x y, ∃ Z : Finset V, Z.card ≤ B ∧
      (¬ Rich G k B x y → x ∉ Z ∧ y ∉ Z ∧ ¬ Link G k x y Z) by
    choose Z hZ h using this
    exact ⟨Z, hZ, h⟩
  intro x y
  by_cases hr : Rich G k B x y
  · exact ⟨∅, by simp, fun e => (e hr).elim⟩
  unfold Rich at hr
  push Not at hr
  obtain ⟨Z, hZ, hh⟩ := hr
  let W := (Z.erase x).erase y
  refine ⟨W, (card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans hZ,
    fun _ => ⟨by simp [W], by simp [W], ?_⟩⟩
  rintro ⟨p, hp⟩
  apply hh
  refine ⟨p, hp.add_end.mono ?_⟩
  intro w hw
  by_cases h1 : w = x <;> by_cases h2 : w = y <;> simp [W, h1, h2, hw]

private def penalty (k B H : ℕ) := (k + 1) ^ 3 * (B + H + 1)

private theorem clean_paths [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hd : ∀ v, d ≤ G.degree v)
    (hD : ∀ v, G.degree v ≤ D) (hk : k = 2 * h) (hh : 0 < h) (hf : Free t (Rich G k B))
    (U : Finset V) (F : V → Finset V) (hF : ∀ x, (F x).card ≤ H) :
    ∃ s : Finset (ℕ → V), Sep s k ∧ (∀ p ∈ s, Clean G k B p) ∧
      (∀ p ∈ s, p 0 ∈ U ∧ p k ∈ U ∧ Line G k (p 0) (p k) (F (p 0) ∪ F (p k)) p) ∧
      U.card ^ 2 * d ^ k ≤ Fintype.card V * (ram h t *
        (s.card + Fintype.card V * penalty k B H * D ^ (k - 1))) := by
  classical
  obtain ⟨Z, hZ, hblock⟩ := blockers G k B
  let A := fun x y => insert x (Z x y ∪ F x)
  have hA : ∀ x y, (A x y).card ≤ B + H + 1 := fun x y => (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add (hZ _ _) (hF _))) _)
  obtain ⟨s, hs, hw, hfold, hc⟩ := folded hd hk hh hf U
  let u := s.filter (Safe A k)
  have hu : u ⊆ s := filter_subset _ _
  have hsafe : ∀ p ∈ u, Safe A k p := fun p hp => (mem_filter.mp hp).2
  have hne : ∀ p ∈ u, ∀ i j, i ≤ k → j ≤ k → p i = p j → i = j := by
    intro p hp i j hi hj he
    by_contra hij
    exact hsafe p hp j j i hj hj hi (by omega) (mem_insert.mpr (.inl he))
  have good : ∀ p ∈ u, Line G k (p 0) (p k) (F (p 0) ∪ F (p k)) p := by
    intro p hp
    refine ⟨rfl, rfl, hw p (hu hp), hne _ hp, ?_⟩
    intro i hi0 hi hm
    rcases mem_union.mp hm with hm | hm
    · exact hsafe _ hp 0 0 i (by omega) (by omega) hi.le (.inl ⟨hi0, hi0⟩)
        (mem_insert_of_mem (mem_union_right _ hm))
    · exact hsafe _ hp k k i le_rfl le_rfl hi.le (.inr ⟨hi, hi⟩)
        (mem_insert_of_mem (mem_union_right _ hm))
  refine ⟨u, hs.mono hu, ?_, fun p hp => ⟨(hfold _ (hu hp)).1, (hfold _ (hu hp)).2.1,
    good _ hp⟩, hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))⟩
  · intro p hp
    refine ⟨(good _ hp).mono (empty_subset _), ?_⟩
    intro j hj hj'
    obtain ⟨hl, hr, hn⟩ := hblock _ _ ((hfold _ (hu hp)).2.2 j hj hj')
    refine ⟨_, hZ _ _, hn, ?_, ?_⟩
    · intro i hi
      rcases hi.eq_or_lt with he | hi
      · rw [he]; exact hl
      · exact fun e => hsafe _ hp (k - j) j i (by omega) hj' (by omega) (by omega)
          (mem_insert_of_mem (mem_union_left _ e))
    · intro i hi hi'
      rcases hi.eq_or_lt with he | hi
      · rw [← he]; exact hr
      · exact fun e => hsafe _ hp (k - j) j i (by omega) hj' hi' (by omega)
          (mem_insert_of_mem (mem_union_left _ e))
  · have he := card_filter_add_card_filter_not (s := s) (Safe A k)
    have he' := unsafe_bound hD (hw.mono (filter_subset (fun p => ¬ Safe A k p) _))
      (hs.mono (filter_subset _ _)) A hA (fun p hp => (mem_filter.mp hp).2)
    unfold penalty u; omega

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Internally disjoint paths between branch vertices

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {k n B : ℕ} {x y : V}
  {U W Z : Finset V} {F : V → Finset V}

private theorem Line.disjoint {p : ℕ → V} (h : Line G k x y Z p) : Disjoint (body k p) Z := by
  classical
  apply disjoint_left.mpr
  intro v hv hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  exact h.fresh _ (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2 hz

private structure Pack (G : SimpleGraph V) (k n : ℕ) (U Z : Finset V) (F : V → Finset V) where
  x : Fin n → V
  p : Fin n → Fin n → ℕ → V
  mem : ∀ i, x i ∈ U
  inj : Function.Injective x
  bags : ∀ i j, i ≠ j → Disjoint (F (x i)) (F (x j))
  line : ∀ i j, i < j → Line G k (x i) (x j) Z (p i j)
  fresh : ∀ i j, i < j → ∀ c, Disjoint (body k (p i j)) (F (x c))
  apart : ∀ i j a b, i < j → a < b → (i, j) ≠ (a, b) →
    Disjoint (body k (p i j)) (body k (p a b))

private def Pack.zero (G : SimpleGraph V) (k : ℕ) (U Z : Finset V) (F : V → Finset V) :
    Pack G k 0 U Z F where
  x := Fin.elim0
  p := Fin.elim0
  mem := fun i => Fin.elim0 i
  inj := fun i => Fin.elim0 i
  bags := fun i => Fin.elim0 i
  line := fun i => Fin.elim0 i
  fresh := fun i => Fin.elim0 i
  apart := fun i => Fin.elim0 i

private theorem pack_step [DecidableEq V] (hx : x ∈ U) (hW : W ⊆ U) (hnot : x ∉ W)
    (hsep : ∀ y ∈ W, Disjoint (F x) (F y)) (P : V → ℕ → V)
    (hP : ∀ y ∈ W, Line G k x y ((Z ∪ F x) ∪ (Z ∪ F y)) (P y))
    (A : Pack G k n W (Z ∪ F x) (fun y => F y ∪ body k (P y))) :
    Nonempty (Pack G k (n + 1) U Z F) := by
  let X : Fin (n + 1) → V := Fin.cons x A.x
  let Q : Fin (n + 1) → Fin (n + 1) → ℕ → V :=
    Fin.cons (fun j => P (X j)) (fun i => Fin.cons (P x) (A.p i))
  have hline := fun i => hP _ (A.mem i)
  have hbag := fun i => hsep _ (A.mem i)
  have hdis : ∀ i j, i ≠ j → Disjoint (F (A.x i) ∪ body k (P (A.x i)))
      (F (A.x j) ∪ body k (P (A.x j))) := A.bags
  have hfr : ∀ i j, i < j → ∀ c, Disjoint (body k (A.p i j))
      (F (A.x c) ∪ body k (P (A.x c))) := A.fresh
  have hfr' : ∀ i c, Disjoint (body k (P (A.x i))) (F (A.x c)) := by
    intro i c
    by_cases hic : i = c
    · subst c
      exact (hline i).disjoint.mono_right (Subset.trans subset_union_right subset_union_right)
    exact (hdis _ _ hic).mono subset_union_right subset_union_left
  refine ⟨X, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [X] using hx
    | succ i => simpa [X] using hW (A.mem i)
  · intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [X, Fin.cons_zero,
      Fin.cons_succ, Fin.succ_inj] at e ⊢
    · exact (hnot (by rw [e]; exact A.mem _)).elim
    · exact (hnot (by rw [← e]; exact A.mem _)).elim
    · exact A.inj e
  · intro i j he
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [X, Fin.cons_zero, Fin.cons_succ, ne_eq, Fin.succ_inj] at he ⊢
    · exact (he trivial).elim
    · exact hbag _
    · exact (hbag _).symm
    · exact (hdis _ _ he).mono subset_union_left subset_union_left
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simpa [X, Q] using (hline j).mono
          (show Z ⊆ _ from Subset.trans subset_union_left subset_union_left)
      | succ i =>
        simpa [X, Q] using (A.line i j (Fin.succ_lt_succ_iff.mp hij)).mono
          (show Z ⊆ _ from subset_union_left)
  · intro i j hij c
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases i using Fin.cases <;> cases c using Fin.cases <;>
        simp only [X, Q, Fin.cons_zero, Fin.cons_succ, Fin.succ_lt_succ_iff] at hij ⊢
      · exact (hline j).disjoint.mono_right (Subset.trans subset_union_right subset_union_left)
      · exact hfr' _ _
      · exact (A.line _ _ hij).disjoint.mono_right subset_union_right
      · exact (hfr _ _ hij _).mono_right subset_union_left
  · intro i j a b hij hab he
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases b using Fin.cases with
      | zero => exact (Fin.not_lt_zero a hab).elim
      | succ b =>
        cases i using Fin.cases <;> cases a using Fin.cases <;>
          simp only [X, Q, Fin.cons_zero, Fin.cons_succ, Fin.succ_lt_succ_iff, ne_eq,
            Prod.mk.injEq, Fin.succ_inj, true_and] at hij hab he ⊢
        · exact (hdis _ _ he).mono subset_union_right subset_union_right
        · exact ((hfr _ _ hab _).mono_right subset_union_right).symm
        · exact (hfr _ _ hij _).mono_right subset_union_right
        · exact A.apart _ _ _ _ hij hab (by simpa using he)

private abbrev Edge (n : ℕ) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ (⊤ : SimpleGraph (Fin n)).Adj e.1 e.2}

private theorem Pack.copy (A : Pack G k n U Z F) (hk : 2 ≤ k) (hF : ∀ x ∈ U, x ∈ F x) :
    ContainsCopy (subdivision (⊤ : SimpleGraph (Fin n)) k) G := by
  let f : Fin n ⊕ (Edge n × Fin (k - 1)) → V := fun v => match v with
    | .inl i => A.x i
    | .inr (e,t) => A.p e.1.1 e.1.2 (t.val + 1)
  have hbody (e : Edge n) (t : Fin (k - 1)) :
      f (.inr (e,t)) ∈ body k (A.p e.1.1 e.1.2) := mem_body (by omega) (by omega)
  have hne : ∀ e t i, f (.inr (e,t)) ≠ A.x i := by
    intro e t i h
    exact disjoint_left.mp (A.fresh _ _ e.2.1 i) (hbody e t) (h.symm ▸ hF _ (A.mem i))
  have hi : Function.Injective f := by
    rintro (i | ⟨e,t⟩) (j | ⟨d,u⟩) he
    · exact congrArg Sum.inl (A.inj he)
    · exact (hne d u i he.symm).elim
    · exact (hne e t j he).elim
    · have hed : e = d := by
        apply Subtype.ext
        by_contra hn
        exact disjoint_left.mp (A.apart _ _ _ _ e.2.1 d.2.1 hn) (hbody e t) (he.symm ▸ hbody d u)
      subst d
      have htu := (A.line _ _ e.2.1).inj (t.val + 1) (u.val + 1) (by omega) (by omega) he
      have et : t = u := Fin.ext (by omega)
      rw [et]
  refine ⟨⟨f, hi⟩, ?_⟩
  intro v w hvw
  simp only [subdivision, SimpleGraph.fromRel_adj] at hvw
  obtain ⟨_, h⟩ := hvw
  change G.Adj (f v) (f w)
  rcases v with i | ⟨e,t⟩ <;> rcases w with j | ⟨d,u⟩
  · simp at h
  · have hl := A.line _ _ d.2.1
    simp only [f]
    rcases h with ⟨he, hu⟩ | ⟨he, hu⟩
    · rw [← he, hu, ← hl.src]; exact hl.adj _ (by omega)
    · rw [← he, hu, show k - 2 + 1 = k - 1 by omega, ← hl.dst]
      have h' := (hl.adj (k - 1) (by omega)).symm
      rwa [Nat.sub_add_cancel (by omega)] at h'
  · have hl := A.line _ _ e.2.1
    simp only [f]
    rcases h with ⟨he, ht⟩ | ⟨he, ht⟩
    · rw [← he, ht, show k - 2 + 1 = k - 1 by omega, ← hl.dst]
      have h' := hl.adj (k - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at h'
    · rw [← he, ht, ← hl.src]; exact (hl.adj _ (by omega)).symm
  · simp only [f]
    rcases h with ⟨he, hu⟩ | ⟨he, ht⟩
    · subst d; rw [hu]; exact (A.line _ _ e.2.1).adj _ (by omega)
    · subst d; rw [ht]; exact ((A.line _ _ e.2.1).adj _ (by omega)).symm

private theorem rich_paths [DecidableEq V] (X : Fin n ↪ V)
    (hX : ∀ i j, i < j → Rich G k B (X i) (X j))
    (hB : n + n ^ 2 * k ≤ B) (E : Finset (Fin n × Fin n)) (he : ∀ e ∈ E, e.1 < e.2) :
    ∃ Q : Fin n × Fin n → ℕ → V,
      (∀ e ∈ E, Line G k (X e.1) (X e.2) (univ.image X) (Q e)) ∧
      (∀ e ∈ E, ∀ d ∈ E, e ≠ d → Disjoint (body k (Q e)) (body k (Q d))) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨fun e _ => X e.1, by simp⟩
  | @insert e E hn ih =>
    obtain ⟨Q, hQ, hd⟩ := ih (fun d h => he d (mem_insert_of_mem h))
    let Z := univ.image X ∪ E.biUnion (fun d => body k (Q d))
    have hz : Z.card ≤ B := by
      have he' : E.card ≤ n ^ 2 := (card_le_univ E).trans (by simp [sq])
      refine (card_union_le _ _).trans ((Nat.add_le_add ?_ ?_).trans hB)
      · exact card_image_le.trans (by simp)
      · refine card_biUnion_le.trans ((sum_le_sum (fun d _ => body_size (n := k) (Q d))).trans ?_)
        simpa using Nat.mul_le_mul_right k he'
    obtain ⟨p, hp⟩ := hX _ _ (he e (mem_insert_self _ _)) Z hz
    have hdis : ∀ d ∈ E, Disjoint (body k p) (body k (Q d)) := by
      intro d h
      exact hp.disjoint.mono_right (fun _ hm => mem_union_right _ (mem_biUnion.mpr ⟨d,h,hm⟩))
    let Q' := Function.update Q e p
    have hkeep : ∀ d ∈ E, Q' d = Q d := fun d h => Function.update_of_ne
      (ne_of_mem_of_not_mem h hn) _ _
    have hnew : Q' e = p := Function.update_self _ _ _
    refine ⟨Q', ?_, ?_⟩
    · intro d h
      rcases mem_insert.mp h with rfl | h'
      · rw [hnew]; exact hp.mono subset_union_left
      · rw [hkeep _ h']; exact hQ _ h'
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · contradiction
      · rw [hnew, hkeep _ hb']; exact hdis _ hb'
      · rw [hkeep _ ha', hnew]; exact (hdis _ ha').symm
      · rw [hkeep _ ha', hkeep _ hb']; exact hd _ ha' _ hb' hab

private theorem free_of_no_copy {t : ℕ} (hk : 2 ≤ k) (hB : n + n ^ 2 * k ≤ B) (ht : n ≤ t)
    (hno : ¬ ContainsCopy (subdivision (⊤ : SimpleGraph (Fin n)) k) G) : Free t (Rich G k B) := by
  classical
  intro S hS hR
  let f : Fin n ↪ S := (Fin.castLEEmb (ht.trans hS)).trans S.equivFin.symm.toEmbedding
  let X := f.trans (Function.Embedding.subtype (· ∈ S))
  have hm : ∀ i, X i ∈ S := fun i => (f i).2
  let E := univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  have he : ∀ i j : Fin n, i < j → (i, j) ∈ E := fun _ _ h => mem_filter.mpr ⟨mem_univ _, h⟩
  obtain ⟨Q, hQ, hd⟩ := rich_paths X (fun i j h => hR _ (hm i) _ (hm j) (X.injective.ne h.ne))
    hB E (fun e ha => (mem_filter.mp ha).2)
  let A : Pack G k n S ∅ (fun x => {x}) := {
    x := X
    p := fun i j => Q (i, j)
    mem := hm
    inj := X.injective
    bags := fun _ _ hij => disjoint_singleton.mpr (X.injective.ne hij)
    line := fun i j h => (hQ _ (he i j h)).mono (empty_subset _)
    fresh := fun i j h c => (hQ _ (he i j h)).disjoint.mono_right
      (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ c)))
    apart := fun i j a b hij hab => hd _ (he i j hij) _ (he a b hab) }
  exact hno (A.copy hk (fun _ _ => mem_singleton_self _))

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- Selecting branch vertices

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long
open Finset

variable {V : Type} {G : SimpleGraph V} {k h d D B H M q n t : ℕ}

private theorem absorb {w e m N : ℕ} (hk : 0 < k) (he : e * (2 * m) ≤ D)
    (hc : N * D ^ k ≤ (w + N * e * D ^ (k - 1)) * m) : N * D ^ k ≤ w * (2 * m) := by
  have hpen : N * e * D ^ (k - 1) * (2 * m) ≤ N * D ^ k := by
    calc
      _ = N * (e * (2 * m)) * D ^ (k - 1) := by ring
      _ ≤ N * D * D ^ (k - 1) := by gcongr
      _ = _ := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  rw [add_mul] at hc
  rw [← mul_assoc, mul_comm _ 2, mul_assoc] at hpen ⊢
  omega

private def cost (k h t q : ℕ) := 2 * (ram h t * q ^ (2 + k))

private theorem clean_bound {s N u : ℕ} (hk : 0 < k) (hN : 0 < N) (hU : N ≤ u * q)
    (hratio : D ≤ d * q) (he : penalty k B H * cost k h t q ≤ D)
    (hc : u ^ 2 * d ^ k ≤ N * (ram h t * (s + N * penalty k B H * D ^ (k - 1)))) :
    N * D ^ k ≤ s * cost k h t q := by
  apply absorb hk he
  apply Nat.le_of_mul_le_mul_left _ hN
  calc
    _ = N ^ 2 * D ^ k := by ring
    _ ≤ (u * q) ^ 2 * (d * q) ^ k := by gcongr
    _ = u ^ 2 * d ^ k * q ^ (2 + k) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right (q ^ (2 + k)) hc).trans (le_of_eq (by ring))

private theorem star_of_light [Fintype V] [DecidableEq V] {s : Finset (ℕ → V)}
    (hN : 0 < Fintype.card V) (U : Finset V) (hU : U.Nonempty) (F : V → Finset V)
    (hs : Sep s k) (hm : Light s k (k + 1) M)
    (hp : ∀ p ∈ s, p 0 ∈ U ∧ p k ∈ U ∧ Line G k (p 0) (p k) (F (p 0) ∪ F (p k)) p)
    (hc : Fintype.card V * D ^ k ≤ s.card * M) :
    ∃ x ∈ U, ∃ W ⊆ U, D ^ k ≤ W.card * M ^ 2 ∧
      ∀ y ∈ W, Link G k x y (F x ∪ F y) := by
  classical
  let A := fun x => U.filter fun y => Link G k x y (F x ∪ F y)
  obtain ⟨x, hx, hmax⟩ := exists_max_image U (fun x => (A x).card) hU
  refine ⟨x, hx, A x, filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2⟩
  have hbound : s.card ≤ U.card * ((A x).card * M) := by
    apply card_fiber (fun p => p 0) U (fun p h => (hp p h).1)
    intro u hu a ha hu0
    refine (card_fiber (s := u) (fun p => p k) (A a) (M := M) ?_ ?_).trans
      (Nat.mul_le_mul_right _ (hmax a ha))
    · intro p h
      obtain ⟨_, hU', hl⟩ := hp _ (hu h)
      rw [← hu0 _ h]
      exact mem_filter.mpr ⟨hU', _, hl⟩
    · intro v hv y _ hy
      have hvs := hv.trans hu
      exact (hm 0 k (by omega) le_rfl (by omega) v hvs a y (fun _ h => hu0 _ (hv h)) hy).card
        (hs.mono hvs)
  apply Nat.le_of_mul_le_mul_left _ hN
  calc
    _ ≤ _ := hc
    _ ≤ Fintype.card V * ((A x).card * M) * M :=
      Nat.mul_le_mul_right _ (hbound.trans (Nat.mul_le_mul_right _ (card_le_univ _)))
    _ = _ := by ring

private theorem star (k h B t H : ℕ) (hk : k = 2 * h) (hh : 0 < h) (hT : B + k + 2 ≤ t) :
    ∃ f : ℕ → ℕ, Poly f ∧ ∀ q ≥ 2, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d D : ℕ), 0 < Fintype.card V →
      (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ D) → D ≤ d * q → f q ≤ D →
      Free t (Rich G k B) → ∀ U : Finset V, Fintype.card V ≤ U.card * q →
      ∀ F : V → Finset V, (∀ x, (F x).card ≤ H) →
      ∃ x ∈ U, ∃ W ⊆ U, D ^ k ≤ W.card * f q ∧ ∀ y ∈ W, Link G k x y (F x ∪ F y) := by
  obtain ⟨g, hg, _, hthin⟩ := thinning k h B t k hk hT
  have hp : Poly (cost k h t) := (Poly.const _).mul ((Poly.const _).mul (Poly.var.pow (2 + k)))
  let T := fun q => cost k h t q + 2
  have hTg : Poly (fun q => g (T q)) := hg.comp hp
  let f := fun q => penalty k B H * cost k h t q + g (T q) + g (T q) ^ 2
  have hpoly : Poly f := (((Poly.const _).mul hp).add hTg).add (hTg.pow 2)
  refine ⟨f, hpoly, ?_⟩
  intro q hq V _ _ G _ d D hN hd hD hratio hfD hfree U hU F hF
  unfold f at hfD ⊢
  obtain ⟨s, hs, hclean, hline, hc⟩ := clean_paths hd hD hk hh hfree U F hF
  have hw := clean_bound (by omega : 0 < k) hN hU hratio (by omega) hc
  obtain ⟨u, hu, hl, hmass⟩ := hthin (T q) (by unfold T; omega) V G D hD (by omega) hfree s hs
    hclean (hw.trans (Nat.mul_le_mul_left _ (by unfold T; omega)))
  have hu0 : U.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, zero_mul] at hU; omega
  obtain ⟨x, hx, W, hW, he, ha⟩ := star_of_light hN U hu0 F (hs.mono hu) hl
    (fun p h => hline p (hu h)) hmass
  exact ⟨x, hx, W, hW, he.trans (Nat.mul_le_mul_left _ (by omega)), ha⟩

private structure Bags (U Z : Finset V) (F : V → Finset V) (k D H : ℕ) : Prop where
  global : Z.card ≤ H
  size : ∀ x, (F x).card ≤ H
  self : ∀ x ∈ U, x ∈ F x
  hits : ∀ x, ∀ T ⊆ U, (∀ y ∈ T, x ∈ F y) → T.card ≤ H * D ^ (k - 1)

variable {U W Z : Finset V} {F : V → Finset V} {x : V}

private theorem Bags.exclude (hbag : Bags U Z F k D H) (hW : W ⊆ U) (x : V) :
    ∃ T ⊆ W, W.card ≤ T.card + H * H * D ^ (k - 1) ∧ ∀ y ∈ T, Disjoint (F x) (F y) := by
  classical
  let P := fun y => Disjoint (F x) (F y)
  let A := W.filter fun y => ¬ P y
  have hcard : A.card ≤ H * H * D ^ (k - 1) := by
    rw [mul_assoc]
    refine (card_cover A (F x) (fun y z => z ∈ F y) (M := H * D ^ (k - 1)) ?_ ?_).trans
      (Nat.mul_le_mul_right _ (hbag.size _))
    · exact fun y hy => not_disjoint_iff.mp (mem_filter.mp hy).2
    · intro z _
      exact hbag.hits z _ ((filter_subset _ _).trans ((filter_subset _ _).trans hW))
        (fun _ h => (mem_filter.mp h).2)
  refine ⟨W.filter P, filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2⟩
  exact (card_filter_add_card_filter_not (s := W) P).symm.le.trans (Nat.add_le_add_left hcard _)

private theorem Bags.grow [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hbag : Bags U Z F k D H) (hD : ∀ v, G.degree v ≤ D) (hD1 : 1 ≤ D) (hW : W ⊆ U)
    (P : V → ℕ → V) (hP : ∀ y ∈ W, Line G k x y ((Z ∪ F x) ∪ (Z ∪ F y)) (P y)) :
    Bags W (Z ∪ F x) (fun y => F y ∪ body k (P y)) k D (H + H + k) := by
  classical
  refine ⟨(card_union_le _ _).trans ((Nat.add_le_add hbag.global (hbag.size _)).trans (by omega)),
    fun y => (card_union_le _ _).trans ((Nat.add_le_add (hbag.size _) (body_size _)).trans
      (by omega)), fun y hy => mem_union_left _ (hbag.self _ (hW hy)), ?_⟩
  intro v T hT hh
  let Q := fun y => v ∈ F y
  have h1 := hbag.hits v (T.filter Q) ((filter_subset _ _).trans (hT.trans hW))
    (fun _ h => (mem_filter.mp h).2)
  have h2 : (T.filter (fun y => ¬ Q y)).card ≤ k * D ^ (k - 1) := by
    have he := card_hit (r := k) hD hD1 x {v} (T.filter (fun y => ¬ Q y))
    rw [card_singleton, one_mul] at he
    apply he
    intro y hy
    obtain ⟨ht, hn⟩ := mem_filter.mp hy
    have hm := (mem_union.mp (hh y ht)).resolve_left hn
    have he' : ∃ i, i ∈ Ioo 0 k ∧ P y i = v := by simpa only [body, mem_image] using hm
    obtain ⟨i, hi, hvi⟩ := he'
    exact ⟨P y, (hP _ (hT ht)).mono (empty_subset _), i, (mem_Ioo.mp hi).1,
      (mem_Ioo.mp hi).2.le, mem_singleton.mpr hvi⟩
  have h3 := card_filter_add_card_filter_not (s := T) Q
  rw [add_mul, add_mul]; omega

private theorem pack_induction (k h B t n H : ℕ) (hk : k = 2 * h) (hh : 0 < h)
    (hT : B + k + 2 ≤ t) :
    ∃ f : ℕ → ℕ, Poly f ∧ ∀ q ≥ 2, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d D : ℕ), 0 < Fintype.card V →
      (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ D) → D ≤ d * q → f q ≤ D →
      1 ≤ D → Fintype.card V ≤ D ^ k * q → Free t (Rich G k B) →
      ∀ U : Finset V, Fintype.card V ≤ U.card * q → ∀ Z F, Bags U Z F k D H →
      Nonempty (Pack G k n U Z F) := by
  induction n generalizing H with
  | zero =>
    refine ⟨_, Poly.const 0, ?_⟩
    intros; exact ⟨Pack.zero _ _ _ _ _⟩
  | succ n ih =>
    obtain ⟨f, hf, hstar⟩ := star k h B t (H + H) hk hh hT
    obtain ⟨g, hg, hind⟩ := ih (H + H + k)
    let Q := fun q => q + 2 * f q * q + 2
    have hpoly : Poly (fun q => g (Q q)) :=
      hg.comp (Poly.var.add (((Poly.const 2).mul hf).mul Poly.var))
    let C := fun q => f q + H * H * (2 * f q) + g (Q q)
    have hp : Poly C := (hf.add ((Poly.const _).mul ((Poly.const _).mul hf))).add hpoly
    refine ⟨C, hp, ?_⟩
    intro q hq V _ _ G _ d D hN hd hD hratio hc hD1 hbig hfree U hu Z F hbag
    unfold C at hc
    obtain ⟨x, hx, W, hw, hmass, hlink⟩ := hstar q hq V G d D hN hd hD hratio (by omega)
      hfree U hu (fun y => Z ∪ F y)
      (fun y => (card_union_le _ _).trans (Nat.add_le_add hbag.global (hbag.size _)))
    obtain ⟨T, ht, hcard, hdis⟩ := hbag.exclude hw x
    have hT' : Fintype.card V ≤ T.card * Q q := by
      have ha : D ^ k ≤ T.card * (2 * f q) := by
        simpa using absorb (N := 1) (e := H * H) (k := k) (w := T.card) (m := f q)
          (by omega) (by omega : H * H * (2 * f q) ≤ D)
          (by simpa using hmass.trans (Nat.mul_le_mul_right (f q) hcard))
      refine hbig.trans ((Nat.mul_le_mul_right q ha).trans ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by unfold Q; omega)
    let P := fun y => if h : y ∈ T then (hlink y (ht h)).choose else fun _ => x
    have hP : ∀ y ∈ T, Line G k x y ((Z ∪ F x) ∪ (Z ∪ F y)) (P y) := by
      intro y hy
      simp only [P, hy, dite_true]
      exact (hlink y (ht hy)).choose_spec
    have hQ : q ≤ Q q := by unfold Q; omega
    obtain ⟨A⟩ := hind (Q q) (by omega) V G d D hN hd hD
      (hratio.trans (Nat.mul_le_mul_left _ hQ)) (by omega) hD1
      (hbig.trans (Nat.mul_le_mul_left _ hQ)) hfree T hT' _ _
      (hbag.grow hD hD1 (ht.trans hw) P hP)
    exact pack_step hx (ht.trans hw) (fun e => (hP _ e).ne (by omega) rfl) hdis P hP A

private theorem finite_core (k n : ℕ) (hk : 2 ≤ k) (he : Even k) :
    ∃ e : ℕ, ∀ q : ℕ, 2 ≤ q → ∀ (V : Type) [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d D : ℕ), 0 < Fintype.card V →
      (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ D) → D ≤ d * q → q ^ e ≤ D →
      Fintype.card V ≤ D ^ k * q → ContainsCopy (subdivision (⊤ : SimpleGraph (Fin n)) k) G := by
  classical
  obtain ⟨h, hh⟩ := he
  have hk' : k = 2 * h := by omega
  let B := n + n ^ 2 * k
  let t := B + k + 2
  obtain ⟨f, ⟨e, he⟩, hind⟩ := pack_induction k h B t n 1 hk' (by omega) le_rfl
  refine ⟨e, ?_⟩
  intro q hq V _ G _ d D hN hd hD hratio hc hbig
  by_contra hn
  have hfree : Free t (Rich G k B) := free_of_no_copy hk le_rfl (by unfold t B; omega) hn
  have hD1 : 1 ≤ D := (one_le_pow₀ (by omega : 1 ≤ q)).trans hc
  have hbag : Bags (univ : Finset V) ∅ (fun x => {x}) k D 1 := by
    refine ⟨by simp, by simp, by simp, ?_⟩
    intro x T _ hT
    have hsub : T ⊆ {x} := fun y hy => mem_singleton.mpr (mem_singleton.mp (hT y hy)).symm
    exact (card_le_card hsub).trans (by rw [card_singleton, one_mul]; exact one_le_pow₀ hD1)
  have hu : Fintype.card V ≤ (univ : Finset V).card * q := by
    rw [card_univ]; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨A⟩ := hind q hq V G d D hN hd hD hratio ((he q hq).trans hc) hD1 hbig hfree
    univ hu _ _ hbag
  exact hn (A.copy hk hbag.self)

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted.Long

-- The almost-regular case

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted

private theorem scale (k e : ℕ) (hk : 2 ≤ k) (K : ℝ) :
    ∃ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N ∧ ∃ q : ℕ, 2 ≤ q ∧ K ≤ q ∧
      ∀ D : ℕ, (N : ℝ) ^ (1 / (k : ℝ) - ε) ≤ D → q ^ e ≤ D ∧ N ≤ D ^ k * q := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let a := 1 / (2 * (k : ℝ) * (e + 1))
  have ha : 0 < a := by unfold a; positivity
  let ε := a / (k : ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  let C := max K 2
  have hC : 2 ≤ C := le_max_right _ _
  have hc : 0 < C := by linarith
  refine ⟨ε, hε, max 1 ⌈C ^ (1 / a)⌉₊, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0 : (0 : ℝ) < N := by linarith
  have hbig : C ≤ (N : ℝ) ^ a := by
    have h1 : C ^ (1 / a) ≤ (N : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans hN)
    calc
      _ = (C ^ (1 / a)) ^ a := by
        rw [← Real.rpow_mul hc.le, one_div_mul_cancel ha.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 ha.le
  let q := ⌈(N : ℝ) ^ a⌉₊
  have hq : (N : ℝ) ^ a ≤ q := Nat.le_ceil _
  have hq2 : (2 : ℝ) ≤ q := (hC.trans hbig).trans hq
  refine ⟨hN1, q, by exact_mod_cast hq2, ((le_max_left K 2).trans hbig).trans hq, ?_⟩
  intro D hD
  have hq' : (q : ℝ) ≤ (N : ℝ) ^ (2 * a) := by
    rw [two_mul, Real.rpow_add hn0]
    have hlt : (q : ℝ) < (N : ℝ) ^ a + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [hC.trans hbig]
  have ha' : 2 * a * e ≤ 1 / k - ε := by
    have h1 : 2 * a * (e + 1) = 1 / k := by unfold a; field_simp
    have h2 : ε ≤ a := (div_le_iff₀ hk0).mpr (by nlinarith)
    linarith
  constructor
  · have h : (q : ℝ) ^ e ≤ D := calc
      _ ≤ ((N : ℝ) ^ (2 * a)) ^ e := by gcongr
      _ = (N : ℝ) ^ (2 * a * e) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      _ ≤ (N : ℝ) ^ (1 / (k : ℝ) - ε) := Real.rpow_le_rpow_of_exponent_le hn ha'
      _ ≤ _ := hD
    exact_mod_cast h
  · have he : (1 / (k : ℝ) - ε) * k + a = 1 := by unfold ε; field_simp; ring
    have h : (N : ℝ) ≤ (D : ℝ) ^ k * q := calc
      _ = (N : ℝ) ^ ((1 / (k : ℝ) - ε) * k + a) := by rw [he, Real.rpow_one]
      _ = ((N : ℝ) ^ (1 / (k : ℝ) - ε)) ^ k * (N : ℝ) ^ a := by
        rw [Real.rpow_add hn0, Real.rpow_mul hn0.le, Real.rpow_natCast]
      _ ≤ _ := by gcongr
    exact_mod_cast h

private theorem almostRegular_core (k t : ℕ) (hk : 2 ≤ k) (he : Even k) (K : ℝ) :
    ∃ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (∀ v, (Fintype.card V : ℝ) ^ (1 / (k : ℝ) - ε) ≤ G.degree v) →
      (∀ v w, (G.degree v : ℝ) ≤ K * G.degree w) →
      ContainsCopy (subdivision (⊤ : SimpleGraph (Fin t)) k) G := by
  classical
  obtain ⟨e, hf⟩ := Long.finite_core k t hk he
  obtain ⟨ε, hε, N₀, hq⟩ := scale k e hk K
  refine ⟨ε, hε, N₀, ?_⟩
  intro V _ G _ hN hlo hratio
  obtain ⟨hn, q, hq2, hK, hs⟩ := hq _ hN
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_min_image Finset.univ (fun v => G.degree v) Finset.univ_nonempty
  obtain ⟨y, _, hy⟩ :=
    Finset.exists_max_image Finset.univ (fun v => G.degree v) Finset.univ_nonempty
  obtain ⟨hD, hbig⟩ := hs _ (hlo y)
  refine hf q hq2 V G (G.degree x) (G.degree y) hn (fun v => hx _ (Finset.mem_univ v))
    (fun v => hy _ (Finset.mem_univ v)) ?_ hD hbig
  have h : (G.degree y : ℝ) ≤ (q : ℝ) * G.degree x :=
    (hratio y x).trans (mul_le_mul_of_nonneg_right hK (by positivity))
  rw [mul_comm]; exact_mod_cast h

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted

namespace MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted

open Classical in
/- Edge bound transfers to `ex`. -/
private theorem ex_le_of_forall {V : Type} {n : ℕ} {F : SimpleGraph V} {B : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), ¬ ContainsCopy F G → G.edgeFinset.card ≤ B) :
    ex n F ≤ B := by
  unfold ex
  apply csSup_le'
  rintro e ⟨G, hG, rfl⟩
  exact h G hG

/- A copy of the subdivision of the complete graph contains one of `H`. -/
private theorem containsCopy_of_top {m k : ℕ} (H : SimpleGraph (Fin m)) {W : Type}
    (G : SimpleGraph W) (h : ContainsCopy (subdivision (⊤ : SimpleGraph (Fin m)) k) G) :
    ContainsCopy (subdivision H k) G := by
  obtain ⟨f, hf⟩ := h
  let g : (Fin m ⊕ ({p : Fin m × Fin m // p.1 < p.2 ∧ H.Adj p.1 p.2} × Fin (k - 1))) →
      (Fin m ⊕ ({p : Fin m × Fin m // p.1 < p.2 ∧ (⊤ : SimpleGraph (Fin m)).Adj p.1 p.2} ×
        Fin (k - 1))) :=
    Sum.map id (Prod.map (fun e => ⟨e.1, e.2.1, ne_of_lt e.2.1⟩) id)
  have hg : Function.Injective g := by
    refine Sum.map_injective.2 ⟨Function.injective_id, ?_⟩
    rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨b, hb⟩, s'⟩ hab
    simp only [Prod.map, Prod.mk.injEq, Subtype.mk.injEq, id] at hab
    obtain ⟨rfl, rfl⟩ := hab
    rfl
  refine ⟨⟨f ∘ g, f.injective.comp hg⟩, fun u v huv => hf _ _ ?_⟩
  simp only [subdivision, SimpleGraph.fromRel_adj] at huv ⊢
  refine ⟨hg.ne huv.1, ?_⟩
  rcases u with i | ⟨⟨e, he⟩, s⟩ <;> rcases v with j | ⟨⟨e', he'⟩, s'⟩ <;>
    simp_all [g, Subtype.ext_iff]

/- A copy in a subgraph of an induced subgraph is a copy in the graph. -/
private theorem containsCopy_of_le_induce {U W : Type} {F : SimpleGraph U} {G : SimpleGraph W}
    {s : Set W} {G' : SimpleGraph s} (hle : G' ≤ G.induce s) (h : ContainsCopy F G') :
    ContainsCopy F G := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans (Function.Embedding.subtype _), fun u v huv => by
    simpa using hle (hf u v huv)⟩

private theorem sum_card_filter_swap {α β : Type*} (s : Finset α) (u : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (u.filter (P a)).card = ∑ b ∈ u, (s.filter (fun a => P a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

section Regularization

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/- Ordered pairs of adjacent vertices of `s`. -/
private def pairsIn (s : Finset V) : ℕ := ((s ×ˢ s).filter fun p => G.Adj p.1 p.2).card

/- The number of neighbours of `v` in `s`. -/
private def dg (s : Finset V) (v : V) : ℕ := (G.neighborFinset v ∩ s).card

private theorem pairsIn_eq_sum (s : Finset V) : pairsIn G s = ∑ v ∈ s, dg G s v := by
  rw [pairsIn, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dg, ← Finset.card_filter]
  congr 1; ext u; simp [and_comm]

private theorem dg_erase {s : Finset V} {v : V} (hv : v ∈ s) (u : V) :
    dg G s u = dg G (s.erase v) u + if G.Adj u v then 1 else 0 := by
  rw [dg, dg, Finset.inter_erase]
  split_ifs with h
  · rw [Finset.card_erase_add_one]
    simp [h, hv]
  · rw [Finset.erase_eq_of_notMem (by simp [h])]
    simp

private theorem pairsIn_erase {s : Finset V} {v : V} (hv : v ∈ s) :
    pairsIn G s = pairsIn G (s.erase v) + 2 * dg G s v := by
  rw [pairsIn_eq_sum, pairsIn_eq_sum, ← Finset.add_sum_erase _ _ hv]
  have h1 : ∑ u ∈ s.erase v, dg G s u = ∑ u ∈ s.erase v, dg G (s.erase v) u +
      ∑ u ∈ s.erase v, (if G.Adj u v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => dg_erase G hv u
  have h2 : ∑ u ∈ s.erase v, (if G.Adj u v then 1 else 0) = dg G s v := by
    rw [← Finset.card_filter, dg]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨-, hu⟩, hadj⟩; exact ⟨hadj.symm, hu⟩
    · rintro ⟨hadj, hu⟩; exact ⟨⟨G.ne_of_adj hadj |>.symm, hu⟩, hadj.symm⟩
  omega

omit [DecidableEq V] in
private theorem pairsIn_univ : pairsIn G Finset.univ = 2 * G.edgeFinset.card := by
  rw [SimpleGraph.two_mul_card_edgeFinset, pairsIn, Finset.univ_product_univ]

private theorem degree_induce_eq (s : Finset V) (v : (s : Set V)) :
    (G.induce (s : Set V)).degree v = dg G s v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, dg]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨by simpa using hw, by simp⟩
  · intro w₁ _ w₂ _ h; exact Subtype.ext h
  · intro u hu
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
    exact ⟨⟨u, by simpa using hu.2⟩, by rw [SimpleGraph.mem_neighborFinset]; simpa using hu.1, rfl⟩

private theorem dg_mono {s s' : Finset V} (h : s ⊆ s') (v : V) : dg G s v ≤ dg G s' v :=
  Finset.card_le_card (Finset.inter_subset_inter_left h)

omit [Fintype V] [DecidableEq V] in
private theorem pairsIn_le_sq (s : Finset V) : pairsIn G s ≤ s.card ^ 2 := by
  rw [pairsIn, sq, ← Finset.card_product]
  exact Finset.card_filter_le _ _

private theorem dg_union_sdiff {S s : Finset V} (hS : S ⊆ s) (v : V) :
    dg G s v = dg G S v + dg G (s \ S) v := by
  rw [dg, dg, dg, ← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hS]
  · exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.disjoint_sdiff)

private theorem pairsIn_split {S s : Finset V} (hS : S ⊆ s) :
    pairsIn G s = pairsIn G S + pairsIn G (s \ S) + 2 * ∑ v ∈ s \ S, dg G S v := by
  rw [pairsIn_eq_sum, pairsIn_eq_sum, pairsIn_eq_sum, ← Finset.sum_sdiff hS]
  simp only [dg_union_sdiff G hS, Finset.sum_add_distrib]
  have hswap : ∑ v ∈ S, dg G (s \ S) v = ∑ v ∈ s \ S, dg G S v := by
    have h1 : ∀ (A B : Finset V) (v : V), dg G A v = (A.filter fun w => G.Adj v w).card := by
      intro A B v; rw [dg]; congr 1; ext w; simp [and_comm]
    simp only [h1 _ S]
    rw [show (∑ v ∈ S, ((s \ S).filter fun w => G.Adj v w).card) =
        ∑ v ∈ S, ((s \ S).filter fun w => G.Adj w v).card by
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1; ext w; simp [G.adj_comm]]
    exact (sum_card_filter_swap S (s \ S) (fun v w => G.Adj w v))
  omega

omit [Fintype V] [DecidableEq V] in
private theorem exists_subset_large_sum_aux (f : V → ℕ) : ∀ (n : ℕ) (W : Finset V), W.card = n →
    ∀ r, r ≤ n → ∃ W' ⊆ W, W'.card = r ∧ r * ∑ v ∈ W, f v ≤ n * ∑ v ∈ W', f v := by
  classical
  intro n
  induction n with
  | zero =>
    intro W hW r hr
    refine ⟨∅, Finset.empty_subset _, by simp; omega, by simp; omega⟩
  | succ n ih =>
    intro W hW r hr
    rcases Nat.lt_or_ge r (n + 1) with hlt | hge
    · have hne : W.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image W f hne
      have hW1 : (W.erase w).card = n := by rw [Finset.card_erase_of_mem hw]; omega
      obtain ⟨W', hW'sub, hW'card, hW'sum⟩ := ih (W.erase w) hW1 r (by omega)
      refine ⟨W', hW'sub.trans (Finset.erase_subset _ _), hW'card, ?_⟩
      have hsplit : ∑ v ∈ W, f v = f w + ∑ v ∈ W.erase w, f v := (Finset.add_sum_erase _ _ hw).symm
      have hmean : (n + 1) * f w ≤ ∑ v ∈ W, f v := by
        calc (n + 1) * f w = ∑ _v ∈ W, f w := by simp [hW]
          _ ≤ ∑ v ∈ W, f v := Finset.sum_le_sum fun v hv => hmin v hv
      have hstep : n * ∑ v ∈ W, f v ≤ (n + 1) * ∑ v ∈ W.erase w, f v := by
        rw [hsplit] at hmean ⊢; nlinarith
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; have : r = 0 := by omega
        subst this; simp
      · have : n * (r * ∑ v ∈ W, f v) ≤ n * ((n + 1) * ∑ v ∈ W', f v) := by
          calc n * (r * ∑ v ∈ W, f v) = r * (n * ∑ v ∈ W, f v) := by ring
            _ ≤ r * ((n + 1) * ∑ v ∈ W.erase w, f v) := Nat.mul_le_mul_left _ hstep
            _ = (n + 1) * (r * ∑ v ∈ W.erase w, f v) := by ring
            _ ≤ (n + 1) * (n * ∑ v ∈ W', f v) := Nat.mul_le_mul_left _ hW'sum
            _ = n * ((n + 1) * ∑ v ∈ W', f v) := by ring
        exact Nat.le_of_mul_le_mul_left this hn
    · have hr' : r = n + 1 := by omega
      subst hr'
      exact ⟨W, le_rfl, hW, le_rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem exists_subset_large_sum (f : V → ℕ) (W : Finset V) (r : ℕ) (hr : r ≤ W.card) :
    ∃ W' ⊆ W, W'.card = r ∧ r * ∑ v ∈ W, f v ≤ W.card * ∑ v ∈ W', f v :=
  exists_subset_large_sum_aux f W.card W rfl r hr

private theorem exists_minDegree_subset (T : Finset V) (D₀ : ℝ)
    (h : 2 * D₀ * T.card < pairsIn G T) :
    ∃ T' ⊆ T, T'.Nonempty ∧ ∀ v ∈ T', D₀ ≤ dg G T' v := by
  obtain ⟨T', hT'mem, hmax⟩ := Finset.exists_max_image T.powerset
    (fun T' => (pairsIn G T' : ℝ) - 2 * D₀ * T'.card) ⟨T, Finset.mem_powerset_self T⟩
  have hT'sub : T' ⊆ T := Finset.mem_powerset.1 hT'mem
  have hpos : 0 < (pairsIn G T' : ℝ) - 2 * D₀ * T'.card :=
    lt_of_lt_of_le (by linarith) (hmax T (Finset.mem_powerset_self T))
  refine ⟨T', hT'sub, ?_, fun v hv => ?_⟩
  · rcases T'.eq_empty_or_nonempty with h0 | h0
    · subst h0; simp [pairsIn] at hpos
    · exact h0
  · have h1 := hmax (T'.erase v) (Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hT'sub))
    have h2 : (pairsIn G T' : ℝ) = pairsIn G (T'.erase v) + 2 * dg G T' v := by
      exact_mod_cast pairsIn_erase G hv
    have h3 : ((T'.erase v).card : ℝ) = T'.card - 1 := by
      rw [Finset.card_erase_of_mem hv, Nat.cast_sub (Finset.card_pos.2 ⟨v, hv⟩)]; simp
    rw [h3] at h1
    linarith

/- The balanced case of the regularization step. -/
private theorem balanced_part (s T : Finset V) (hTs : T ⊆ s) {A α γ τ : ℝ} (hα0 : 0 < α)
    (hγ0 : 0 < γ) (hA0 : 0 < A)
    (hD : A * (s.card : ℝ) ^ (α / 2) / 4 * (4 * T.card) ≤ pairsIn G T)
    (hTpos : 0 < (pairsIn G T : ℝ))
    (hτ : ∀ v ∈ T, (dg G s v : ℝ) ≤ τ) (hτD : τ ≤ 16 / γ * (A * (s.card : ℝ) ^ (α / 2) / 4))
    (hmA : (s.card : ℝ) ^ (α / 2) ≤ A) (hm1 : 1 ≤ (s.card : ℝ)) :
    ∃ T' : Finset V, A / 4 < T'.card ∧ (∀ v ∈ T', (T'.card : ℝ) ^ α / 4 ≤ dg G T' v) ∧
      (∀ v ∈ T', ∀ w ∈ T', (dg G T' v : ℝ) ≤ 16 / γ * dg G T' w) := by
  classical
  set m := s.card with hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h0 | h0
    · have he : pairsIn G (∅ : Finset V) = 0 := by simp [pairsIn]
      rw [h0, he] at hTpos; simp at hTpos
    · exact h0
  have hTcard : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 hTne
  set D : ℝ := A * (m : ℝ) ^ (α / 2) / 4 with hDdef
  set D₀ : ℝ := (pairsIn G T : ℝ) / (4 * T.card) with hD₀
  have hD₀lt : 2 * D₀ * T.card < pairsIn G T := by
    have e : 2 * D₀ * T.card = (pairsIn G T : ℝ) / 2 := by
      rw [hD₀]; field_simp; ring
    rw [e]; linarith
  have hDD₀ : D ≤ D₀ := by
    rw [hD₀, le_div_iff₀ (by positivity)]; exact hD
  obtain ⟨T', hT'T, hT'ne, hT'deg⟩ := exists_minDegree_subset G T D₀ hD₀lt
  have hm1' : (1 : ℝ) ≤ (m : ℝ) ^ (α / 2) := Real.one_le_rpow hm1 (by positivity)
  have hT's : T' ⊆ s := hT'T.trans hTs
  refine ⟨T', ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hT'ne
    have h1 : dg G T' v < T'.card := by
      refine Finset.card_lt_card ⟨Finset.inter_subset_right, fun h => ?_⟩
      have := h hv
      simp at this
    have h2 : D₀ < T'.card := lt_of_le_of_lt (hT'deg v hv) (by exact_mod_cast h1)
    have h3 : A / 4 ≤ D := by
      rw [hDdef]
      have : A * 1 ≤ A * (m : ℝ) ^ (α / 2) := by gcongr
      linarith
    linarith
  · intro v hv
    have h1 : (T'.card : ℝ) ≤ m := by exact_mod_cast Finset.card_le_card hT's
    have h2 : (T'.card : ℝ) ^ α ≤ (m : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) h1 hα0.le
    have h3 : (m : ℝ) ^ α = (m : ℝ) ^ (α / 2) * (m : ℝ) ^ (α / 2) := by
      rw [← Real.rpow_add hm0]; ring_nf
    have h4 : (m : ℝ) ^ (α / 2) * (m : ℝ) ^ (α / 2) ≤ A * (m : ℝ) ^ (α / 2) := by
      have : 0 ≤ (m : ℝ) ^ (α / 2) := by positivity
      exact mul_le_mul_of_nonneg_right hmA this
    have := hT'deg v hv
    have h5 : (m : ℝ) ^ α / 4 ≤ D := by rw [hDdef]; linarith
    linarith
  · intro v hv w hw
    have h1 : (dg G s v : ℝ) ≤ τ := hτ v (hT'T hv)
    have h2 : (dg G T' v : ℝ) ≤ dg G s v := by exact_mod_cast dg_mono G hT's v
    have h4 : 16 / γ * D ≤ 16 / γ * dg G T' w := by
      have := hT'deg w hw
      gcongr
      linarith
    linarith

/- Taking few vertices of `T` that carry many edges to `S`. -/
private theorem exists_dense_union (S T : Finset V) (hST : Disjoint S T) {γ M : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hTM : (T.card : ℝ) ≤ M) (hγM : 1 ≤ γ * M) (hT : T.Nonempty) :
    ∃ T'' ⊆ T, (T''.card : ℝ) ≤ γ * M + 1 ∧
      2 * γ * ∑ v ∈ T, (dg G S v : ℝ) ≤ pairsIn G (S ∪ T'') := by
  classical
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 hT
  set r : ℕ := min T.card ⌈γ * M⌉₊ with hr
  obtain ⟨T'', hT''T, hT''card, hT''sum⟩ :=
    exists_subset_large_sum (fun v => dg G S v) T r (min_le_left _ _)
  have hsumR : γ * ∑ v ∈ T, (dg G S v : ℝ) ≤ ∑ v ∈ T'', (dg G S v : ℝ) := by
    have h1 : (r : ℝ) * ∑ v ∈ T, (dg G S v : ℝ) ≤ T.card * ∑ v ∈ T'', (dg G S v : ℝ) := by
      exact_mod_cast hT''sum
    have h2 : γ * T.card ≤ r := by
      rcases le_total T.card ⌈γ * M⌉₊ with h | h
      · rw [hr, min_eq_left h]
        have : γ * T.card ≤ 1 * T.card := by gcongr
        linarith
      · rw [hr, min_eq_right h]
        calc γ * T.card ≤ γ * M := by gcongr
          _ ≤ ⌈γ * M⌉₊ := Nat.le_ceil _
    have h0 : (0 : ℝ) ≤ ∑ v ∈ T, (dg G S v : ℝ) := by positivity
    have h3 : (T.card : ℝ) * (γ * ∑ v ∈ T, (dg G S v : ℝ)) ≤
        T.card * ∑ v ∈ T'', (dg G S v : ℝ) := by
      calc (T.card : ℝ) * (γ * ∑ v ∈ T, (dg G S v : ℝ))
          = (γ * T.card) * ∑ v ∈ T, (dg G S v : ℝ) := by ring
        _ ≤ r * ∑ v ∈ T, (dg G S v : ℝ) := by gcongr
        _ ≤ _ := h1
    exact le_of_mul_le_mul_left h3 hTc
  have hdisj : Disjoint S T'' := Finset.disjoint_of_subset_right hT''T hST
  have hs''S : (S ∪ T'') \ S = T'' := Finset.union_sdiff_cancel_left hdisj
  have hsplit'' := pairsIn_split G (Finset.subset_union_left : S ⊆ S ∪ T'')
  rw [hs''S] at hsplit''
  have hpairs'' : 2 * ∑ v ∈ T'', (dg G S v : ℝ) ≤ pairsIn G (S ∪ T'') := by
    have : 2 * ∑ v ∈ T'', dg G S v ≤ pairsIn G (S ∪ T'') := by omega
    exact_mod_cast this
  refine ⟨T'', hT''T, ?_, by linarith⟩
  rw [hT''card, hr]
  have h1 : ((min T.card ⌈γ * M⌉₊ : ℕ) : ℝ) ≤ (⌈γ * M⌉₊ : ℝ) := by
    exact_mod_cast min_le_right _ _
  have h2 : (⌈γ * M⌉₊ : ℝ) < γ * M + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/- Power arithmetic for the regularization step. -/
private theorem rpow_three_bound {A c γ m p : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hγ : 0 < γ) (hm : 0 ≤ m)
    (hcm : c ≤ 3 * γ * m) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    A * c ^ p ≤ 9 * γ ^ p * (A * m ^ p) := by
  have h3 : c ^ p ≤ (3 * γ * m) ^ p := Real.rpow_le_rpow hc hcm (by linarith)
  have h4 : (3 * γ * m) ^ p = (3 : ℝ) ^ p * γ ^ p * m ^ p := by
    rw [Real.mul_rpow (by positivity) hm, Real.mul_rpow (by norm_num) hγ.le]
  have h5 : (3 : ℝ) ^ p ≤ 9 := by
    calc (3 : ℝ) ^ p ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
      _ = 9 := by norm_num
  have h6 : 0 ≤ γ ^ p * m ^ p := by positivity
  calc A * c ^ p ≤ A * ((3 : ℝ) ^ p * γ ^ p * m ^ p) := by rw [← h4]; gcongr
    _ = A * ((3 : ℝ) ^ p * (γ ^ p * m ^ p)) := by ring
    _ ≤ A * (9 * (γ ^ p * m ^ p)) := by gcongr
    _ = 9 * γ ^ p * (A * m ^ p) := by ring

omit [Fintype V] [DecidableEq V] in
/- A minimal dense set is not much denser than required. -/
private theorem pairsIn_lt_of_minimal [Finite V] (s : Finset V) (φ : ℕ → ℝ)
    (hφmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (hm4 : 4 ≤ s.card) (hnot : ∀ s' : Finset V, s'.Nonempty → s'.card < s.card →
      (pairsIn G s' : ℝ) < 2 * φ s'.card) :
    (pairsIn G s : ℝ) < 4 * φ s.card := by
  classical
  let _ := Fintype.ofFinite V
  have hsne : s.Nonempty := Finset.card_pos.1 (by omega)
  have hdeg : ∀ v ∈ s, (pairsIn G s : ℝ) - 2 * φ s.card < 2 * dg G s v := by
    intro v hv
    have hne : (s.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      omega
    have hlt : (s.erase v).card < s.card := Finset.card_erase_lt_of_mem hv
    have h1 := hnot _ hne hlt
    have h2 : φ (s.erase v).card ≤ φ s.card := hφmono _ _ hlt.le
    have h3 : (pairsIn G s : ℝ) = pairsIn G (s.erase v) + 2 * dg G s v := by
      exact_mod_cast pairsIn_erase G hv
    linarith
  have h1 : ∑ v ∈ s, ((pairsIn G s : ℝ) - 2 * φ s.card) < ∑ v ∈ s, (2 * (dg G s v : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hsne hdeg
  have h2 : ∑ v ∈ s, (2 * (dg G s v : ℝ)) = 2 * pairsIn G s := by
    rw [← Finset.mul_sum, pairsIn_eq_sum]; push_cast; ring
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  rw [h2] at h1
  have hm4R : (4 : ℝ) ≤ s.card := by exact_mod_cast hm4
  have hP0 : (0 : ℝ) ≤ pairsIn G s := by positivity
  nlinarith

private theorem le_of_two_mul_rpow_le {A m p : ℝ} (hm1 : 1 ≤ m) (hp1 : 1 ≤ p)
    (h : 2 * A * m ^ p ≤ m ^ (2 : ℝ)) : A ≤ m := by
  have hm0 : 0 < m := by linarith
  have e : m ^ (2 : ℝ) = m ^ p * m ^ (2 - p) := by
    rw [← Real.rpow_add hm0]; ring_nf
  have hpos : 0 < m ^ p := by positivity
  have h3 : 2 * A ≤ m ^ (2 - p) := by
    rw [e] at h
    have : m ^ p * (2 * A) ≤ m ^ p * m ^ (2 - p) := by linarith
    exact le_of_mul_le_mul_left this hpos
  have h4 : m ^ (2 - p) ≤ m := by
    calc m ^ (2 - p) ≤ m ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      _ = m := Real.rpow_one _
  linarith

/- The regularization step on a general vertex type. -/
private theorem exists_balanced_set {α γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1 / 4) (hγα : γ ^ (α / 2) ≤ 1 / 36)
    (hA4 : 4 ≤ (Fintype.card V : ℝ) ^ (α / 2)) (hAγ : 1 / γ ≤ (Fintype.card V : ℝ) ^ (α / 2))
    (hE : (Fintype.card V : ℝ) ^ (1 + α) ≤ G.edgeFinset.card) :
    ∃ s : Finset V, (Fintype.card V : ℝ) ^ (α / 2) / 4 < s.card ∧
      (∀ v ∈ s, (s.card : ℝ) ^ α / 4 ≤ dg G s v) ∧
      (∀ v ∈ s, ∀ w ∈ s, (dg G s v : ℝ) ≤ 16 / γ * dg G s w) := by
  classical
  set n := Fintype.card V with hn
  set A : ℝ := (n : ℝ) ^ (α / 2) with hA
  set p : ℝ := 1 + α / 2 with hp
  have hn1 : (1 : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      rw [hA, h0, Nat.cast_zero, Real.zero_rpow (by positivity)] at hA4; linarith
    · exact_mod_cast h0
  have hn0 : (0 : ℝ) < n := by linarith
  have hA0 : 0 < A := by positivity
  have hp1 : 1 ≤ p := by rw [hp]; linarith
  have hp2 : p ≤ 2 := by rw [hp]; linarith
  let φ : ℕ → ℝ := fun m => A * (m : ℝ) ^ p
  have hφmono : ∀ a b : ℕ, a ≤ b → φ a ≤ φ b := fun a b h => by
    change A * (a : ℝ) ^ p ≤ A * (b : ℝ) ^ p
    gcongr
  let Q : Finset (Finset V) := Finset.univ.powerset.filter
    (fun s => s.Nonempty ∧ 2 * φ s.card ≤ pairsIn G s)
  have hQ : ∀ s : Finset V, s ∈ Q ↔ s.Nonempty ∧ 2 * φ s.card ≤ pairsIn G s := by
    intro s; simp [Q]
  have hunivQ : (Finset.univ : Finset V) ∈ Q := by
    rw [hQ]
    refine ⟨Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (by exact_mod_cast hn0)), ?_⟩
    rw [pairsIn_univ, Finset.card_univ]
    have e : φ n = (n : ℝ) ^ (1 + α) := by
      change A * (n : ℝ) ^ p = _
      rw [hA, hp, ← Real.rpow_add hn0]; ring_nf
    rw [e]; push_cast; linarith
  obtain ⟨s, hsQ, hmin⟩ := Finset.exists_min_image Q Finset.card ⟨_, hunivQ⟩
  have hsQ' := (hQ s).1 hsQ
  have hnotQ : ∀ s' : Finset V, s'.Nonempty → s'.card < s.card →
      (pairsIn G s' : ℝ) < 2 * φ s'.card := fun s' hne hlt => by
    by_contra h; push Not at h
    exact absurd (hmin s' ((hQ s').2 ⟨hne, h⟩)) (by omega)
  set m := s.card with hm
  have hm1 : (1 : ℝ) ≤ m := by
    have := Finset.card_pos.2 hsQ'.1; exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by linarith
  have hAm : A ≤ m := by
    refine le_of_two_mul_rpow_le hm1 hp1 ?_
    have h1 : (pairsIn G s : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast pairsIn_le_sq G s
    have e2 : (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e2]
    have := hsQ'.2
    have e : φ m = A * (m : ℝ) ^ p := rfl
    linarith
  have hm4 : (4 : ℝ) ≤ m := hA4.trans hAm
  have hm4N : 4 ≤ m := by exact_mod_cast hm4
  have hmγ : 1 / γ ≤ m := hAγ.trans hAm
  have hupper : (pairsIn G s : ℝ) < 4 * φ m := pairsIn_lt_of_minimal G s φ hφmono hm4N hnotQ
  have hlower : 2 * φ m ≤ (pairsIn G s : ℝ) := hsQ'.2
  have hφm : 0 < φ m := by positivity
  set τ : ℝ := 4 / γ * φ m / m with hτ
  set S := s.filter (fun v => τ < dg G s v) with hSdef
  have hSs : S ⊆ s := Finset.filter_subset _ _
  have hScard : (S.card : ℝ) < γ * m := by
    have h1 : (S.card : ℝ) * τ ≤ ∑ v ∈ S, (dg G s v : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2.le
    have h2 : ∑ v ∈ S, (dg G s v : ℝ) ≤ pairsIn G s := by
      rw [pairsIn_eq_sum]; push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg hSs (fun _ _ _ => by positivity)
    have hτpos : 0 < τ := by positivity
    have h4 : τ * (γ * m) = 4 * φ m := by
      rw [hτ]; field_simp
    nlinarith
  set T := s \ S with hTdef
  have hsplitR : (pairsIn G s : ℝ) = pairsIn G S + pairsIn G T +
      2 * ∑ v ∈ T, (dg G S v : ℝ) := by exact_mod_cast pairsIn_split G hSs
  have hTm : (T.card : ℝ) ≤ m := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hφform : φ m / (4 * m) = A * (m : ℝ) ^ (α / 2) / 4 := by
    change A * (m : ℝ) ^ p / (4 * m) = A * (m : ℝ) ^ (α / 2) / 4
    rw [hp, Real.rpow_add hm0, Real.rpow_one]; field_simp
  by_cases hC : (pairsIn G s : ℝ) / 2 ≤ pairsIn G T
  · have hmA : (m : ℝ) ^ (α / 2) ≤ A := by
      have : (m : ℝ) ≤ n := by exact_mod_cast Finset.card_le_univ s
      rw [hA]; exact Real.rpow_le_rpow (by positivity) this (by positivity)
    have hD : A * (m : ℝ) ^ (α / 2) / 4 * (4 * T.card) ≤ pairsIn G T := by
      rw [← hφform]
      have e : φ m / (4 * m) * (4 * T.card) = φ m * T.card / m := by field_simp
      rw [e, div_le_iff₀ hm0]
      have : φ m * T.card ≤ φ m * m := by gcongr
      nlinarith
    have hτT : ∀ v ∈ T, (dg G s v : ℝ) ≤ τ := by
      intro v hv
      have hvS : v ∉ S := (Finset.mem_sdiff.1 hv).2
      by_contra h; push Not at h
      exact hvS (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hv).1, h⟩)
    have hτD : τ ≤ 16 / γ * (A * (m : ℝ) ^ (α / 2) / 4) := by
      rw [← hφform, hτ]; apply le_of_eq; field_simp; ring
    exact balanced_part G s T Finset.sdiff_subset hα0 hγ0 hA0 hD (by linarith) hτT hτD hmA hm1
  · exfalso
    have hγp : 9 * γ ^ p ≤ γ / 4 := by
      have h7 : γ ^ p = γ * γ ^ (α / 2) := by
        rw [hp, Real.rpow_add hγ0, Real.rpow_one]
      have : γ * γ ^ (α / 2) ≤ γ * (1 / 36) := mul_le_mul_of_nonneg_left hγα hγ0.le
      rw [h7]; linarith
    have hγφ : 9 * γ ^ p * φ m ≤ γ / 4 * φ m := mul_le_mul_of_nonneg_right hγp hφm.le
    have hγφ' : γ * φ m ≤ 1 / 4 * φ m := mul_le_mul_of_nonneg_right hγ1 hφm.le
    have hγm : γ * m ≤ 1 / 4 * m := mul_le_mul_of_nonneg_right hγ1 hm0.le
    have hγm0 : 0 ≤ γ * m := by positivity
    by_cases hAcase : (pairsIn G s : ℝ) / 4 ≤ pairsIn G S
    · have hSne : S.Nonempty := by
        rcases S.eq_empty_or_nonempty with h0 | h0
        · have he : pairsIn G (∅ : Finset V) = 0 := by simp [pairsIn]
          rw [h0, he] at hAcase; push_cast at hAcase; linarith
        · exact h0
      have hSlt : S.card < m := by
        have : (S.card : ℝ) < m := by linarith
        exact_mod_cast this
      have h1 := hnotQ S hSne hSlt
      have h2 : φ S.card ≤ 9 * γ ^ p * φ m :=
        rpow_three_bound hA0.le (by positivity : (0 : ℝ) ≤ S.card) hγ0 hm0.le
          (by linarith : (S.card : ℝ) ≤ 3 * γ * m) hp1 hp2
      linarith
    · push Not at hC hAcase
      have hcross : φ m / 4 < ∑ v ∈ T, (dg G S v : ℝ) := by linarith
      have hTne : T.Nonempty := by
        rcases T.eq_empty_or_nonempty with h0 | h0
        · rw [h0] at hcross; simp at hcross; linarith
        · exact h0
      have hγm1 : 1 ≤ γ * m := by
        have := mul_le_mul_of_nonneg_left hmγ hγ0.le
        rwa [mul_one_div_cancel hγ0.ne'] at this
      obtain ⟨T'', -, hT''le, hpairs''⟩ := exists_dense_union G S T Finset.disjoint_sdiff hγ0
        (by linarith) hTm hγm1 hTne
      have hcard'' : ((S ∪ T'').card : ℝ) ≤ 3 * γ * m := by
        have h1 : ((S ∪ T'').card : ℝ) ≤ S.card + T''.card := by
          exact_mod_cast Finset.card_union_le _ _
        linarith
      have hlt'' : (S ∪ T'').card < m := by
        have : ((S ∪ T'').card : ℝ) < m := by linarith
        exact_mod_cast this
      have hcr : 2 * γ * (φ m / 4) < 2 * γ * ∑ v ∈ T, (dg G S v : ℝ) :=
        mul_lt_mul_of_pos_left hcross (by positivity)
      have hpos'' : (0 : ℝ) < pairsIn G (S ∪ T'') := by
        have : 0 < 2 * γ * (φ m / 4) := by positivity
        linarith
      have hne'' : (S ∪ T'').Nonempty := by
        rcases (S ∪ T'').eq_empty_or_nonempty with h0 | h0
        · have he : pairsIn G (∅ : Finset V) = 0 := by simp [pairsIn]
          rw [h0, he] at hpos''; simp at hpos''
        · exact h0
      have h1 := hnotQ _ hne'' hlt''
      have h2 : φ (S ∪ T'').card ≤ 9 * γ ^ p * φ m :=
        rpow_three_bound hA0.le (by positivity) hγ0 hm0.le hcard'' hp1 hp2
      linarith

end Regularization

open Classical in
/- Regularization: a graph with `n ^ (1 + α)` edges has an induced
subgraph on polynomially many vertices whose degrees are at least `|s| ^ α / 4` and within a
factor `K` of each other, uniformly for `α₀ ≤ α ≤ 1 / 2`. -/
private theorem exists_balanced_subgraph (α₀ : ℝ) (h0 : 0 < α₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ β > (0 : ℝ), ∃ N₁ : ℕ, ∀ α : ℝ, α₀ ≤ α → α ≤ 1 / 2 →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), N₁ ≤ n → (n : ℝ) ^ (1 + α) ≤ G.edgeFinset.card →
      ∃ s : Finset (Fin n), (n : ℝ) ^ β ≤ s.card ∧
        (∀ v : (s : Set (Fin n)), (s.card : ℝ) ^ α / 4 ≤ (G.induce (s : Set (Fin n))).degree v) ∧
        (∀ v w : (s : Set (Fin n)), ((G.induce (s : Set (Fin n))).degree v : ℝ) ≤
          K * (G.induce (s : Set (Fin n))).degree w) := by
  classical
  set x : ℝ := (1 / 36 : ℝ) ^ (2 / α₀) with hx
  set γ : ℝ := min (1 / 4) x with hγ
  have hx0 : 0 < x := by positivity
  have hγ0 : 0 < γ := lt_min (by norm_num) hx0
  have hγ1 : γ ≤ 1 / 4 := min_le_left _ _
  have hγx : γ ≤ x := min_le_right _ _
  refine ⟨16 / γ, ?_, α₀ / 4, by positivity, ⌈(4 / γ) ^ (4 / α₀)⌉₊ + 1, ?_⟩
  · rw [le_div_iff₀ hγ0]; linarith
  intro α hα hα1 n G hn hE
  have hα0 : 0 < α := lt_of_lt_of_le h0 hα
  have hγα : γ ^ (α / 2) ≤ 1 / 36 := by
    calc γ ^ (α / 2) ≤ x ^ (α / 2) := Real.rpow_le_rpow hγ0.le hγx (by positivity)
      _ = (1 / 36 : ℝ) ^ (2 / α₀ * (α / 2)) := by rw [hx, ← Real.rpow_mul (by norm_num)]
      _ ≤ (1 / 36 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          rw [show 2 / α₀ * (α / 2) = α / α₀ by field_simp]
          rw [le_div_iff₀ h0]; linarith
      _ = 1 / 36 := Real.rpow_one _
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith
  have hnbig : (4 / γ) ^ (4 / α₀) ≤ (n : ℝ) := by
    have h1 : (4 / γ) ^ (4 / α₀) ≤ (⌈(4 / γ) ^ (4 / α₀)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(4 / γ) ^ (4 / α₀)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have h4γ : 4 ≤ 4 / γ := by rw [le_div_iff₀ hγ0]; linarith
  have hq : 4 / γ ≤ (n : ℝ) ^ (α₀ / 4) := by
    have : ((4 / γ) ^ (4 / α₀)) ^ (α₀ / 4) = 4 / γ := by
      rw [← Real.rpow_mul (by positivity)]
      rw [show 4 / α₀ * (α₀ / 4) = 1 by field_simp, Real.rpow_one]
    rw [← this]
    exact Real.rpow_le_rpow (by positivity) hnbig (by positivity)
  have hhalf : (n : ℝ) ^ (α₀ / 2) = (n : ℝ) ^ (α₀ / 4) * (n : ℝ) ^ (α₀ / 4) := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hq2 : 4 / γ ≤ (n : ℝ) ^ (α₀ / 2) := by
    rw [hhalf]
    have : (1 : ℝ) ≤ (n : ℝ) ^ (α₀ / 4) := by linarith
    nlinarith
  have hmono : (n : ℝ) ^ (α₀ / 2) ≤ (n : ℝ) ^ (α / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hcard : (Fintype.card (Fin n) : ℝ) = n := by simp
  have hA4 : 4 ≤ (Fintype.card (Fin n) : ℝ) ^ (α / 2) := by rw [hcard]; linarith
  have hAγ : 1 / γ ≤ (Fintype.card (Fin n) : ℝ) ^ (α / 2) := by
    rw [hcard]
    have : 1 / γ ≤ 4 / γ := by gcongr; norm_num
    linarith
  have hE' : (Fintype.card (Fin n) : ℝ) ^ (1 + α) ≤ G.edgeFinset.card := by rw [hcard]; exact hE
  obtain ⟨s, hs, hlo, hhi⟩ := exists_balanced_set G hα0 hα1 hγ0 hγ1 hγα hA4 hAγ hE'
  rw [hcard] at hs
  refine ⟨s, ?_, fun v => ?_, fun v w => ?_⟩
  · have h1 : (n : ℝ) ^ (α₀ / 4) ≤ (n : ℝ) ^ (α / 2) / 4 := by
      have : 4 * (n : ℝ) ^ (α₀ / 4) ≤ (n : ℝ) ^ (α₀ / 2) := by
        rw [hhalf]
        have : (0 : ℝ) ≤ (n : ℝ) ^ (α₀ / 4) := by positivity
        nlinarith
      linarith
    linarith
  · rw [degree_induce_eq]; exact hlo v v.2
  · rw [degree_induce_eq, degree_induce_eq]; exact hhi v v.2 w w.2

open Classical in
private theorem card_edgeFinset_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) :
    (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at h1
  have h2 : n.choose 2 ≤ n ^ 2 := (Nat.choose_le_pow n 2).trans (by simp)
  exact_mod_cast h1.trans h2

open Classical in
/- The edge bound for graphs with no copy of the `(k-1)`-subdivision of `K_m`, `k` even. -/
private theorem core (k m : ℕ) (hk : 2 ≤ k) (he : Even k) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ¬ ContainsCopy (subdivision (⊤ : SimpleGraph (Fin m)) k) G →
      (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (1 + 1 / (k : ℝ) - δ) := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨K, hK1, β, hβ, N₁, hES⟩ := exists_balanced_subgraph (1 / (2 * k)) (by positivity)
  obtain ⟨ε, hε, N₀, hAR⟩ := almostRegular_core k m hk he K
  set δ : ℝ := min (ε / 2) (1 / (2 * k)) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδk : δ ≤ 1 / (2 * k) := min_le_right _ _
  have hk' : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set α : ℝ := 1 / k - δ with hαdef
  have hα1 : 1 / (2 * (k : ℝ)) ≤ α := by
    have : 1 / (k : ℝ) = 1 / (2 * k) + 1 / (2 * k) := by field_simp; ring
    linarith
  have hα2 : α ≤ 1 / 2 := by
    have : 1 / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk0 (by norm_num)]; linarith
    linarith
  set N₂ : ℕ := max N₀ ⌈(4 : ℝ) ^ (1 / (ε - δ))⌉₊
  set N₃ : ℕ := ⌈(N₂ : ℝ) ^ (1 / β)⌉₊
  set N : ℕ := max N₁ N₃
  refine ⟨δ, hδ0, by linarith, (N : ℝ) ^ 2 + 1, by positivity, fun n G hfree => ?_⟩
  have hexp : 1 + 1 / (k : ℝ) - δ = 1 + α := by rw [hαdef]; ring
  rw [hexp]
  by_cases hlarge : (n : ℝ) ^ (1 + α) ≤ G.edgeFinset.card
  · by_cases hn : N ≤ n
    · exfalso
      obtain ⟨s, hs, hlo, hhi⟩ := hES α hα1 hα2 n G ((le_max_left _ _).trans hn) hlarge
      have hN3 : (N₂ : ℝ) ≤ (s.card : ℝ) := by
        have h3 : (N₃ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
        have h4 : (N₂ : ℝ) ^ (1 / β) ≤ N₃ := Nat.le_ceil _
        have h5 : (N₂ : ℝ) ≤ (n : ℝ) ^ β := by
          calc (N₂ : ℝ) = ((N₂ : ℝ) ^ (1 / β)) ^ β := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
            _ ≤ (n : ℝ) ^ β := by
                apply Real.rpow_le_rpow (by positivity) (h4.trans h3) hβ.le
        exact h5.trans hs
      have hs0 : (N₀ : ℝ) ≤ s.card :=
        (by exact_mod_cast le_max_left _ _ : (N₀ : ℝ) ≤ N₂).trans hN3
      have hs4 : (4 : ℝ) ^ (1 / (ε - δ)) ≤ (s.card : ℝ) :=
        (Nat.le_ceil _).trans ((by exact_mod_cast le_max_right _ _ :
          (⌈(4 : ℝ) ^ (1 / (ε - δ))⌉₊ : ℝ) ≤ N₂).trans hN3)
      have hcard : Fintype.card (s : Set (Fin n)) = s.card := by simp
      have hs1 : (1 : ℝ) ≤ s.card := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ (1 / (ε - δ)) := Real.one_le_rpow (by norm_num) (by
          have : 0 < ε - δ := by linarith
          positivity)
        linarith
      apply hfree
      refine containsCopy_of_le_induce (le_refl _) (hAR _ (G.induce (s : Set (Fin n)))
        (by rw [hcard]; exact_mod_cast hs0) ?_ hhi)
      intro v
      rw [hcard]
      refine le_trans ?_ (hlo v)
      rw [le_div_iff₀ (by norm_num)]
      have hKle : (4 : ℝ) ≤ (s.card : ℝ) ^ (ε - δ) := by
        calc (4 : ℝ) = ((4 : ℝ) ^ (1 / (ε - δ))) ^ (ε - δ) := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
          _ ≤ (s.card : ℝ) ^ (ε - δ) :=
              Real.rpow_le_rpow (by positivity) hs4 (by linarith)
      calc (s.card : ℝ) ^ (1 / (k : ℝ) - ε) * 4
          ≤ (s.card : ℝ) ^ (1 / (k : ℝ) - ε) * (s.card : ℝ) ^ (ε - δ) := by gcongr
        _ = (s.card : ℝ) ^ α := by
              rw [← Real.rpow_add (by linarith), hαdef]; ring_nf
    · push Not at hn
      have hsq := card_edgeFinset_le_sq G
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have : (G.edgeFinset.card : ℝ) = 0 := by
          have : (G.edgeFinset.card : ℝ) ≤ 0 := by simpa using hsq
          exact le_antisymm this (by positivity)
        rw [this]; positivity
      · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + α) :=
          Real.one_le_rpow (by exact_mod_cast hpos) (by linarith)
        have h2 : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
          gcongr
        nlinarith
  · push Not at hlarge
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + α) := by positivity
    nlinarith [sq_nonneg (N : ℝ)]

-- Carried source audit `OWR-16931-006` (see the Moved/ record).

-- Moved from `OpenConjectures/Combinatorics/ConlonLeeSubdivisionConjecture`.
/-- **The Conlon–Lee subdivision conjecture, as a statement to prove.**
For a simple graph $F$ and a natural number $n$, let $\mathrm{ex}(n, F)$ be the maximum number of
edges of a simple graph on $n$ vertices that contains no copy of $F$ (not necessarily induced), or
$0$ if there is no such graph. For a simple graph $H$ and a natural number $k \ge 2$, let $H^{k-1}$
be the graph obtained from $H$ by replacing each edge with a path of length $k$ through $k - 1$ new
vertices (internally disjoint for different edges). The statement that for every even natural number
$k \ge 2$, every natural number $m$ and every simple graph $H$ on the vertex set
$\{0, \dots, m - 1\}$, there are real numbers $\delta > 0$ and $C$ such that
$\mathrm{ex}(n, H^{k-1}) \le C \cdot n^{1 + 1/k - \delta}$ for every natural number $n$.

As of 7 December 2026, `conjecture_holds` is proved in O. Janzer, The extremal number of longer
subdivisions, Bull. London Math. Soc. 53 (2021), no. 1, 108–118, Theorem 1.7 (p. 109); not proved
here.

Source: O. Janzer, The extremal number of longer subdivisions, Bull. London
Math. Soc. 53 (2021) 108-118, arXiv:1905.08001, https://doi.org/10.1112/blms.12404. -/
public theorem conjecture_holds : conjecture := by
  intro k m H hk he
  classical
  obtain ⟨δ, hδ, -, C, hC, hG⟩ := core k m hk he
  refine ⟨δ, hδ, C, fun n => ?_⟩
  have key : ∀ G : SimpleGraph (Fin n), ¬ ContainsCopy (subdivision H k) G →
      (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (1 + 1 / (k : ℝ) - δ) :=
    fun G hG' => hG n G fun h => hG' (containsCopy_of_top H G h)
  have hnn : 0 ≤ C * (n : ℝ) ^ (1 + 1 / (k : ℝ) - δ) := by positivity
  have h1 : ex n (subdivision H k) ≤ ⌊C * (n : ℝ) ^ (1 + 1 / (k : ℝ) - δ)⌋₊ :=
    ex_le_of_forall fun G hG => Nat.le_floor (key G hG)
  calc (ex n (subdivision H k) : ℝ) ≤ (⌊C * (n : ℝ) ^ (1 + 1 / (k : ℝ) - δ)⌋₊ : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := Nat.floor_le hnn

end MathlibExt.Combinatorics.ConlonLeeSubdivisionConjectureWanted
