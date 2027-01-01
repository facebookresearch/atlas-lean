/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSum
public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumCyclic
public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumZModTwo
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Relation
public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumHalfGoodThresholdPiZmodPrimePowLe

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.InformationTheory.Hamming

/-!
# Pebbling threshold bounds for cubes

We prove `MetaMathlibExt.cube_pebbling_threshold_bounds` for uniform configurations
on the cube with cost two. The lower estimate tracks the origins of pebbles in moves.
The upper estimate counts configurations with a pile of four near each target.

## References

* Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
  Abelian Groups*, INTEGERS 24 (2024), Article A93, Theorem 10.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Lagarias–Saks pebbling step.** Let $G$ be a simple graph on a vertex set $V$, and let $w$
assign a natural-number cost $w(uv)$ to each unordered pair of vertices $\{u, v\}$. For
configurations $C, C' : V \to \mathbb{N}$, there is a pebbling step from $C$ to $C'$ if there
is an edge $uv$ of $G$ with $0 < w(uv) \le C(u)$ such that $C'$ is obtained from $C$ by
removing $w(uv)$ pebbles from $u$ and adding one pebble to $v$.

Each edge has one cost, used in both directions. The source's costs are positive, and the step
requires $w(uv) > 0$, so a zero cost never creates a pebble for free.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, Section 2.2 (pebbling step). -/
def PebblingStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (C C' : V → ℕ) : Prop :=
  ∃ u v, G.Adj u v ∧ 0 < w s(u, v) ∧ w s(u, v) ≤ C u ∧
    C' = Function.update (Function.update C u (C u - w s(u, v))) v (C v + 1)

/-- **Solvable pebbling configurations.** Let $G$ be a simple graph on a vertex set $V$ with
natural-number edge costs $w$. A configuration $C : V \to \mathbb{N}$ of pebbles is *solvable*
if for every target vertex $r$ there is a finite, possibly empty, sequence of pebbling steps on
$G$ with costs $w$ leading from $C$ to a configuration with at least one pebble on $r$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, Sections 2.2 and 3.1 (`r`-solvability, for
every target). -/
def PebblingSolvable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (C : V → ℕ) : Prop :=
  ∀ r : V, ∃ C', Relation.ReflTransGen (PebblingStep G w) C C' ∧ 1 ≤ C' r

/-- **Probability that a random pebbling configuration is solvable.** Let $G$ be a simple graph on
a finite vertex set $V$ with $n$ vertices, let $w$ assign a natural-number cost to each unordered
pair of vertices, and let $t \ge 0$ be an integer. A configuration of $t$ pebbles is a function
$C : V \to \mathbb{N}$ with $\sum_{v \in V} C(v) = t$. The value is the number of configurations
of $t$ pebbles that are solvable with respect to $G$ and $w$, divided by the number of all
configurations of $t$ pebbles; that is, the probability that a configuration of $t$ pebbles
chosen uniformly at random is solvable. If there are no configurations of $t$ pebbles ($V$ empty
and $t > 0$), the value is $0$.

For $n \ge 1$ there are $\binom{n + t - 1}{t}$ configurations of $t$ pebbles (the space
$D_{G,t}$ of the source).

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, Section 3.1 (configuration model). -/
noncomputable def solvableConfigurationProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℕ) (t : ℕ) : ℝ :=
  ({C : V → ℕ | ∑ v, C v = t ∧ PebblingSolvable G w C}.ncard : ℝ) /
    ({C : V → ℕ | ∑ v, C v = t}.ncard : ℝ)

/-- **Grid graph.** For natural numbers $d$ and $k$, the $d$-dimensional grid
$P_k^d = \square_{i<d} P_k$ is the simple graph on $\{0, \dots, k-1\}^d$ in which $x$ and $y$
are adjacent when there is a coordinate $i$ with $x_j = y_j$ for all $j \ne i$ and
$|x_i - y_i| = 1$. For $k = 2$ this is the $d$-cube $Q_d$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, Section 2.1 (grids and cubes). -/
def gridGraph (d k : ℕ) : SimpleGraph (Fin d → Fin k) where
  Adj x y := ∃ i, (∀ j, j ≠ i → x j = y j) ∧ ((x i : ℕ) + 1 = y i ∨ (y i : ℕ) + 1 = x i)
  symm := ⟨fun _ _ hxy =>
    Exists.elim hxy fun i h => ⟨i, fun j hj => (h.1 j hj).symm, h.2.symm⟩⟩
  loopless := ⟨fun _ hxx =>
    Exists.elim hxx fun _ h => h.2.elim (Nat.succ_ne_self _) (Nat.succ_ne_self _)⟩

/-- **Grid edge costs.** Let $d$ and $k$ be natural numbers and let $w_0, \dots, w_{d-1}$ be
natural numbers. The grid cost with cost $w_i$ in coordinate $i$ assigns to each unordered pair
$\{x, y\}$ of points of $\{0, \dots, k-1\}^d$ the sum of the $w_i$ over the coordinates $i$ with
$x_i \ne y_i$. On an edge of the grid exactly one coordinate differs, so an edge in coordinate
$i$ costs $w_i$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, Section 3.2 (cost `wᵢ` in coordinate `i`). -/
def gridCost {d k : ℕ} (w : Fin d → ℕ) : Sym2 (Fin d → Fin k) → ℕ :=
  Sym2.lift ⟨fun x y => ∑ i, if x i = y i then 0 else w i, fun _ _ =>
    Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl⟩

end

open Finset Filter Asymptotics

private abbrev Cube (d : ℕ) := Fin d → Fin 2

private noncomputable abbrev cubeProb (d s : ℕ) : ℝ :=
  solvableConfigurationProb (gridGraph d 2) (gridCost fun _ => 2) s

private lemma cube_card (d : ℕ) : Fintype.card (Cube d) = 2 ^ d := by
  simp [Cube]

private lemma cube_edge {d : ℕ} {u v : Cube d} (h : (gridGraph d 2).Adj u v) :
    hammingDist u v = 1 ∧ gridCost (fun _ => 2) s(u, v) = 2 := by
  obtain ⟨i, hi, huv⟩ := h
  have hne : u i ≠ v i := by
    intro he
    simp [he] at huv
  refine ⟨?_, ?_⟩
  · have : univ.filter (fun j => u j ≠ v j) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hj => not_ne_iff.mp (fun hji => hj (hi j hji)), fun hj => hj ▸ hne⟩
    simp [hammingDist, this]
  · change (∑ j, if u j = v j then 0 else 2) = 2
    rw [sum_eq_single i]
    · simp [hne]
    · exact fun j _ hj => ite_eq_left (hi j hj)
    · simp

private lemma cube_adj_update {d : ℕ} (v : Cube d) (i : Fin d) :
    (gridGraph d 2).Adj (Function.update v i (v i).rev) v := by
  refine ⟨i, fun j hj => Function.update_of_ne hj _ _, ?_⟩
  simp only [Function.update_self]
  have hi := (v i).isLt
  simp only [Fin.val_rev]
  omega

open Classical in
private lemma reach_of_four {d : ℕ} (C : Cube d → ℕ) (r : Cube d) (i j : Fin d)
    (hij : i ≠ j)
    (hC : 4 ≤ C (Function.update (Function.update r i (r i).rev) j (r j).rev)) :
    ∃ D, Relation.ReflTransGen (PebblingStep (gridGraph d 2) (gridCost fun _ => 2)) C D ∧
      1 ≤ D r := by
  let v := Function.update r i (r i).rev
  let u := Function.update v j (v j).rev
  have hu : (gridGraph d 2).Adj u v := cube_adj_update v j
  have hv : (gridGraph d 2).Adj v r := cube_adj_update r i
  have hfour : 4 ≤ C u := by simpa [u, v, Function.update_of_ne hij.symm] using hC
  let move (D : Cube d → ℕ) (a b : Cube d) :=
    Function.update (Function.update D a (D a - 2)) b (D b + 1)
  have step (D : Cube d → ℕ) (a b : Cube d) (hab : (gridGraph d 2).Adj a b)
      (hD : 2 ≤ D a) :
      PebblingStep (gridGraph d 2) (gridCost fun _ => 2) D (move D a b) := by
    refine ⟨a, b, hab, ?_⟩
    rw [(cube_edge hab).2]
    exact ⟨by decide, hD, rfl⟩
  let C₁ := move C u v
  let C₂ := move C₁ u v
  have hu₁ : 2 ≤ C₁ u := by
    simp [C₁, move, Function.update_of_ne hu.ne]
    omega
  have hv₂ : 2 ≤ C₂ v := by simp [C₂, C₁, move]
  refine ⟨move C₂ v r, ?_, by simp [move]⟩
  exact ((Relation.ReflTransGen.single (step C u v hu (by omega))).tail
    (step C₁ u v hu hu₁)).tail (step C₂ v r hv hv₂)

private noncomputable def ball {d : ℕ} (v : Cube d) (R : ℕ) : Finset (Cube d) :=
  univ.filter fun x => hammingDist x v ≤ R

private lemma mem_ball {d R : ℕ} {x v : Cube d} :
    x ∈ ball v R ↔ hammingDist x v ≤ R := by simp [ball]

private lemma ball_card_le {d : ℕ} (v : Cube d) (R : ℕ) :
    (ball v R).card ≤ (R + 1) * (d + 1) ^ R := by
  classical
  let diff (x : Cube d) := univ.filter fun i => x i ≠ v i
  have hinj : Function.Injective diff := by
    intro x y h
    funext i
    have hh : x i ≠ v i ↔ y i ≠ v i := by
      have := Finset.ext_iff.mp h i
      simpa [diff] using this
    have hxy : x i = y i := by
      generalize x i = a at *
      generalize y i = b at *
      generalize v i = c at *
      revert hh
      decide +revert
    exact hxy
  let layers := (range (R + 1)).biUnion fun j => (univ : Finset (Fin d)).powersetCard j
  have hle : (ball v R).card ≤ layers.card := by
    refine card_le_card_of_injOn diff (fun x hx => ?_) hinj.injOn
    have hdist := mem_ball.mp hx
    have hcard : (diff x).card = hammingDist x v := rfl
    exact mem_biUnion.mpr ⟨(diff x).card, mem_range.mpr (by omega), by simp⟩
  refine hle.trans ((card_biUnion_le_card_mul _ _ ((d + 1) ^ R)
    (fun j hj => ?_)).trans_eq (by simp))
  rw [card_powersetCard, card_fin]
  calc
    d.choose j ≤ d ^ j := Nat.choose_le_pow _ _
    _ ≤ (d + 1) ^ j := Nat.pow_le_pow_left (by omega) _
    _ ≤ (d + 1) ^ R := Nat.pow_le_pow_right (by omega) (by simpa using hj)

private noncomputable def origins {V : Type*} [Fintype V] (C : V → ℕ) : Multiset V :=
  ∑ v, C v • ({v} : Multiset V)

private lemma origins_count {V : Type*} [Fintype V] [DecidableEq V] (C : V → ℕ) (v : V) :
    (origins C).count v = C v := by
  classical
  simp [origins, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton,
    mul_ite]

private lemma origins_card {V : Type*} [Fintype V] (C : V → ℕ) :
    (origins C).card = ∑ v, C v := by
  simp [origins, Multiset.card_sum, Multiset.card_nsmul]

private lemma payload_local_bound {d : ℕ} {C : Cube d → ℕ} {v : Cube d} {R : ℕ}
    {B : Multiset (Cube d)} (hB : B ≤ origins C) (hR : ∀ x ∈ B, hammingDist x v ≤ R) :
    B.card ≤ ∑ x ∈ ball v R, C x := by
  rw [← Multiset.sum_count_eq_card (fun x hx => mem_ball.mpr (hR x hx))]
  exact sum_le_sum fun x _ => (Multiset.le_iff_count.mp hB x).trans_eq (origins_count C x)

open Classical in
private lemma unsolvable_of_sparse {d K : ℕ} (hK : 1 < K) (C : Cube d → ℕ) (r : Cube d)
    (hlocal : ∀ v, ∑ x ∈ ball v (2 * K), C x < K)
    (hr : ∑ x ∈ ball r (2 * K), C x = 0) :
    ¬PebblingSolvable (gridGraph d 2) (gridCost fun _ => 2) C := by
  -- Each current pebble carries the multiset of original vertices that supplied it.
  let Invariant (D : Cube d → ℕ) := ∃ L : Cube d → Multiset (Multiset (Cube d)),
    (∀ v, (L v).card = D v) ∧ (∑ v, (L v).sum) = origins C ∧
      ∀ v B, B ∈ L v → 0 < B.card ∧ B.card < K ∧
        ∀ x ∈ B, hammingDist x v < B.card
  have hinit : Invariant C := by
    refine ⟨fun v => C v • ({{v}} : Multiset (Multiset (Cube d))), by simp, ?_, ?_⟩
    · simp [origins, Multiset.sum_nsmul]
    · intro v B hB
      have h : C v ≠ 0 ∧ B = {v} := by
        simpa only [Multiset.nsmul_singleton, Multiset.mem_replicate] using hB
      have hBv := h.2
      subst B
      simpa using hK
  have hstep {D E} (hDE : PebblingStep (gridGraph d 2) (gridCost fun _ => 2) D E)
      (hD : Invariant D) : Invariant E := by
    obtain ⟨u, v, huv, -, hcost, rfl⟩ := hDE
    obtain ⟨hdist, hcost₂⟩ := cube_edge huv
    rw [hcost₂] at hcost ⊢
    obtain ⟨L, hL, hsum, hgood⟩ := hD
    have htwo : 2 ≤ (L u).card := (hL u).symm ▸ hcost
    obtain ⟨A, hAm⟩ := Multiset.exists_mem_of_ne_zero (s := L u) (by
      intro h; simp [h] at htwo)
    obtain ⟨M, hu⟩ := Multiset.exists_cons_of_mem hAm
    obtain ⟨B, hBm⟩ := Multiset.exists_mem_of_ne_zero (s := M) (by
      intro h; simp [hu, h] at htwo)
    obtain ⟨N, hM⟩ := Multiset.exists_cons_of_mem hBm
    have hLu : L u = A ::ₘ B ::ₘ N := by rw [← hM, hu]
    obtain ⟨hA₀, hAK, hA⟩ := hgood u A (by simp [hLu])
    obtain ⟨hB₀, hBK, hB⟩ := hgood u B (by simp [hLu])
    have hsub : A + B ≤ origins C := by
      rw [← hsum]
      calc
        A + B ≤ (L u).sum := by simp [hLu, ← add_assoc]
        _ ≤ _ :=
          single_le_sum (f := fun x => (L x).sum) (fun _ _ => zero_le) (mem_univ u)
    have hnear : ∀ x ∈ A + B, hammingDist x v < (A + B).card := by
      intro x hx
      have ht := hammingDist_triangle x u v
      rw [hdist] at ht
      rw [Multiset.card_add]
      rcases Multiset.mem_add.mp hx with hx | hx
      · have := hA x hx
        omega
      · have := hB x hx
        omega
    -- Before this move each payload has size below K, so both fit in the same ball.
    have hsmall : (A + B).card < K := by
      have hnear' : ∀ x ∈ A + B, hammingDist x v ≤ 2 * K := by
        intro x hx
        have := hnear x hx
        rw [Multiset.card_add] at this
        omega
      exact (payload_local_bound hsub hnear').trans_lt (hlocal v)
    let L' := Function.update (Function.update L u N) v ((A + B) ::ₘ L v)
    refine ⟨L', ?_, ?_, ?_⟩
    · intro x
      by_cases hxv : x = v
      · subst x
        simp [L', hL]
      by_cases hxu : x = u
      · subst x
        simp only [L', Function.update_of_ne hxv, Function.update_self]
        have hc := hL u
        rw [hLu, Multiset.card_cons, Multiset.card_cons] at hc
        omega
      · simp [L', Function.update_of_ne hxv, Function.update_of_ne hxu, hL]
    · have hupdate : (fun x => (L' x).sum) =
          Function.update (Function.update (fun x => (L x).sum) u N.sum)
            v (A + B + (L v).sum) := by
        funext x
        by_cases hxv : x = v
        · subst x
          simp [L']
        by_cases hxu : x = u
        · subst x
          simp [L', Function.update_of_ne hxv]
        · simp [L', Function.update_of_ne hxv, Function.update_of_ne hxu]
      rw [hupdate, sum_update_of_mem (mem_univ v), sdiff_singleton_eq_erase,
        sum_update_of_mem (mem_erase.mpr ⟨huv.ne, mem_univ u⟩), sdiff_singleton_eq_erase]
      rw [← hsum, ← sum_erase_add _ _ (mem_univ v), ← sum_erase_add _ _
        (mem_erase.mpr ⟨huv.ne, mem_univ u⟩), hLu]
      simp only [Multiset.sum_cons]
      ac_rfl
    · intro x P hP
      by_cases hxv : x = v
      · subst x
        simp only [L', Function.update_self, Multiset.mem_cons] at hP
        rcases hP with rfl | hP
        · exact ⟨by rw [Multiset.card_add]; omega, hsmall, hnear⟩
        · exact hgood v P hP
      by_cases hxu : x = u
      · subst x
        exact hgood u P (by
          simp only [L', Function.update_of_ne hxv, Function.update_self] at hP
          simp [hLu, hP])
      · exact hgood x P (by
          simpa [L', Function.update_of_ne hxv, Function.update_of_ne hxu] using hP)
  intro hs
  obtain ⟨D, hreach, hDr⟩ := hs r
  have hInv : Invariant D := by
    clear hDr
    induction hreach with
    | refl => exact hinit
    | tail _ h ih => exact hstep h ih
  obtain ⟨L, hL, hsum, hgood⟩ := hInv
  have hne : L r ≠ 0 := by
    intro h
    rw [← hL r, h] at hDr
    simp at hDr
  obtain ⟨B, hBm⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨M, hB⟩ := Multiset.exists_cons_of_mem hBm
  obtain ⟨hpos, hsize, hdist⟩ := hgood r B (by simp [hB])
  have hsub : B ≤ origins C := by
    rw [← hsum]
    exact (by simp [hB] : B ≤ (L r).sum).trans
      (single_le_sum (f := fun x => (L x).sum) (fun _ _ => zero_le) (mem_univ r))
  have hle := payload_local_bound hsub (R := 2 * K) (v := r) (fun x hx => by
    have := hdist x hx
    omega)
  omega

open Classical in
private noncomputable def level {V : Type*} [Fintype V] (s : ℕ) : Finset (V → ℕ) :=
  (Fintype.piFinset fun _ : V => range (s + 1)).filter fun C => ∑ v, C v = s

private lemma mem_level {V : Type*} [Fintype V] {s : ℕ} {C : V → ℕ} :
    C ∈ level s ↔ ∑ v, C v = s := by
  classical
  simp only [level, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h v
  have hv : C v ≤ ∑ w, C w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
  omega

private lemma level_card {V : Type*} [Fintype V] (s : ℕ) :
    (level (V := V) s).card = (Fintype.card V + s - 1).choose s := by
  classical
  let e : (level (V := V) s) ≃ {C : V → ℕ // ∑ v, C v = s} :=
    Equiv.subtypeEquivRight fun _ => mem_level
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype V s).symm)).trans
    (Sym.card_sym_eq_choose s)

open Classical in
private lemma cube_prob_eq (d s : ℕ) :
    cubeProb d s = (((level s).filter fun C : Cube d → ℕ =>
      PebblingSolvable (gridGraph d 2) (gridCost fun _ => 2) C).card : ℝ) /
      (level (V := Cube d) s).card := by
  have h₁ : ↑((level s).filter fun C : Cube d → ℕ =>
      PebblingSolvable (gridGraph d 2) (gridCost fun _ => 2) C) =
      {C : Cube d → ℕ | ∑ v, C v = s ∧
        PebblingSolvable (gridGraph d 2) (gridCost fun _ => 2) C} := by
    ext C
    simp [mem_level]
  have h₂ : ↑(level (V := Cube d) s) = {C : Cube d → ℕ | ∑ v, C v = s} := by
    ext C
    simp [mem_level]
  simp only [cubeProb, solvableConfigurationProb, ← h₁, ← h₂, Set.ncard_coe_finset]

private lemma cube_level_pos (d s : ℕ) : 0 < (level (V := Cube d) s).card := by
  rw [level_card, cube_card]
  apply Nat.choose_pos
  have : 0 < (2 : ℕ) ^ d := by positivity
  omega

open Classical in
private lemma select_pebbles {V : Type*} (S : Finset V) (C : V → ℕ)
    {k : ℕ} (hk : k ≤ ∑ v ∈ S, C v) :
    ∃ f : Fin k → S, ∀ v, (∑ i, if (f i : V) = v then 1 else 0) ≤ C v := by
  induction k generalizing C with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx, hCx⟩ := exists_ne_zero_of_sum_ne_zero (s := S) (f := C) (by omega)
    let E := Function.update C x (C x - 1)
    have hE : k ≤ ∑ v ∈ S, E v := by
      rw [sum_update_of_mem hx, sdiff_singleton_eq_erase]
      have hsum := sum_erase_add S C hx
      omega
    obtain ⟨f, hf⟩ := ih E hE
    refine ⟨Fin.cons ⟨x, hx⟩ f, fun v => ?_⟩
    rw [Fin.sum_univ_succ]
    have hv := hf v
    by_cases h : x = v
    · subst v
      simp only [E, Function.update_self] at hv
      simp only [Fin.cons_zero, Fin.cons_succ, Subtype.coe_mk, eq_self, ite_true]
      omega
    · simpa only [Fin.cons_zero, Fin.cons_succ, Subtype.coe_mk, ite_eq_right h, zero_add,
        E, Function.update_of_ne (Ne.symm h)] using hv

open Classical in
private lemma count_ball_event {V : Type*} [Fintype V] (S : Finset V) (s k : ℕ) :
    ((level s).filter fun C : V → ℕ => k ≤ ∑ v ∈ S, C v).card ≤
      S.card ^ k * (level (V := V) (s - k)).card := by
  -- Fixing the locations of k marked pebbles leaves a configuration of size s - k.
  let cut (f : Fin k → S) (v : V) : ℕ := ∑ i, if (f i : V) = v then 1 else 0
  let event (f : Fin k → S) := (level s).filter fun C => ∀ v, cut f v ≤ C v
  calc
    _ ≤ (univ.biUnion event).card := by
      apply card_le_card
      intro C hC
      obtain ⟨hs, hf⟩ := mem_filter.mp hC
      obtain ⟨f, hg⟩ := select_pebbles S C hf
      exact mem_biUnion.mpr ⟨f, mem_univ f, mem_filter.mpr ⟨hs, hg⟩⟩
    _ ≤ _ := by
      convert card_biUnion_le_card_mul univ event (level (V := V) (s - k)).card
        (fun f _ => ?_) using 1
      · simp
      apply card_le_card_of_injOn (fun C v => C v - cut f v)
      · intro C hC
        obtain ⟨hs, hf⟩ := mem_filter.mp hC
        rw [mem_level] at hs
        apply mem_level.mpr
        change (∑ v, (C v - cut f v)) = s - k
        have hcut : ∑ v, cut f v = k := by
          simp only [cut]
          rw [sum_comm]
          simp
        rw [sum_tsub_distrib _ (fun v _ => hf v), hs, hcut]
      · intro C hC E hE he
        funext v
        have hc := (mem_filter.mp hC).2 v
        have hd := (mem_filter.mp hE).2 v
        have hv := congrFun he v
        change C v - cut f v = E v - cut f v at hv
        omega

private lemma level_ratio {V : Type*} [Fintype V] {n : ℕ} (hn : Fintype.card V = n + 1)
    (s k : ℕ) (hk : k ≤ s) :
    ((level (V := V) (s - k)).card : ℝ) ≤ (s / (n + 1 : ℝ)) ^ k *
      (level (V := V) s).card := by
  let A (j : ℕ) : ℝ := (level (V := V) j).card
  have hA (j : ℕ) : A j = ((n + j).choose j : ℕ) := by
    dsimp [A]
    rw [level_card, hn, show n + 1 + j - 1 = n + j by omega]
  have hstep (j : ℕ) (hj : j < s) : A j ≤ s / (n + 1 : ℝ) * A (j + 1) := by
    have he : A j * ((n : ℝ) + j + 1) = A (j + 1) * (j + 1) := by
      have he := Nat.add_one_mul_choose_eq (n + j) j
      rw [hA, hA, ← add_assoc n j 1, mul_comm ((n + j).choose j : ℝ)]
      exact_mod_cast he
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ A j * ((n : ℝ) + j + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [A]; positivity)
        linarith [Nat.cast_nonneg (α := ℝ) j]
      _ = A (j + 1) * (j + 1) := he
      _ ≤ _ := by
        rw [mul_comm]
        gcongr
        exact_mod_cast hj
  change A (s - k) ≤ (s / (n + 1 : ℝ)) ^ k * A s
  induction k with
  | zero => simp
  | succ k ih =>
    have hsk : s - (k + 1) + 1 = s - k := by omega
    calc
      _ ≤ s / (n + 1 : ℝ) * A (s - (k + 1) + 1) := hstep _ (by omega)
      _ ≤ s / (n + 1 : ℝ) * ((s / (n + 1 : ℝ)) ^ k * A s) := by
        rw [hsk]
        exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ = _ := by rw [pow_succ']; ring

open Classical in
private lemma sparse_prob_bound {d s K : ℕ} (hK : 1 < K) (hs : K ≤ s) :
    cubeProb d s ≤ (2 : ℝ) ^ d *
      (((2 * K + 1 : ℕ) : ℝ) * (d + 1 : ℝ) ^ (2 * K) * (s / (2 : ℝ) ^ d)) ^ K +
      ((2 * K + 1 : ℕ) : ℝ) * (d + 1 : ℝ) ^ (2 * K) * (s / (2 : ℝ) ^ d) := by
  let r : Cube d := fun _ => 0
  let good := (level s).filter fun C : Cube d → ℕ =>
    PebblingSolvable (gridGraph d 2) (gridCost fun _ => 2) C
  let large (v : Cube d) := (level s).filter fun C =>
    K ≤ ∑ x ∈ ball v (2 * K), C x
  let near := (level s).filter fun C => 1 ≤ ∑ x ∈ ball r (2 * K), C x
  let M : ℝ := ((2 * K + 1 : ℕ) : ℝ) * (d + 1 : ℝ) ^ (2 * K)
  let n : ℝ := (2 : ℝ) ^ d
  let A := (level (V := Cube d) s).card
  have hn : Fintype.card (Cube d) = (2 ^ d - 1) + 1 := by
    rw [cube_card]
    have : 0 < (2 : ℕ) ^ d := by positivity
    omega
  have hn' : ((2 ^ d - 1 : ℕ) : ℝ) + 1 = n := by
    have he : (2 ^ d - 1 : ℕ) + 1 = 2 ^ d := hn.symm.trans (cube_card d)
    dsimp [n]
    exact_mod_cast he
  have hcount (v : Cube d) (k : ℕ) (hk : k ≤ s) :
      (((level s).filter fun C => k ≤ ∑ x ∈ ball v (2 * K), C x).card : ℝ) ≤
        (M * (s / n)) ^ k * A := by
    have hc := count_ball_event (ball v (2 * K)) s k
    have hball : ((ball v (2 * K)).card : ℝ) ≤ M := by
      dsimp [M]
      exact_mod_cast ball_card_le v (2 * K)
    have hratio := level_ratio hn s k hk
    rw [hn'] at hratio
    calc
      _ ≤ ((ball v (2 * K)).card : ℝ) ^ k * (level (V := Cube d) (s - k)).card := by
        exact_mod_cast hc
      _ ≤ M ^ k * ((s / n) ^ k * A) := by
        gcongr
      _ = _ := by rw [mul_pow]; ring
  have hsub : good ⊆ (univ.biUnion large) ∪ near := by
    intro C hC
    obtain ⟨hsC, hCg⟩ := mem_filter.mp hC
    by_contra h
    have hlocal (v : Cube d) : ∑ x ∈ ball v (2 * K), C x < K := by
      by_contra! hv
      exact h (mem_union_left _ (mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨hsC, hv⟩⟩))
    have hr : ∑ x ∈ ball r (2 * K), C x = 0 := by
      by_contra hzero
      exact h (mem_union_right _ (mem_filter.mpr ⟨hsC, Nat.pos_of_ne_zero hzero⟩))
    exact unsolvable_of_sparse hK C r hlocal hr hCg
  have hsum : (good.card : ℝ) ≤ (∑ v, ((large v).card : ℝ)) + near.card := by
    have h := (card_le_card hsub).trans ((card_union_le _ _).trans
      (add_le_add_left (card_biUnion_le (s := (univ : Finset (Cube d))) (t := large)) _))
    exact_mod_cast h
  rw [cube_prob_eq, div_le_iff₀ (by exact_mod_cast cube_level_pos d s)]
  change (good.card : ℝ) ≤ (n * (M * (s / n)) ^ K + M * (s / n)) * A
  refine hsum.trans ?_
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ ∑ _v : Cube d, (M * (s / n)) ^ K * A :=
        sum_le_sum (fun v _ => hcount v K hs)
      _ = _ := by simp [n, mul_assoc]
  · simpa [near] using hcount r 1 (by omega)

open Classical in
private noncomputable def twoFlips {d : ℕ} (r : Cube d) : Finset (Cube d) :=
  (univ.powersetCard 2).image fun S i => if i ∈ S then (r i).rev else r i

private lemma rev_ne_self (i : Fin 2) : i.rev ≠ i := by
  have h := i.isLt
  intro he
  have he' := congrArg Fin.val he
  simp only [Fin.val_rev] at he'
  omega

private lemma twoFlips_card {d : ℕ} (r : Cube d) : (twoFlips r).card = d.choose 2 := by
  classical
  rw [twoFlips, card_image_of_injective, card_powersetCard, card_fin]
  intro S T h
  ext i
  have hi := congrFun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [rev_ne_self, (rev_ne_self _).symm]

open Classical in
private lemma reach_of_twoFlips {d : ℕ} {C : Cube d → ℕ} {r u : Cube d}
    (hu : u ∈ twoFlips r) (hC : 4 ≤ C u) :
    ∃ D, Relation.ReflTransGen (PebblingStep (gridGraph d 2) (gridCost fun _ => 2)) C D ∧
      1 ≤ D r := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hu
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hS).2
  have he : (fun k => if k ∈ ({i, j} : Finset (Fin d)) then (r k).rev else r k) =
      Function.update (Function.update r i (r i).rev) j (r j).rev := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    by_cases hki : k = i
    · subst k
      simp [hk]
    · simp [hk, hki]
  exact reach_of_four C r i j hij (he ▸ hC)

private lemma binomial_at_mean {N s : ℕ} (hs : 0 < s) (hsN : s < N) (p : ℝ)
    (hp : p = (s : ℝ) / N) :
    1 ≤ (N + 1 : ℝ) * (N.choose s : ℝ) * p ^ s * (1 - p) ^ (N - s) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hsN.pos
  have hp₀ : 0 < p := by rw [hp]; positivity
  have hp₁ : p < 1 := by rw [hp, div_lt_one hN]; exact_mod_cast hsN
  let w (k : ℕ) := (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hstep (k : ℕ) (hk : k < N) :
      (k + 1 : ℝ) * (1 - p) * w (k + 1) = (N - (k : ℝ)) * p * w k := by
    have he : (N.choose (k + 1) : ℝ) * (k + 1) =
        (N.choose k : ℝ) * (N - (k : ℝ)) := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast (Nat.choose_succ_right_eq N k)
    dsimp only [w]
    rw [pow_succ p, show N - k = N - (k + 1) + 1 by omega, pow_succ (1 - p)]
    calc
      _ = ((N.choose (k + 1) : ℝ) * (k + 1)) * (p ^ k * p * (1 - p) ^ (N - (k + 1)) *
          (1 - p)) := by ring
      _ = _ := by rw [he]; ring
  have hbal : (s : ℝ) * (1 - p) = ((N : ℝ) - s) * p := by
    rw [hp]
    field_simp
  have hmax (k : ℕ) (hk : k ≤ N) : w k ≤ w s := by
    rcases le_total k s with hks | hsk
    · have hm : MonotoneOn w (Set.Iic s) := by
        apply monotoneOn_of_le_succ Set.ordConnected_Iic
        intro j _ hj hj'
        change j + 1 ≤ s at hj'
        have hjN : (j : ℝ) < N := by exact_mod_cast (show j < N by omega)
        have hcoef : (j + 1 : ℝ) * (1 - p) ≤ (N - (j : ℝ)) * p := calc
          _ ≤ (s : ℝ) * (1 - p) := by gcongr; exact_mod_cast hj'
          _ = _ := hbal
          _ ≤ _ := by gcongr; exact_mod_cast (show j ≤ s by omega)
        change w j ≤ w (j + 1)
        apply le_of_mul_le_mul_left ?_ (mul_pos (sub_pos.mpr hjN) hp₀)
        rw [← hstep j (by omega)]
        exact mul_le_mul_of_nonneg_right hcoef (hw _)
      exact hm hks (Set.mem_Iic.mpr le_rfl) hks
    · have hm : AntitoneOn w (Set.Icc s N) := by
        apply antitoneOn_of_succ_le Set.ordConnected_Icc
        intro j _ hj hj'
        change s ≤ j ∧ j ≤ N at hj
        change s ≤ j + 1 ∧ j + 1 ≤ N at hj'
        have hcoef : (N - (j : ℝ)) * p ≤ (j + 1 : ℝ) * (1 - p) := calc
          _ ≤ ((N : ℝ) - s) * p := by gcongr; exact_mod_cast hj.1
          _ = _ := hbal.symm
          _ ≤ _ := by gcongr; exact_mod_cast (show s ≤ j + 1 by omega)
        change w (j + 1) ≤ w j
        apply le_of_mul_le_mul_left ?_ (by positivity : 0 < (j + 1 : ℝ) * (1 - p))
        rw [hstep j (by omega)]
        exact mul_le_mul_of_nonneg_right hcoef (hw _)
      exact hm ⟨le_rfl, hsN.le⟩ ⟨hsk, hk⟩ hsk
  have htotal : ∑ k ∈ range (N + 1), w k = 1 := by
    have he := add_pow p (1 - p) N
    rw [show p + (1 - p) = 1 by ring, one_pow] at he
    rw [he]
    apply sum_congr rfl
    intro k _
    dsimp [w]
    ring
  calc
    1 = ∑ k ∈ range (N + 1), w k := htotal.symm
    _ ≤ ∑ _k ∈ range (N + 1), w s := sum_le_sum (fun k hk => hmax k (by simpa using hk))
    _ = _ := by simp [w, mul_assoc]

private lemma geom_mass (p : ℝ) (m : ℕ) :
    (∑ k ∈ range m, (1 - p) * p ^ k) = 1 - p ^ m := by
  rw [← mul_sum, mul_neg_geom_sum]

open Classical in
private noncomputable def lowPiles {V : Type*} [Fintype V] (S : Finset V) (s : ℕ) :
    Finset (V → ℕ) :=
  @Finset.filter _ (fun C => ∀ v ∈ S, C v < 4) (Classical.decPred _) (level s)

private lemma mem_lowPiles {V : Type*} [Fintype V] {S : Finset V} {s : ℕ} {C : V → ℕ} :
    C ∈ lowPiles S s ↔ C ∈ level s ∧ ∀ v ∈ S, C v < 4 :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

open Classical in
private lemma count_low_piles {V : Type*} [Fintype V] (S : Finset V) (s : ℕ)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ((lowPiles S s).card : ℝ) *
      (p ^ s * (1 - p) ^ Fintype.card V) ≤ (1 - p ^ 4) ^ S.card := by
  let B := lowPiles S s
  let limits (v : V) := if v ∈ S then range 4 else range (s + 1)
  -- Product weights are constant on a level and sum independently over coordinate ranges.
  let W (C : V → ℕ) := ∏ v, (1 - p) * p ^ C v
  have hW (C : V → ℕ) (hC : C ∈ B) : W C = p ^ s * (1 - p) ^ Fintype.card V := by
    have hsum := mem_level.mp (mem_lowPiles.mp hC).1
    dsimp only [W]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, hsum, prod_const, card_univ, mul_comm]
  have hsub : B ⊆ Fintype.piFinset limits := by
    intro C hC
    rw [Fintype.mem_piFinset]
    obtain ⟨hlev, hlow⟩ := mem_lowPiles.mp hC
    intro v
    by_cases hv : v ∈ S
    · simpa [limits, hv] using hlow v hv
    · have hn := (Fintype.mem_piFinset.mp (mem_filter.mp hlev).1) v
      simpa [limits, hv] using hn
  have hsum : ∑ C ∈ B, W C = (B.card : ℝ) * (p ^ s * (1 - p) ^ Fintype.card V) := by
    rw [sum_congr rfl hW, sum_const, nsmul_eq_mul]
  rw [← hsum]
  calc
    _ ≤ ∑ C ∈ Fintype.piFinset limits, W C :=
      sum_le_sum_of_subset_of_nonneg hsub (fun C _ _ => by dsimp [W]; positivity)
    _ = ∏ v, ∑ k ∈ limits v, (1 - p) * p ^ k :=
      (prod_univ_sum limits (fun _ k => (1 - p) * p ^ k)).symm
    _ ≤ ∏ v, if v ∈ S then 1 - p ^ 4 else 1 := by
      apply Finset.prod_le_prod₀
      · intro v _
        exact sum_nonneg (fun _ _ => by positivity)
      · intro v _
        by_cases hv : v ∈ S
        · simp [limits, hv, geom_mass]
        · simp [limits, hv, geom_mass, pow_nonneg hp₀]
    _ = _ := by simp

open Classical in
private lemma half_le_cube_prob {d s : ℕ} (hs : 0 < s) (hn : 1 < 2 ^ d)
    (p : ℝ) (hp : p = (s : ℝ) / ((2 ^ d + s - 1 : ℕ) : ℝ))
    (hsmall : 2 * (2 : ℝ) ^ d * ((2 : ℝ) ^ d + s) * (1 - p ^ 4) ^ (d.choose 2) ≤ 1 - p) :
    (1 : ℝ) / 2 ≤ cubeProb d s := by
  let n := 2 ^ d
  let N := n + s - 1
  let good (C : Cube d → ℕ) := PebblingSolvable (gridGraph d 2) (gridCost fun _ => 2) C
  let A := (level (V := Cube d) s).card
  let bad := (level (V := Cube d) s).filter fun C => ¬good C
  let low (r : Cube d) := lowPiles (twoFlips r) s
  have hn' : Fintype.card (Cube d) = n := cube_card d
  have hNs : s < N := by omega
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hNs.pos
  change p = (s : ℝ) / N at hp
  have hp₀ : 0 < p := by rw [hp]; positivity
  have hp₁ : p < 1 := by
    rw [hp, div_lt_one hN₀]
    exact_mod_cast hNs
  let W := p ^ s * (1 - p) ^ n
  have hW : 0 < W := by dsimp [W]; positivity
  have hsub : bad ⊆ univ.biUnion low := by
    intro C hC
    obtain ⟨hlev, hbad⟩ := mem_filter.mp hC
    by_contra hb
    apply hbad
    intro r
    have hr : ¬∀ v ∈ twoFlips r, C v < 4 := by
      intro h
      exact hb (mem_biUnion.mpr ⟨r, mem_univ _, mem_lowPiles.mpr ⟨hlev, h⟩⟩)
    push Not at hr
    obtain ⟨v, hv, hC⟩ := hr
    exact reach_of_twoFlips hv hC
  have hcount : (bad.card : ℝ) * W ≤ n * (1 - p ^ 4) ^ (d.choose 2) := calc
    _ ≤ (∑ r, ((low r).card : ℝ)) * W := by
      apply mul_le_mul_of_nonneg_right _ hW.le
      exact_mod_cast (card_le_card hsub).trans (card_biUnion_le (s := univ) (t := low))
    _ ≤ ∑ _r : Cube d, (1 - p ^ 4) ^ (d.choose 2) := by
      rw [sum_mul]
      apply sum_le_sum
      intro r _
      change ((low r).card : ℝ) * W ≤ _
      have hl := count_low_piles (twoFlips r) s hp₀.le hp₁.le
      rw [hn', twoFlips_card] at hl
      exact hl
    _ = _ := by simp [hn']
  -- The binomial mass at its mode gives a lower bound on the weight of the whole level.
  have hdenom : 1 - p ≤ ((n : ℝ) + s) * A * W := by
    have hmode := binomial_at_mean hs hNs p hp
    have hA : A = N.choose s := by simp only [A, level_card, hn', N]
    have hN : (N : ℝ) + 1 = (n : ℝ) + s := by
      have he : N + 1 = n + s := by omega
      exact_mod_cast he
    have hpow : (1 - p) ^ (N - s) * (1 - p) = (1 - p) ^ n := by
      rw [← pow_succ, show N - s + 1 = n by omega]
    have h := mul_le_mul_of_nonneg_right hmode (sub_nonneg.mpr hp₁.le)
    rw [hN, ← hA, one_mul] at h
    calc
      _ ≤ (((n : ℝ) + s) * A * p ^ s * (1 - p) ^ (N - s)) * (1 - p) := h
      _ = _ := by dsimp only [W]; rw [← hpow]; ring
  have hbad : 2 * (bad.card : ℝ) ≤ A := by
    apply le_of_mul_le_mul_right _ (show 0 < ((n : ℝ) + s) * W by positivity)
    have h := mul_le_mul_of_nonneg_left hcount (show 0 ≤ 2 * ((n : ℝ) + s) by positivity)
    have h₁ : 2 * ((n : ℝ) + s) * (n * (1 - p ^ 4) ^ (d.choose 2)) ≤ 1 - p := by
      calc
        _ = 2 * (2 : ℝ) ^ d * ((2 : ℝ) ^ d + s) * (1 - p ^ 4) ^ (d.choose 2) := by
          dsimp only [n]
          push_cast
          ring
        _ ≤ _ := hsmall
    nlinarith only [h, h₁, hdenom]
  have hpartition := card_filter_add_card_filter_not (s := level (V := Cube d) s) good
  have hpR : (((level (V := Cube d) s).filter good).card : ℝ) + bad.card = A := by
    exact_mod_cast hpartition
  rw [cube_prob_eq, le_div_iff₀ (by exact_mod_cast cube_level_pos d s)]
  change (1 : ℝ) / 2 * A ≤ ((level s).filter good).card
  linarith

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma cube_rpow (d : ℕ) (a : ℝ) :
    ((2 : ℝ) ^ d) ^ a = Real.exp ((a * Real.log 2) * d) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  congr 1
  ring

private lemma cube_rpow_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℕ => ((2 : ℝ) ^ d) ^ a) atTop atTop := by
  simp_rw [cube_rpow]
  exact Real.tendsto_exp_atTop.comp
    ((tendsto_const_mul_atTop_of_pos (mul_pos ha log_two_pos)).mpr
      tendsto_natCast_atTop_atTop)

private lemma cube_rpow_zero {a : ℝ} (ha : a < 0) :
    Tendsto (fun d : ℕ => ((2 : ℝ) ^ d) ^ a) atTop (nhds 0) := by
  have hb : 0 < -(a * Real.log 2) := neg_pos.mpr (mul_neg_of_neg_of_pos ha log_two_pos)
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hb).mpr
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  simpa only [Function.comp_def, neg_mul, neg_neg, cube_rpow] using h

private lemma cube_rpow_littleO {a b : ℝ} (hab : a < b) :
    (fun d : ℕ => ((2 : ℝ) ^ d) ^ a) =o[atTop] fun d : ℕ => ((2 : ℝ) ^ d) ^ b := by
  have hpos := mul_pos (sub_pos.mpr hab) log_two_pos
  have hr (d : ℕ) :
      (b * Real.log 2) * d - (a * Real.log 2) * d = ((b - a) * Real.log 2) * d := by ring
  simp only [cube_rpow, Real.isLittleO_exp_comp_exp_comp, hr]
  exact (tendsto_const_mul_atTop_of_pos hpos).mpr tendsto_natCast_atTop_atTop

private lemma poly_le_cube {a : ℝ} (ha : 0 < a) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, c * (d + 1 : ℝ) ^ m ≤ ((2 : ℝ) ^ d) ^ a := by
  have h := (isLittleO_pow_exp_pos_mul_atTop m (mul_pos ha log_two_pos)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.def (inv_pos.mpr (mul_pos hc (pow_pos (by norm_num : (0 : ℝ) < 2) m))),
    eventually_ge_atTop 1] with d hd hd₁
  have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd₁
  simp only [Function.comp_apply, Real.norm_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ m),
    Real.norm_of_nonneg (Real.exp_nonneg _)] at hd
  have hcm : 0 < c * (2 : ℝ) ^ m := by positivity
  calc
    _ ≤ c * (2 * (d : ℝ)) ^ m := by gcongr; linarith
    _ = (d : ℝ) ^ m * (c * 2 ^ m) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [cube_rpow, ← le_div_iff₀ hcm, div_eq_inv_mul]
      exact hd

private lemma half_le_floor {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

private lemma lower_sample_bound {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∀ᶠ d : ℕ in atTop, cubeProb d ⌊((2 : ℝ) ^ d) ^ (1 - δ)⌋₊ ≤ 1 / 2 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (2 / δ))
  have hK₁ : 1 < K := by exact_mod_cast ((le_max_left _ _).trans_lt hK)
  have hKδ := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hK)
  have hsign : 1 - δ / 2 * (K : ℝ) < 0 := by linarith
  have hlim := (cube_rpow_zero hsign).add (cube_rpow_zero (neg_lt_zero.mpr (half_pos hδ)))
  have hf := cube_rpow_atTop (sub_pos.mpr hδ₁)
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) + 0 < 1 / 2),
    poly_le_cube (half_pos hδ) (2 * K) (by positivity : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ)),
    hf.eventually_ge_atTop (2 * K)] with d hlimd hpoly hd
  let n := (2 : ℝ) ^ d
  let s := ⌊n ^ (1 - δ)⌋₊
  let M : ℝ := ((2 * K + 1 : ℕ) : ℝ) * (d + 1 : ℝ) ^ (2 * K)
  have hn : 0 < n := by dsimp [n]; positivity
  have hd' : (2 : ℝ) * K ≤ n ^ (1 - δ) := hd
  have hK' : (1 : ℝ) < K := by exact_mod_cast hK₁
  have hfloor : n ^ (1 - δ) / 2 ≤ (s : ℝ) := half_le_floor (by linarith)
  have hs : K ≤ s := by exact_mod_cast (show (K : ℝ) ≤ s by linarith)
  have hs' : (s : ℝ) ≤ n ^ (1 - δ) := Nat.floor_le (by positivity)
  have hratio : (s : ℝ) / n ≤ n ^ (-δ) := by
    calc
      _ ≤ n ^ (1 - δ) / n := div_le_div_of_nonneg_right hs' hn.le
      _ = n ^ (1 - δ) / n ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hn, show 1 - δ - 1 = -δ by ring]
  have hf' : M * (s / n) ≤ n ^ (-(δ / 2)) := calc
    _ ≤ n ^ (δ / 2) * n ^ (-δ) :=
      mul_le_mul hpoly hratio (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn, show δ / 2 + -δ = -(δ / 2) by ring]
  refine (sparse_prob_bound hK₁ hs).trans ((add_le_add ?_ hf').trans hlimd.le)
  calc
    n * (M * (s / n)) ^ K ≤ n * (n ^ (-(δ / 2))) ^ K :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [M]; positivity) hf' _) hn.le
    _ = n ^ (1 - δ / 2 * (K : ℝ)) := by
      rw [← Real.rpow_natCast (n ^ (-(δ / 2))) K, ← Real.rpow_mul hn.le]
      calc
        _ = n ^ (1 : ℝ) * n ^ (-(δ / 2) * (K : ℝ)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring

open Classical in
private lemma threshold_lower {P : ℕ → ℕ → ℝ} {t g : ℕ → ℝ} {f : ℕ → ℕ}
    (ht : IsThresholdFunction P t)
    (hprob : ∀ᶠ d in atTop, P d (f d) ≤ 1 / 2)
    (hf : g =o[atTop] fun d => (f d : ℝ)) :
    ∀ᶠ d in atTop, g d ≤ t d := by
  let F (d : ℕ) := if t d < g d then f d else ⌈(d + 1 : ℝ) * t d⌉₊
  have hF : t =o[atTop] fun d => (F d : ℝ) := by
    apply IsLittleO.of_bound
    intro c hc
    filter_upwards [ht.1, hf.def hc,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / c)]
      with d htd hfd hd
    rw [Real.norm_of_nonneg htd.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    by_cases h : t d < g d
    · have hgd := htd.trans h
      simp only [Real.norm_of_nonneg hgd.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hfd
      simpa only [F, ite_eq_left h] using h.le.trans hfd
    · simp only [F, ite_eq_right h]
      have hm : 1 ≤ c * (d + 1 : ℝ) := by
        have hh := (div_le_iff₀ hc).mp hd
        nlinarith
      calc
        t d ≤ (c * (d + 1 : ℝ)) * t d := le_mul_of_one_le_left htd.le hm
        _ = c * ((d + 1 : ℝ) * t d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hc.le
  filter_upwards [hprob, ((ht.2 F).1 hF).eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)]
    with d hle hlt
  by_contra! h
  exact hle.not_gt (by simpa only [F, ite_eq_left h] using hlt)

open Classical in
private lemma threshold_upper {P : ℕ → ℕ → ℝ} {t g : ℕ → ℝ} {f : ℕ → ℕ}
    (ht : IsThresholdFunction P t)
    (hprob : ∀ᶠ d in atTop, (1 : ℝ) / 2 ≤ P d (f d))
    (hf : (fun d => (f d : ℝ)) =o[atTop] g)
    (hg : ∀ᶠ d in atTop, 0 ≤ g d) :
    ∀ᶠ d in atTop, t d ≤ g d := by
  let F (d : ℕ) := if g d < t d then f d else 0
  have hF : (fun d => (F d : ℝ)) =o[atTop] t := by
    apply IsLittleO.of_bound
    intro c hc
    filter_upwards [ht.1, hf.def hc, hg] with d htd hfd hgd
    by_cases h : g d < t d
    · have hgt : ‖g d‖ ≤ ‖t d‖ := by
        rw [Real.norm_of_nonneg htd.le]
        rw [Real.norm_of_nonneg hgd]
        exact h.le
      exact (by simpa only [F, ite_eq_left h] using hfd : ‖(F d : ℝ)‖ ≤ c * ‖g d‖).trans
        (mul_le_mul_of_nonneg_left hgt hc.le)
    · simpa only [F, ite_eq_right h, Nat.cast_zero, norm_zero] using
        mul_nonneg hc.le (norm_nonneg (t d))
  filter_upwards [hprob, ((ht.2 F).2 hF).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with d hge hlt
  by_contra! h
  exact hge.not_gt (by simpa only [F, ite_eq_left h] using hlt)

private noncomputable def upperSample (d : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ d / (d : ℝ) ^ (1 / 8 : ℝ)⌋₊

private lemma upper_sample_bound : ∀ᶠ d : ℕ in atTop, (1 : ℝ) / 2 ≤ cubeProb d (upperSample d) := by
  have hroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hroot.eventually_ge_atTop 4096,
    poly_le_cube zero_lt_one 1 (by norm_num : (0 : ℝ) < 2)] with d hd hb hpoly
  let a := (d : ℝ) ^ (1 / 8 : ℝ)
  let b := (d : ℝ) ^ (1 / 2 : ℝ)
  let n := (2 : ℝ) ^ d
  let s := upperSample d
  let N := (2 ^ d + s - 1 : ℕ)
  let p := (s : ℝ) / N
  let m := d.choose 2
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith
  have ha : 0 < a := Real.rpow_pos_of_pos hd₀ _
  have hb₀ : 0 < b := Real.rpow_pos_of_pos hd₀ _
  have hb' : 4096 ≤ b := hb
  have ha₁ : 1 ≤ a := Real.one_le_rpow (by linarith) (by norm_num)
  have had : a ≤ (d : ℝ) := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hn₀ : 0 < n := by dsimp [n]; positivity
  have hn₄ : 4 ≤ n := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    norm_num [n] at h ⊢
    exact h
  have hn₂ : 2 ≤ n := (by norm_num : (2 : ℝ) ≤ 4).trans hn₄
  have hna : 2 ≤ n / a := by
    apply (le_div_iff₀ ha).mpr
    have hp' : 2 * (d + 1 : ℝ) ≤ n := by simpa [n] using hpoly
    linarith only [had, hp']
  have hsl : n / a / 2 ≤ (s : ℝ) := half_le_floor hna
  have hsu : (s : ℝ) ≤ n / a := Nat.floor_le (by positivity)
  have hsn : (s : ℝ) ≤ n := hsu.trans ((div_le_iff₀ ha).mpr
    (le_mul_of_one_le_right hn₀.le ha₁))
  have hs : 0 < s := by exact_mod_cast (show (0 : ℝ) < s by linarith)
  have hnn : 1 < (2 : ℕ) ^ d := by
    have h : (1 : ℝ) < n := by linarith only [hn₂]
    dsimp only [n] at h
    exact_mod_cast h
  have hN : (N : ℝ) = n + s - 1 := by
    dsimp only [N, n]
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hN₀ : (0 : ℝ) < N := by linarith only [hN, hn₂, Nat.cast_nonneg (α := ℝ) s]
  have hp : 0 < p := by dsimp [p]; positivity
  have hpgap : 1 / 3 ≤ 1 - p := by
    have hle : p ≤ 2 / 3 := (div_le_iff₀ hN₀).mpr (by rw [hN]; linarith only [hsn, hn₂])
    linarith only [hle]
  have hp4 : p ^ 4 ≤ 1 := pow_le_one₀ hp.le (by linarith only [hpgap])
  have hpa : 1 ≤ p * (4 * a) := by
    have hp' : 1 / (4 * a) ≤ p := calc
      _ = (n / a / 2) / (2 * n) := by field_simp; ring
      _ ≤ (s : ℝ) / (2 * n) := div_le_div_of_nonneg_right hsl (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hN₀ (by rw [hN]; linarith)
    exact (div_le_iff₀ (by positivity : 0 < 4 * a)).mp hp'
  have hab : a ^ 4 = b := by
    dsimp only [a, b]
    rw [← Real.rpow_mul_natCast hd₀.le]
    norm_num
  have hbd : b ^ 2 = d := by
    dsimp only [b]
    rw [← Real.rpow_mul_natCast hd₀.le]
    norm_num
  have hp4b : 1 ≤ p ^ 4 * (256 * b) := by
    have h := pow_le_pow_left₀ zero_le_one hpa 4
    rw [one_pow, mul_pow, mul_pow, hab] at h
    norm_num at h
    exact h
  have hm : (d : ℝ) ^ 2 / 4 ≤ m := by
    have he := Nat.choose_succ_right_eq d 1
    rw [Nat.choose_one_right] at he
    have he' : (m : ℝ) * 2 = (d : ℝ) * (d - 1) := by
      have h := congrArg (fun x : ℕ => (x : ℝ)) he
      norm_num [m, Nat.cast_sub (show 1 ≤ d by omega)] at h ⊢
      exact h
    nlinarith [mul_nonneg hd₀.le (sub_nonneg.mpr hdR)]
  have hsize : (4 * (d : ℝ)) * (256 * b) ≤ m := by
    apply le_trans _ hm
    have hb'' : 4096 * b ≤ (d : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hb' hb₀.le]
    nlinarith [mul_le_mul_of_nonneg_left hb'' hd₀.le]
  have hexp : 4 * (d : ℝ) ≤ p ^ 4 * m := calc
    _ ≤ (4 * (d : ℝ)) * (p ^ 4 * (256 * b)) := le_mul_of_one_le_right (by positivity) hp4b
    _ = p ^ 4 * ((4 * (d : ℝ)) * (256 * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
  have htail : (1 - p ^ 4) ^ m ≤ Real.exp (-(4 * (d : ℝ))) := calc
    _ ≤ Real.exp (-(p ^ 4)) ^ m := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr hp4)
      simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p ^ 4))
    _ = Real.exp (-(p ^ 4 * m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hexp)
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    norm_num at h
    exact h
  have hexp' : Real.exp (-(4 * (d : ℝ))) ≤ n ^ (-4 : ℝ) := by
    rw [cube_rpow]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hlog hd₀.le]
  apply half_le_cube_prob hs hnn p rfl
  change 2 * n * (n + s) * (1 - p ^ 4) ^ m ≤ 1 - p
  calc
    _ ≤ 2 * n * (n + n) * n ^ (-4 : ℝ) := by
      gcongr
      exact htail.trans hexp'
    _ = 4 / n ^ 2 := by
      rw [Real.rpow_neg hn₀.le, Real.rpow_ofNat]
      field_simp
      ring
    _ ≤ 1 / 3 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      nlinarith only [pow_le_pow_left₀ (by norm_num : 0 ≤ (4 : ℝ)) hn₄ 2]
    _ ≤ _ := hpgap

private lemma lower_sample_littleO {ε δ : ℝ} (hδε : δ < ε) (hδ₁ : δ < 1) :
    (fun d : ℕ => ((2 : ℝ) ^ d) ^ (1 - ε)) =o[atTop]
      fun d : ℕ => (⌊((2 : ℝ) ^ d) ^ (1 - δ)⌋₊ : ℝ) := by
  have ho := cube_rpow_littleO (a := 1 - ε) (b := 1 - δ) (by linarith)
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [ho.def (half_pos hc),
    (cube_rpow_atTop (sub_pos.mpr hδ₁)).eventually_ge_atTop 2] with d hd hfloor
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hd
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (half_le_floor hfloor) hc.le]

private noncomputable def upperBound (ε : ℝ) (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d / Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ d)) ^ (1 - ε)

private lemma logb_cube (d : ℕ) : Real.logb 2 ((2 : ℝ) ^ d) = d := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

private lemma logb_dim_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Real.logb 2 (d : ℝ) := by
  apply Real.logb_pos (by norm_num)
  exact_mod_cast (show 1 < d by omega)

private lemma upper_bound_nonneg (ε : ℝ) : ∀ᶠ d in atTop, 0 ≤ upperBound ε d := by
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [upperBound, logb_cube]
  exact div_nonneg (by positivity) (Real.rpow_nonneg (logb_dim_pos hd).le _)

private lemma upper_sample_littleO (ε : ℝ) :
    (fun d => (upperSample d : ℝ)) =o[atTop] upperBound ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (1 - ε)
    (by norm_num : (0 : ℝ) < 1 / 8)).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hconst : 0 < Real.log 2 ^ (1 - ε) := Real.rpow_pos_of_pos log_two_pos _
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [h.def (mul_pos hc hconst), eventually_ge_atTop 2] with d hh hd
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  let a := (d : ℝ) ^ (1 / 8 : ℝ)
  let b := Real.logb 2 (d : ℝ) ^ (1 - ε)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := Real.rpow_pos_of_pos (logb_dim_pos hd) _
  have hba : b ≤ c * a := by
    dsimp only [b]
    rw [Real.logb, Real.div_rpow (Real.log_pos hdR).le log_two_pos.le, div_le_iff₀ hconst]
    change ‖Real.log (d : ℝ) ^ (1 - ε)‖ ≤ c * Real.log 2 ^ (1 - ε) * ‖a‖ at hh
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_pos hdR).le _),
      Real.norm_of_nonneg ha.le, mul_right_comm] using hh
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by
    rw [upperBound, logb_cube]; exact div_nonneg (by positivity) hb.le), upperBound,
    logb_cube]
  calc
    _ ≤ (2 : ℝ) ^ d / a := Nat.floor_le (by positivity)
    _ ≤ c * ((2 : ℝ) ^ d / b) := by
      rw [← mul_div_assoc, div_le_div_iff₀ ha hb]
      nlinarith [mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ (2 : ℝ) ^ d)]

/-- **Pebbling threshold bounds for the cubes (Czygrinow–Wagner, Alon).** For $d \ge 0$ let
$Q_d$ be the $d$-cube, the grid graph on $\{0, 1\}^d$, with cost $2$ on every edge, and let
$t : \mathbb{N} \to \mathbb{R}$ be a threshold function, as $d \to \infty$, for the probability
that a uniformly random configuration of $s$ pebbles on $Q_d$ is solvable. Write $n = 2^d$ and
$\lg = \log_2$. Then for every real $\varepsilon > 0$, as $d \to \infty$,
$n^{1-\varepsilon} = O(t(d))$ and $t(d) = O\big(n / (\lg \lg n)^{1-\varepsilon}\big)$, that is,
$t \in \Omega(n^{1-\varepsilon}) \cap O\big(n / (\lg \lg n)^{1-\varepsilon}\big)$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, Theorem 10 (`integers-2024-A93-thm-10`). -/
public theorem cube_pebbling_threshold_bounds (ε : ℝ) (hε : 0 < ε) (t : ℕ → ℝ)
    (ht : IsThresholdFunction
      (fun d s => solvableConfigurationProb (gridGraph d 2) (gridCost fun _ => 2) s) t) :
    (fun d : ℕ => ((2 : ℝ) ^ d) ^ (1 - ε)) =O[Filter.atTop] t ∧
      t =O[Filter.atTop]
        fun d : ℕ => (2 : ℝ) ^ d / Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ d)) ^ (1 - ε)
    := by
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hlo := threshold_lower ht (lower_sample_bound hδ hδ₁) (lower_sample_littleO hδε hδ₁)
  have hup := threshold_upper ht upper_sample_bound (upper_sample_littleO ε)
    (upper_bound_nonneg ε)
  constructor
  · apply IsBigO.of_bound'
    filter_upwards [ht.1, hlo] with d htd hd
    simpa only [Real.norm_of_nonneg (by positivity :
      0 ≤ ((2 : ℝ) ^ d) ^ (1 - ε)), Real.norm_of_nonneg htd.le] using hd
  · apply IsBigO.of_bound'
    filter_upwards [ht.1, hup, upper_bound_nonneg ε] with d htd hd hg
    change ‖t d‖ ≤ ‖upperBound ε d‖
    rwa [Real.norm_of_nonneg htd.le, Real.norm_of_nonneg hg]

end MetaMathlibExt
