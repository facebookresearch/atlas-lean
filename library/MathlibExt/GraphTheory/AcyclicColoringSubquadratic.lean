/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement and its definitions retain the formulation of Erdős Problem 797 from UnsolvedMath,
record UM-30007036 (EP-797), ulamai/UnsolvedMath v1.8.0, CC BY 4.0; see NOTICE. The source
record cites T. F. Bloom, Erdős Problems, Problem 797.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subquadratic acyclic coloring

We count proper colorings that also forbid alternating paths on four distinct vertices.
If a vertex extension creates such a path, two colors can be recovered from the other two;
only the path and a coloring with two vertices erased need be counted. The resulting palette
suffices for the little-oh statement; this counting argument is weaker than, and distinct from,
the $O(d^{4/3})$ bound of Alon, McDiarmid and Reed.
-/

namespace MathlibExt.GraphTheory.AcyclicChromaticMaxDegreeErdosProblem797Wanted

/-- An acyclic coloring: a proper coloring in which the union of any two color classes induces a
forest, i.e. no cycle uses only two colors. -/
@[expose] public def IsAcyclicColoring {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i j : Fin k, (G.induce {v | c v = i ∨ c v = j}).IsAcyclic

open Classical in
/-- Erdős Problem 797: `f(d) = o(d²)`, where `f(d)` is the largest acyclic chromatic number of a
finite graph with maximum degree `d`. -/
@[expose] public def acyclicChromaticSubquadratic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.maxDegree ≤ d → ∃ c : Fin n → Fin ⌊ε * (d : ℝ) ^ 2⌋₊, IsAcyclicColoring G c

open Finset Function SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

-- The two inequalities on opposite vertices exclude backtracking. Under proper coloring,
-- a three-cycle cannot alternate, so a repeated endpoint needs no separate check.
private def Good (G : SimpleGraph V) (S : Finset V) (f : V → Fin k) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, G.Adj x y → G.Adj y z → G.Adj z w →
    x ≠ z → y ≠ w → f x = f z → f y ≠ f w

private def cut (S : Finset V) (f : V → Fin k) (x : V) := if x ∈ S then f x else 0

omit [Fintype V] in
private lemma good_cut {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) {f : V → Fin k}
    (hf : Good G T f) : Good G S (cut S f) := by
  constructor
  · intro x hx y hy he
    simpa only [cut, ite_eq_left hx, ite_eq_left hy] using hf.1 x (h hx) y (h hy) he
  · intro x hx y hy z hz w hw
    simpa only [cut, ite_eq_left hx, ite_eq_left hy, ite_eq_left hz, ite_eq_left hw] using
      hf.2 x (h hx) y (h hy) z (h hz) w (h hw)

open Classical in
private noncomputable def pool (G : SimpleGraph V) (k : ℕ) [NeZero k] (S : Finset V) :=
  univ.filter fun f : V → Fin k => Good G S f ∧ ∀ x ∉ S, f x = 0

private lemma mem_pool {G : SimpleGraph V} {S : Finset V} {f : V → Fin k} :
    f ∈ pool G k S ↔ Good G S f ∧ ∀ x ∉ S, f x = 0 := by classical simp [pool]

private lemma cut_mem {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) {f : V → Fin k}
    (hf : Good G T f) : cut S f ∈ pool G k S :=
  mem_pool.mpr ⟨good_cut h hf, fun _ hx => ite_eq_right hx⟩

omit [Fintype V] [DecidableEq V] [NeZero k] in
private lemma good_congr {G : SimpleGraph V} {S : Finset V} {f g : V → Fin k}
    (he : ∀ x ∈ S, f x = g x) (hf : Good G S f) : Good G S g := by
  constructor
  · intro x hx y hy; rw [← he x hx, ← he y hy]; exact hf.1 x hx y hy
  · intro x hx y hy z hz w hw; rw [← he x hx, ← he y hy, ← he z hz, ← he w hw]
    exact hf.2 x hx y hy z hz w hw

variable (G : SimpleGraph V) [DecidableRel G.Adj]

-- Paths through v, grouped by the second vertex b of v's color. The third step
-- can start at either b (v is an endpoint) or v (v is an interior vertex).
private def triples (v : V) := (G.neighborFinset v).biUnion fun a =>
  (G.neighborFinset a).biUnion fun b => ((G.neighborFinset v ∪ G.neighborFinset b).image
    fun c => (a, b, c))

private lemma triple_mem {v a b c : V} (h1 : G.Adj v a) (h2 : G.Adj a b)
    (h3 : G.Adj v c ∨ G.Adj b c) : (a, b, c) ∈ triples G v := by
  simpa [triples, mem_neighborFinset] using And.intro h1 (And.intro h2 h3)

private lemma triple_bound {d : ℕ} (hd : G.maxDegree ≤ d) (v : V) :
    (triples G v).card ≤ 2 * d ^ 3 := by
  have hdeg (u : V) : (G.neighborFinset u).card ≤ d := (G.degree_le_maxDegree u).trans hd
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ G.neighborFinset v, d * (2 * d) := by
      refine sum_le_sum fun a _ => card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ ∈ G.neighborFinset a, 2 * d := sum_le_sum fun b _ =>
          card_image_le.trans ((card_union_le ..).trans (by have := hdeg v; have := hdeg b; omega))
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (2 * d) (hdeg a)
    _ ≤ d * (d * (2 * d)) := by simpa using Nat.mul_le_mul_right (d * (2 * d)) (hdeg v)
    _ = _ := by ring

omit [NeZero k] in
private lemma obstruction {T : Finset V} {v : V} {f : V → Fin k} (hg : Good G T f)
    (hb : ¬ Good G (insert v T) f) :
    (∃ a ∈ G.neighborFinset v, a ∈ T ∧ f v = f a) ∨
    ∃ a b c, (a, b, c) ∈ triples G v ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧
      a ≠ c ∧ b ≠ c ∧ f v = f b ∧ f a = f c := by
  classical
  by_cases hp : ∀ x ∈ insert v T, ∀ y ∈ insert v T, G.Adj x y → f x ≠ f y
  · right
    have h := fun hh => hb ⟨hp, hh⟩
    change ¬ ∀ x ∈ insert v T, ∀ y ∈ insert v T, ∀ z ∈ insert v T, ∀ w ∈ insert v T,
      G.Adj x y → G.Adj y z → G.Adj z w → x ≠ z → y ≠ w → f x = f z → f y ≠ f w at h
    push Not at h
    obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hyz, hzw, hxz, hyw, hfx, hfy⟩ := h
    have hxw : x ≠ w := fun e => hp x hx y hy hxy ((congrArg f e).trans hfy.symm)
    have inside {t : V} (ht : t ∈ insert v T) (hn : t ≠ v) := (mem_insert.mp ht).resolve_left hn
    by_cases ex : x = v
    · subst x
      exact ⟨y, z, w, triple_mem G hxy hyz (Or.inr hzw), inside hy hxy.ne.symm,
        inside hz hxz.symm, inside hw hxw.symm, hyw, hzw.ne, hfx, hfy⟩
    by_cases ey : y = v
    · subst y
      exact ⟨z, w, x, triple_mem G hyz hzw (Or.inl hxy.symm), inside hz hyz.ne.symm,
        inside hw hyw.symm, inside hx ex, hxz.symm, hxw.symm, hfy, hfx.symm⟩
    by_cases ez : z = v
    · subst z
      exact ⟨y, x, w, triple_mem G hyz.symm hxy.symm (Or.inl hzw), inside hy ey,
        inside hx ex, inside hw hzw.ne.symm, hyw, hxw, hfx.symm, hfy⟩
    by_cases ew : w = v
    · subst w
      exact ⟨z, y, x, triple_mem G hzw.symm hyz.symm (Or.inr hxy.symm), inside hz ez,
        inside hy ey, inside hx ex, hxz.symm, hxy.ne.symm, hfy.symm, hfx.symm⟩
    exact (hg.2 x (inside hx ex) y (inside hy ey) z (inside hz ez) w (inside hw ew)
      hxy hyz hzw hxz hyw hfx hfy).elim
  · left
    push Not at hp
    obtain ⟨x, hx, y, hy, hxy, he⟩ := hp
    rcases mem_insert.mp hx with rfl | hxT
    · exact ⟨y, (G.mem_neighborFinset ..).mpr hxy, (mem_insert.mp hy).resolve_left hxy.ne.symm, he⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨x, (G.mem_neighborFinset ..).mpr hxy.symm, hxT, he.symm⟩
    exact (hg.1 x hxT y hy hxy he).elim

-- Count extensions by one vertex. Every inadmissible extension is in an image from a
-- smaller pool: one vertex is erased on an edge conflict, two on an alternating path.
private lemma growth {d L : ℕ} (hd : G.maxDegree ≤ d) (hL : 0 < L)
    (hpaths : 2 * d ^ 3 ≤ L ^ 2) (hk : 2 * L + d ≤ k) (T : Finset V) (v : V) (hv : v ∉ T) :
    L * (pool G k T).card ≤ (pool G k (insert v T)).card := by
  classical
  induction T using Finset.strongInductionOn generalizing v with
  | _ T ih =>
    let P := pool G k T
    let H := pool G k (insert v T)
    let E := (G.neighborFinset v).biUnion fun a => P.image (fun f => update f v (f a))
    let R := (triples G v).filter fun t => t.2.2 ∈ T
    let paths (t : V × V × V) := (pool G k (T.erase t.2.2)).image
      fun f => update (update f t.2.2 (f t.1)) v (f t.2.1)
    let B := R.biUnion paths
    let ext (p : (V → Fin k) × Fin k) := update p.1 v p.2
    have he (f : V → Fin k) (i : Fin k) (x : V) (hx : x ∈ T) :
        ext (f, i) x = f x := update_of_ne (show x ≠ v from fun e => hv (e ▸ hx)) ..
    have maps (p : (V → Fin k) × Fin k) (hp : p ∈ P ×ˢ univ) : ext p ∈ H ∪ E ∪ B := by
      obtain ⟨f, i⟩ := p
      have hf := mem_pool.mp (mem_product.mp hp).1
      let g := ext (f, i)
      have gv : g v = i := update_self ..
      have ht (x) (hx : x ∈ T) : g x = f x := he f i x hx
      have hz (x) (hx : x ∉ insert v T) : g x = 0 := by
        have hn : x ≠ v := fun e => hx (mem_insert.mpr (Or.inl e))
        exact (update_of_ne hn ..).trans (hf.2 x (fun h => hx (mem_insert_of_mem h)))
      by_cases hgood : Good G (insert v T) g
      · exact mem_union_left _ (mem_union_left _ (mem_pool.mpr ⟨hgood, hz⟩))
      have hgT := good_congr (fun x hx => (ht x hx).symm) hf.1
      rcases obstruction G hgT hgood with
        ⟨a, ha, haT, heq⟩ | ⟨a, b, c, htr, ha, hb, hc, hac, hbc, h1, h2⟩
      · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨a, ha, mem_image.mpr
          ⟨f, (mem_product.mp hp).1, ?_⟩⟩))
        change update f v (f a) = update f v i
        rw [← ht a haT, ← heq, gv]
      · refine mem_union_right _ (mem_biUnion.mpr ⟨(a, b, c), mem_filter.mpr ⟨htr, hc⟩,
          mem_image.mpr ⟨cut (T.erase c) g, cut_mem (erase_subset ..) hgT, ?_⟩⟩)
        change update (update (cut (T.erase c) g) c (cut (T.erase c) g a)) v
          (cut (T.erase c) g b) = g
        funext x
        by_cases hxv : x = v
        · subst x; simp [cut, hb, hbc, h1]
        rw [update_of_ne hxv]
        by_cases hxc : x = c
        · subst x; simp [cut, ha, hac, h2]
        rw [update_of_ne hxc]
        by_cases hx : x ∈ T
        · exact ite_eq_left (mem_erase.mpr ⟨hxc, hx⟩)
        · rw [show cut (T.erase c) g x = 0 from ite_eq_right (fun h => hx (mem_of_mem_erase h))]
          exact (hz x (by simp [hxv, hx])).symm
    have hinj : Set.InjOn ext (↑(P ×ˢ (univ : Finset (Fin k))) : Set _) := by
      rintro ⟨f, i⟩ hp ⟨g, j⟩ hq heq
      have hf := (mem_pool.mp (mem_product.mp hp).1).2
      have hg := (mem_pool.mp (mem_product.mp hq).1).2
      apply Prod.ext
      · funext x
        by_cases hx : x ∈ T
        · exact (he _ _ _ hx).symm.trans ((congrFun heq x).trans (he _ _ _ hx))
        · rw [hf _ hx, hg _ hx]
      · simpa [ext] using congrFun heq v
    have htot := card_le_card_of_injOn ext maps hinj
    rw [card_product, card_univ, Fintype.card_fin] at htot
    have hc : P.card * k ≤ H.card + E.card + B.card := htot.trans
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
    have hE : E.card ≤ d * P.card := calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ G.neighborFinset v, P.card := sum_le_sum fun _ _ => card_image_le
      _ ≤ _ := by simpa using Nat.mul_le_mul_right P.card ((G.degree_le_maxDegree v).trans hd)
    have hB : L * B.card ≤ (2 * d ^ 3) * P.card := calc
      _ ≤ _ := Nat.mul_le_mul_left L (card_biUnion_le (s := R) (t := paths))
      _ = _ := mul_sum ..
      _ ≤ ∑ _ ∈ R, P.card := by
        refine sum_le_sum fun t ht => (Nat.mul_le_mul_left L card_image_le).trans ?_
        have hct := (mem_filter.mp ht).2
        simpa only [insert_erase hct] using ih _ (erase_ssubset hct) t.2.2 (notMem_erase _ _)
      _ ≤ _ := by
        have hR : R.card ≤ 2 * d ^ 3 :=
          (card_le_card (filter_subset ..)).trans (triple_bound G hd v)
        simpa using Nat.mul_le_mul_right P.card hR
    have hB' : B.card ≤ L * P.card := by
      apply Nat.le_of_mul_le_mul_left _ hL
      nlinarith only [hB, Nat.mul_le_mul_right P.card hpaths]
    change L * P.card ≤ H.card
    nlinarith only [hc, hE, hB', Nat.mul_le_mul_left P.card hk]

omit [DecidableEq V] [DecidableRel G.Adj] [NeZero k] in
private lemma acyclic_of_good {f : V → Fin k} (hf : Good G univ f) :
    IsAcyclicColoring G f := by
  have proper {x y : V} (h : G.Adj x y) := hf.1 x (mem_univ _) y (mem_univ _) h
  refine ⟨fun _ _ h => proper h, ?_⟩
  intro i j u p hp
  let w (t : ℕ) := (p.getVert t).val
  have colors (t : ℕ) : f (w t) = i ∨ f (w t) = j := (p.getVert t).prop
  have hl := hp.three_le_length
  have edge {t : ℕ} (ht : t < p.length) : G.Adj (w t) (w (t + 1)) := p.adj_getVert_succ ht
  have e0 := edge (show 0 < p.length by omega)
  have e1 := edge (show 1 < p.length by omega)
  have e2 := edge (show 2 < p.length by omega)
  have n02 : w 0 ≠ w 2 := by
    intro he
    have : (0 : ℕ) = 2 := hp.getVert_injOn' (by change 0 < p.length; omega)
      (by change 2 < p.length; omega) (Subtype.ext he)
    contradiction
  have n13 : w 1 ≠ w 3 := by
    intro he
    have : (1 : ℕ) = 3 := hp.getVert_injOn (by change 1 ≤ 1 ∧ _; omega)
      (by change 1 ≤ 3 ∧ _; omega) (Subtype.ext he)
    contradiction
  have alt {a b c : ℕ} (hab : G.Adj (w a) (w b)) (hbc : G.Adj (w b) (w c)) :
      f (w a) = f (w c) := by
    have := proper hab
    have := proper hbc
    rcases colors a with h | h <;> rcases colors b with g | g <;>
      rcases colors c with t | t <;> grind
  exact hf.2 _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) e0 e1 e2 n02 n13
    (alt e0 e1) (alt e1 e2)

omit [DecidableEq V] [NeZero k] in
private lemma exists_coloring {d L : ℕ} (hd : G.maxDegree ≤ d) (hL : 0 < L)
    (hpaths : 2 * d ^ 3 ≤ L ^ 2) (hk : 2 * L + d ≤ k) :
    ∃ f : V → Fin k, IsAcyclicColoring G f := by
  classical
  let : NeZero k := ⟨by omega⟩
  have pos (S : Finset V) : 0 < (pool G k S).card := by
    induction S using Finset.induction_on with
    | empty =>
      apply card_pos.mpr
      exact ⟨fun _ => 0, mem_pool.mpr ⟨by simp [Good], by simp⟩⟩
    | insert v T hv ih => exact (Nat.mul_pos hL ih).trans_le (growth G hd hL hpaths hk T v hv)
  obtain ⟨f, hf⟩ := card_pos.mp (pos univ)
  exact ⟨f, acyclic_of_good G (mem_pool.mp hf).1⟩

/-- **Subquadratic acyclic chromatic number.** For every $\varepsilon>0$ and all sufficiently
large $d$, every finite graph of maximum degree at most $d$ has a proper coloring with
$\lfloor\varepsilon d^2\rfloor$ colors in which each pair of color classes induces a forest.

Source: N. Alon, C. McDiarmid and B. Reed, *Acyclic coloring of graphs*, Random Structures
& Algorithms 2 (1991), 277–288, authors' copy,
[§1, Theorem 1.1, p. 278](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Acyclic%20colouring%20of%20graphs.pdf#page=2),
which proves the stronger upper bound $O(d^{4/3})$. The theorem above is proved here by the
counting argument described in the module docstring.

Source: Erdős Problems, Problem 797 (not read; unverified), which asks whether the least such
number of colours $f(d)$ is $o(d^2)$ and records the bounds
$d^{4/3}/(\log d)^{1/3}\ll f(d)\ll d^{4/3}$ of Alon, McDiarmid and Reed. -/
public theorem acyclicChromaticSubquadratic_holds : acyclicChromaticSubquadratic := by
  classical
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (9 / ε)
  filter_upwards [Filter.eventually_ge_atTop ((m + 1) ^ 2)] with d hd
  intro n G hG
  let s := Nat.sqrt d
  have hms : m + 1 ≤ s := Nat.le_sqrt'.mpr hd
  have hs : 1 ≤ s := by omega
  have hds : s ^ 2 ≤ d := Nat.sqrt_le' d
  have hs' : d < (s + 1) ^ 2 := Nat.lt_succ_sqrt' d
  have hdpos : 0 < d := by nlinarith
  let L := 2 * d * (s + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hpaths : 2 * d ^ 3 ≤ L ^ 2 := by
    dsimp [L]; nlinarith only [Nat.mul_le_mul_left (2 * d ^ 2) hs'.le,
      Nat.zero_le (2 * d ^ 2 * (s + 1) ^ 2)]
  have hms' : 9 ≤ ε * (s : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hm
    have h' : (m : ℝ) ≤ s := by exact_mod_cast (by omega : m ≤ s)
    nlinarith [mul_le_mul_of_nonneg_left h' hε.le]
  have hcoef : 4 * ((s : ℝ) + 1) + 1 ≤ ε * d := by
    have h := mul_le_mul_of_nonneg_right hms' (Nat.cast_nonneg s (α := ℝ))
    have hsq : (s : ℝ) ^ 2 ≤ d := by exact_mod_cast hds
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith [mul_le_mul_of_nonneg_left hsq hε.le]
  have hk : 2 * L + d ≤ ⌊ε * (d : ℝ) ^ 2⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    dsimp [L]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg d (α := ℝ))]
  exact exists_coloring G hG hL hpaths hk

end MathlibExt.GraphTheory.AcyclicChromaticMaxDegreeErdosProblem797Wanted
