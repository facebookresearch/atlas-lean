/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entringer–Jackson–Snyder extremal Wiener index theorem for trees

Among trees with $n$ vertices the Wiener index lies between $(n - 1)^2$ and
$\binom{n + 1}{3}$; for $n \ge 4$ the star is the only minimizer and the path the only
maximizer, up to isomorphism.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

private def induceUnivIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ≃g G.induce ((Finset.univ : Finset V) : Set V) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private noncomputable def wienerSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ u : V, ∑ v : V, G.dist u v

private theorem wienerIndex_univ_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) :
    wienerIndex G Finset.univ =
      ∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0 := by
  unfold wienerIndex
  have hterm : ∀ (u v : {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))}),
      (if u.1 < v.1 then
          (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).dist
            ⟨u.1, Finset.mem_coe.2 u.2⟩ ⟨v.1, Finset.mem_coe.2 v.2⟩
        else 0) =
        if u.1 < v.1 then G.dist u.1 v.1 else 0 := by
    intro u v
    split_ifs
    · exact (induceUnivIso G).dist_eq u.1 v.1
    · rfl
  simp only [hterm]
  have hin : ∀ u : Fin n,
      (∑ v ∈ (Finset.univ : Finset (Fin n)).attach, if u < v.1 then G.dist u v.1 else 0) =
        ∑ v : Fin n, if u < v then G.dist u v else 0 :=
    fun u ↦ Finset.sum_attach _ fun v ↦ if u < v then G.dist u v else 0
  simp_rw [hin]
  exact Finset.sum_attach _ fun u ↦ ∑ v : Fin n, if u < v then G.dist u v else 0

private theorem two_mul_wienerIndex {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * wienerIndex G Finset.univ = wienerSum G := by
  rw [wienerIndex_univ_eq_sum]
  unfold wienerSum
  have hpt : ∀ u v : Fin n,
      G.dist u v =
        (if u < v then G.dist u v else 0) + (if v < u then G.dist v u else 0) := by
    intro u v
    rcases lt_trichotomy u v with huv | rfl | hvu
    · simp only [huv, lt_asymm huv, ↓reduceIte, add_zero]
    · simp only [lt_self_iff_false, ↓reduceIte, add_zero, SimpleGraph.dist_self]
    · simp only [lt_asymm hvu, hvu, ↓reduceIte, zero_add, SimpleGraph.dist_comm]
  have hsum : (∑ u : Fin n, ∑ v : Fin n, G.dist u v) =
      (∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if v < u then G.dist v u else 0) := by
    calc (∑ u : Fin n, ∑ v : Fin n, G.dist u v)
        = ∑ u : Fin n, ∑ v : Fin n,
            ((if u < v then G.dist u v else 0) + (if v < u then G.dist v u else 0)) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hpt u v
      _ = (∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0) +
            (∑ u : Fin n, ∑ v : Fin n, if v < u then G.dist v u else 0) := by
          simp_rw [Finset.sum_add_distrib]
  rw [hsum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u v ↦ if v < u then G.dist v u else 0)]
  omega

private theorem wienerIndex_congr {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    wienerIndex G Finset.univ = wienerIndex H Finset.univ := by
  have h : 2 * wienerIndex G Finset.univ = 2 * wienerIndex H Finset.univ := by
    rw [two_mul_wienerIndex, two_mul_wienerIndex]
    unfold wienerSum
    refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
    refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
    exact (e.dist_eq u v).symm
  omega

private theorem starGraph_dist_eq {n : ℕ} (r u v : Fin n) :
    (SimpleGraph.starGraph r).dist u v =
      if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases hur : u = r ∨ v = r
  · have hadj : (SimpleGraph.starGraph r).Adj u v := by
      simp [SimpleGraph.starGraph_adj, huv, hur]
    simp [huv, hur, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  · simp only [not_or] at hur
    have hnot : ¬ (SimpleGraph.starGraph r).Adj u v := by
      simp [SimpleGraph.starGraph_adj, hur.1, hur.2]
    have hgt : 1 < (SimpleGraph.starGraph r).dist u v :=
      (SimpleGraph.connected_starGraph r).one_lt_dist_of_ne_of_not_adj huv hnot
    have hur' : (SimpleGraph.starGraph r).Adj u r := by
      simp [SimpleGraph.starGraph_adj, hur.1]
    have hrv' : (SimpleGraph.starGraph r).Adj r v := by
      simp [SimpleGraph.starGraph_adj, Ne.symm hur.2]
    have hle : (SimpleGraph.starGraph r).dist u v ≤ 2 :=
      SimpleGraph.dist_le (.cons hur' (.cons hrv' .nil))
    have hval : (SimpleGraph.starGraph r).dist u v = 2 := by omega
    simp [huv, hur.1, hur.2, hval]

/-- **Wiener index of the star.** For every vertex $r$ of the vertex set $\{0, \dots, n - 1\}$,
so that $n \ge 1$, the star $K_{1,n-1}$ with centre $r$, in which $r$ is adjacent to every other
vertex and there are no other edges, has Wiener index
$W(K_{1,n-1}) = \sum_{\{u, v\}} d(u, v) = (n - 1)^2$, the sum running over unordered pairs of
distinct vertices.

Source: R. C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401 (p. 285,
the value $mn + m(m - 1) + n(n - 1)$ for $K_{m,n}$, here with $m = 1$). -/
public theorem wienerIndex_starGraph (n : ℕ) (r : Fin n) :
    wienerIndex (SimpleGraph.starGraph r) Finset.univ = (n - 1) ^ 2 := by
  have htwo : 2 * wienerIndex (SimpleGraph.starGraph r) Finset.univ = 2 * (n - 1) ^ 2 := by
    rw [two_mul_wienerIndex]
    unfold wienerSum
    simp_rw [starGraph_dist_eq]
    have hrow : ∀ u : Fin n,
        (∑ v : Fin n, if u = v then 0 else if u = r ∨ v = r then 1 else 2) =
          if u = r then n - 1 else 2 * n - 3 := by
      intro u
      by_cases hur : u = r
      · subst u
        have hsum : (∑ v : Fin n, if r = v then 0 else if r = r ∨ v = r then 1 else 2) =
            ∑ v ∈ Finset.univ.erase r, (1 : ℕ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hrv : r ≠ v := (Finset.mem_erase.mp hv).1.symm
          simp [hrv]
        rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
          Finset.card_fin, smul_eq_mul, mul_one]
        simp
      · have hn2 : 2 ≤ n := by
          have := r.isLt
          by_contra hlt
          have h1 : n = 1 := by omega
          subst h1
          exact hur (Subsingleton.elim u r)
        let S := (Finset.univ.erase u).erase r
        have hru : r ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨Ne.symm hur, Finset.mem_univ r⟩
        have hsum : (∑ v : Fin n, if u = v then 0 else if u = r ∨ v = r then 1 else 2) =
            1 + ∑ _ ∈ S, (2 : ℕ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          simp only [↓reduceIte, zero_add]
          rw [← Finset.add_sum_erase _ _ hru]
          have hr_term : (if u = r then 0 else if u = r ∨ r = r then 1 else 2) = 1 := by
            simp [hur]
          rw [hr_term]
          congr 1
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          obtain ⟨hvr, hvu_mem⟩ := Finset.mem_erase.mp hv
          have hvu : u ≠ v := (Finset.mem_erase.mp hvu_mem).1.symm
          simp [hvu, hur, hvr]
        rw [hsum, Finset.sum_const, Finset.card_erase_of_mem hru,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin, smul_eq_mul]
        simp only [hur, ↓reduceIte]
        omega
    simp_rw [hrow]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp only [↓reduceIte]
    have hrest : (∑ u ∈ Finset.univ.erase r, if u = r then n - 1 else 2 * n - 3) =
        (n - 1) * (2 * n - 3) := by
      have h1 : (∑ u ∈ Finset.univ.erase r, if u = r then n - 1 else 2 * n - 3) =
          ∑ _ ∈ Finset.univ.erase r, (2 * n - 3) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp [(Finset.mem_erase.mp hu).1]
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin,
        smul_eq_mul]
    rw [hrest]
    rcases n with _ | _ | m
    · exact r.elim0
    · simp
    · have ha : m + 2 - 1 = m + 1 := rfl
      have hb : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
      rw [ha, hb]
      ring
  omega

private theorem pathGraph_walk_length_ge {n : ℕ} :
    ∀ {u v : Fin n} (p : (SimpleGraph.pathGraph n).Walk u v), v.val - u.val ≤ p.length
  | _, _, .nil => by omega
  | _, _, .cons hadj q => by
    have ih := pathGraph_walk_length_ge q
    rw [SimpleGraph.pathGraph_adj] at hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem pathGraph_dist_le_sub {n : ℕ} :
    ∀ k : ℕ, ∀ u v : Fin n, u.val ≤ v.val → v.val - u.val = k →
      (SimpleGraph.pathGraph n).dist u v ≤ k
  | 0, u, v, huv, hdiff => by
    have heq : u = v := Fin.ext (by omega)
    subst heq
    simp
  | k + 1, u, v, huv, hdiff => by
    let w : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph n).Adj u w := by
      rw [SimpleGraph.pathGraph_adj]
      left
      rfl
    have hwv : w.val ≤ v.val := by dsimp [w]; omega
    have hwdiff : v.val - w.val = k := by dsimp [w]; omega
    have hrec := pathGraph_dist_le_sub k w v hwv hwdiff
    have hconn : (SimpleGraph.pathGraph n).Connected :=
      SimpleGraph.connected_pathGraph.mpr (by have := u.isLt; omega)
    have htri := hconn.dist_triangle (u := u) (v := w) (w := v)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    omega

private theorem pathGraph_dist_eq_sub {n : ℕ} {u v : Fin n} (huv : u.val ≤ v.val) :
    (SimpleGraph.pathGraph n).dist u v = v.val - u.val := by
  have hle := pathGraph_dist_le_sub (v.val - u.val) u v huv rfl
  have hconn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by have := u.isLt; omega)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hge := pathGraph_walk_length_ge p
  omega

private theorem two_mul_sum_fin_sub (n : ℕ) :
    2 * (∑ i : Fin n, (n - i.val)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    ring_nf at ih ⊢
    omega

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases n with
    | zero => decide
    | succ m =>
      have : m + 1 - 1 = m := rfl
      have h1 : m + 1 + 1 - 1 = m + 1 := rfl
      rw [this] at ih
      rw [h1]
      nlinarith

private theorem six_mul_choose_three (n : ℕ) : 6 * (n + 1).choose 3 = (n - 1) * n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    have hc2 := two_mul_choose_two (n + 1)
    cases n with
    | zero => decide
    | succ m =>
      have ha : m + 1 - 1 = m := rfl
      have hb : m + 1 + 1 - 1 = m + 1 := rfl
      rw [ha] at ih
      rw [hb] at hc2 ⊢
      linarith

private theorem six_mul_wienerIndex_pathGraph (n : ℕ) :
    6 * wienerIndex (SimpleGraph.pathGraph n) Finset.univ = (n - 1) * n * (n + 1) := by
  induction n with
  | zero =>
    rw [wienerIndex_univ_eq_sum]
    simp
  | succ n ih =>
    have hsum : wienerIndex (SimpleGraph.pathGraph (n + 1)) Finset.univ =
        wienerIndex (SimpleGraph.pathGraph n) Finset.univ + ∑ u : Fin n, (n - u.val) := by
      rw [wienerIndex_univ_eq_sum, wienerIndex_univ_eq_sum]
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ v : Fin (n + 1),
          if Fin.last n < v then (SimpleGraph.pathGraph (n + 1)).dist (Fin.last n) v else 0) =
          0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hnot : ¬ Fin.last n < v := by
          simp only [Fin.lt_def, Fin.val_last]
          omega
        simp [hnot]
      rw [hlast, add_zero]
      have hrow : ∀ u : Fin n,
          (∑ v : Fin (n + 1),
            if u.castSucc < v then
              (SimpleGraph.pathGraph (n + 1)).dist u.castSucc v
            else 0) =
            (∑ v : Fin n, if u < v then (SimpleGraph.pathGraph n).dist u v else 0) +
              (n - u.val) := by
        intro u
        rw [Fin.sum_univ_castSucc]
        have hu_last : u.castSucc < Fin.last n := by
          simp [Fin.lt_def]
        have hlast_term : (if u.castSucc < Fin.last n then
            (SimpleGraph.pathGraph (n + 1)).dist u.castSucc (Fin.last n) else 0) =
            n - u.val := by
          simp only [hu_last, ↓reduceIte, pathGraph_dist_eq_sub (le_of_lt hu_last),
            Fin.val_last, Fin.val_castSucc]
        rw [hlast_term]
        congr 1
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : u < v
        · have huv' : u.castSucc < v.castSucc := huv
          simp only [huv', huv, ↓reduceIte]
          rw [pathGraph_dist_eq_sub (le_of_lt huv'), pathGraph_dist_eq_sub (le_of_lt huv)]
          rfl
        · have huv' : ¬ u.castSucc < v.castSucc := huv
          simp only [huv', huv, ↓reduceIte]
      simp_rw [hrow, Finset.sum_add_distrib]
    rw [hsum, mul_add, ih]
    have htri := two_mul_sum_fin_sub n
    cases n with
    | zero => simp at htri ⊢
    | succ m =>
      have ha : m + 1 - 1 = m := rfl
      have hb : m + 1 + 1 - 1 = m + 1 := rfl
      rw [ha, hb]
      linarith

/-- **Wiener index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has Wiener index $W(P_n) = \binom{n + 1}{3}$, and
$6 \binom{n + 1}{3} = (n - 1)\, n\, (n + 1)$, where $n - 1$ is truncated subtraction (both sides
are $0$ for $n = 0$).

Source: R. C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401 (p. 284,
the value $(n^3 - n)/6$). -/
public theorem wienerIndex_pathGraph (n : ℕ) :
    wienerIndex (SimpleGraph.pathGraph n) Finset.univ = (n + 1).choose 3 ∧
      6 * (n + 1).choose 3 = (n - 1) * n * (n + 1) := by
  have h1 := six_mul_wienerIndex_pathGraph n
  have h2 := six_mul_choose_three n
  exact ⟨by omega, h2⟩

private theorem le_wienerIndex_and_star_iff {n : ℕ} (T : SimpleGraph (Fin n))
    (hT : T.IsTree) :
    (n - 1) ^ 2 ≤ wienerIndex T Finset.univ ∧
      (4 ≤ n → (wienerIndex T Finset.univ = (n - 1) ^ 2 ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) := by
  classical
  let lb : Fin n → Fin n → ℕ := fun u v ↦
    if u = v then 0 else if T.Adj u v then 1 else 2
  have hpt : ∀ u v : Fin n, lb u v ≤ T.dist u v := by
    intro u v
    dsimp [lb]
    split_ifs with huv hadj
    · simp
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    · exact hT.connected.one_lt_dist_of_ne_of_not_adj huv hadj
  have hpt_add : ∀ u v : Fin n,
      lb u v + (if T.Adj u v then 1 else 0) = if u = v then 0 else 2 := by
    intro u v
    dsimp [lb]
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : T.Adj u v <;> simp [huv, hadj]
  have hdeg_sum : ∑ u : Fin n, ∑ v : Fin n, (if T.Adj u v then (1 : ℕ) else 0) =
      2 * (n - 1) := by
    have hrow : ∀ u : Fin n,
        (∑ v : Fin n, if T.Adj u v then (1 : ℕ) else 0) = T.degree u := by
      intro u
      have hflt : T.neighborFinset u = Finset.univ.filter (T.Adj u) := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [← T.card_neighborFinset_eq_degree, hflt, Finset.card_filter]
    simp_rw [hrow, T.sum_degrees_eq_twice_card_edges]
    have hc := hT.card_edgeFinset
    rw [Fintype.card_fin] at hc
    omega
  have hdiag : ∑ u : Fin n, ∑ v : Fin n, (if u = v then (0 : ℕ) else 2) =
      2 * n * (n - 1) := by
    have hrow : ∀ u : Fin n, (∑ v : Fin n, if u = v then (0 : ℕ) else 2) = 2 * (n - 1) := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [↓reduceIte, zero_add]
      have h1 : (∑ v ∈ Finset.univ.erase u, if u = v then (0 : ℕ) else 2) =
          ∑ _ ∈ Finset.univ.erase u, 2 := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp [(Finset.mem_erase.mp hv).1.symm]
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin,
        smul_eq_mul, mul_comm]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hlb_sum : ∑ u : Fin n, ∑ v : Fin n, lb u v = 2 * (n - 1) ^ 2 := by
    have hsum : (∑ u : Fin n, ∑ v : Fin n, lb u v) +
        (∑ u : Fin n, ∑ v : Fin n, if T.Adj u v then (1 : ℕ) else 0) =
        ∑ u : Fin n, ∑ v : Fin n, if u = v then (0 : ℕ) else 2 := by
      simp_rw [← Finset.sum_add_distrib, hpt_add]
    rw [hdeg_sum, hdiag] at hsum
    have hn1 : 1 ≤ n := by
      by_contra h
      have h0 : n = 0 := by omega
      subst h0
      exact isEmptyElim (hT.nonempty).some
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ha : m + 1 - 1 = m := rfl
    rw [ha] at hsum ⊢
    nlinarith
  have hle_sum : 2 * (n - 1) ^ 2 ≤ 2 * wienerIndex T Finset.univ := by
    rw [two_mul_wienerIndex, ← hlb_sum]
    unfold wienerSum
    exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v
  refine ⟨by omega, fun hn4 ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hsum_eq : (∑ u : Fin n, ∑ v : Fin n, lb u v) =
        ∑ u : Fin n, ∑ v : Fin n, T.dist u v := by
      rw [hlb_sum, ← wienerSum.eq_def, ← two_mul_wienerIndex, heq]
    have hdist_eq : ∀ u v : Fin n, T.dist u v = lb u v := by
      have hu := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin n)))
        (fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v)).mp hsum_eq
      intro u v
      have hv := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin n)))
        (fun w _ ↦ hpt u w)).mp (hu u (Finset.mem_univ u))
      exact (hv v (Finset.mem_univ v)).symm
    have hdeg_ex : ∃ c : Fin n, 2 ≤ T.degree c := by
      by_contra hno
      push Not at hno
      have hle_sum_deg : ∑ v : Fin n, T.degree v ≤ n := by
        calc ∑ v : Fin n, T.degree v
            ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun v _ ↦ by
              have := hno v
              omega
          _ = n := by simp
      rw [T.sum_degrees_eq_twice_card_edges] at hle_sum_deg
      have hc := hT.card_edgeFinset
      rw [Fintype.card_fin] at hc
      omega
    obtain ⟨c, hc⟩ := hdeg_ex
    by_cases hall : ∀ w : Fin n, w ≠ c → T.Adj c w
    · have hstar_le : (SimpleGraph.starGraph c).edgeFinset ⊆ T.edgeFinset := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.starGraph_adj] at he
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          rcases he with ⟨hxy, rfl | rfl⟩
          · exact hall y hxy.symm
          · exact (hall x hxy).symm
      have hcard_eq : T.edgeFinset.card = (SimpleGraph.starGraph c).edgeFinset.card := by
        have h1 := hT.card_edgeFinset
        have h2 := (SimpleGraph.isTree_starGraph c).card_edgeFinset
        omega
      have hE_eq : (SimpleGraph.starGraph c).edgeFinset = T.edgeFinset :=
        Finset.eq_of_subset_of_card_le hstar_le (le_of_eq hcard_eq)
      refine ⟨c, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩⟩
      intro p q
      have := congrArg (fun E : Finset (Sym2 (Fin n)) ↦ s(p, q) ∈ E) hE_eq
      simpa [SimpleGraph.mem_edgeFinset] using this
    · exfalso
      push Not at hall
      obtain ⟨w, hwc, hncw⟩ := hall
      have hdw : T.dist c w = 2 := by
        rw [hdist_eq]
        simp [lb, hwc.symm, hncw]
      obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist c w
      rw [hdw] at hp
      cases p with
      | nil => simp at hp
      | cons hcm q =>
        rename_i m
        cases q with
        | nil => simp at hp
        | cons hmw r =>
          rename_i w'
          cases r with
          | nil =>
            have h2nbr : 1 < (T.neighborFinset c).card := by
              rw [T.card_neighborFinset_eq_degree]
              omega
            obtain ⟨a, ha_mem, ham⟩ : ∃ a ∈ T.neighborFinset c, a ≠ m := by
              obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp h2nbr
              by_cases hx1m : x₁ = m
              · exact ⟨x₂, hx₂, hx1m ▸ hne.symm⟩
              · exact ⟨x₁, hx₁, hx1m⟩
            have hca : T.Adj c a := (T.mem_neighborFinset c a).mp ha_mem
            have haw_ne : a ≠ w := fun h ↦ hncw (h ▸ hca)
            let p₁ : T.Walk a w := .cons hca.symm (.cons hcm (.cons hmw .nil))
            have hp₁_path : p₁.IsPath := by
              simp [p₁, SimpleGraph.Walk.cons_isPath_iff, hca.ne.symm, ham, haw_ne, hcm.ne,
                hwc.symm, hmw.ne]
            obtain ⟨p₂, hp₂_path, hp₂_len⟩ := hT.connected.exists_path_of_dist a w
            have hpeq : p₁ = p₂ := (hT.existsUnique_path a w).unique hp₁_path hp₂_path
            have h3 : T.dist a w = 3 := by
              rw [← hp₂_len, ← hpeq]
              rfl
            have hle2 : T.dist a w ≤ 2 := by
              rw [hdist_eq]
              dsimp [lb]
              split_ifs <;> omega
            omega
          | cons _ _ => simp at hp
  · rintro ⟨c, ⟨e⟩⟩
    rw [wienerIndex_congr e]
    exact wienerIndex_starGraph n c

private theorem isAcyclic_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (S : Set V) :
    (G.induce S).IsAcyclic :=
  hG.comap ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective

private theorem exists_deg_le_one_of_isAcyclic {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) {S : Finset V}
    (hS : S.Nonempty) : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 1 := by
  classical
  let H := G.induce (S : Set V)
  have hH : H.IsAcyclic := isAcyclic_induce hG (S : Set V)
  have : Nonempty ↥(S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hle := hH.ncard_edgeSet_add_one_le_card
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hle
  have hsum : ∑ v : ↥(S : Set V), H.degree v = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : ↥(S : Set V), H.degree v = (S.filter (G.Adj v.1)).card := by
    intro v
    change (H.neighborFinset v).card = (S.filter (G.Adj v.1)).card
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
    · intro u hu
      have hadj : G.Adj v.1 u.1 := (H.mem_neighborFinset v u).mp hu
      exact Finset.mem_filter.mpr ⟨u.2, hadj⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.val_injective h
    · intro u hu
      obtain ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, huS⟩, (H.mem_neighborFinset v ⟨u, huS⟩).mpr hadj, rfl⟩
  by_contra hcon
  push Not at hcon
  have h2 : ∑ v : ↥(S : Set V), 2 ≤ ∑ v : ↥(S : Set V), H.degree v := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [hdeg v]
    exact hcon v.1 v.2
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

private theorem not_mem_support_of_isPath_of_degree_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v ≤ 1) :
    ∀ {x y : V} (p : G.Walk x y), p.IsPath → x ≠ v → y ≠ v → v ∉ p.support
  | _, _, .nil, _, hx, _, h => hx (List.mem_singleton.mp h).symm
  | x, y, .cons hxw p', hp, hx, hy, hmem => by
    classical
    rename_i w
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact hx rfl
    · by_cases hwv : w = v
      · subst w
        cases p' with
        | nil => exact hy rfl
        | cons hvz q =>
          rename_i z
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          have hxz : x ≠ z := by
            rintro rfl
            exact hnodup.1 (by simp)
          have h2 : ({x, z} : Finset V) ⊆ G.neighborFinset v := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr hxw.symm
            · exact (G.mem_neighborFinset _ _).mpr hvz
          have hle := Finset.card_le_card h2
          rw [Finset.card_pair hxz] at hle
          change 2 ≤ G.degree v at hle
          omega
      · exact not_mem_support_of_isPath_of_degree_le_one G hv p' hp.of_cons hwv hy hmem'

private def walk_induce_of_not_mem_support {V : Type*} {G : SimpleGraph V} {v : V} :
    ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ≠ v) →
      ∀ (hx : x ≠ v) (hy : y ≠ v), (G.induce ({v}ᶜ : Set V)).Walk ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil, _, hx, _ => .nil
  | _, _, .cons hxw p', hsupp, hx, hy => by
    rename_i w
    have hw : w ≠ v := hsupp w (by simp)
    let edge : (G.induce ({v}ᶜ : Set V)).Adj ⟨_, hx⟩ ⟨w, hw⟩ := hxw
    exact .cons edge (walk_induce_of_not_mem_support p' (fun z hz ↦ hsupp z (by simp [hz])) hw hy)

private theorem isTree_induce_compl_singleton_of_degree_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {v : V} (hv : G.degree v ≤ 1) (h2 : 2 ≤ Fintype.card V) :
    (G.induce ({v}ᶜ : Set V)).IsTree := by
  classical
  have hne : Nonempty ↥({v}ᶜ : Set V) := by
    have hpos : 0 < ({v} : Finset V)ᶜ.card := by
      rw [Finset.card_compl, Finset.card_singleton]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨x, Finset.notMem_singleton.mp (Finset.mem_compl.mp hx)⟩⟩
  refine ⟨⟨fun x y ↦ ?_⟩, isAcyclic_induce hG.isAcyclic ({v}ᶜ : Set V)⟩
  obtain ⟨p, hp, _⟩ := hG.existsUnique_path x.1 y.1
  have hnot := not_mem_support_of_isPath_of_degree_le_one G hv p hp x.2 y.2
  exact ⟨walk_induce_of_not_mem_support p (fun z hz hzv ↦ by subst z; exact hnot hz) x.2 y.2⟩

private theorem walk_induce_length {V : Type*} {G : SimpleGraph V} {v : V} :
    ∀ {x y : V} (p : G.Walk x y) (hs : ∀ z ∈ p.support, z ≠ v)
      (hx : x ≠ v) (hy : y ≠ v),
      (walk_induce_of_not_mem_support p hs hx hy).length = p.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ p', hs, _, hy => by
    simp only [walk_induce_of_not_mem_support, SimpleGraph.Walk.length_cons]
    exact congrArg (· + 1)
      (walk_induce_length p' (fun z hz ↦ hs z (by simp [hz])) (hs _ (by simp)) hy)

private theorem dist_induce_compl_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {v : V} (hv : T.degree v ≤ 1) (h2 : 2 ≤ Fintype.card V)
    {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    T.dist x y = (T.induce ({v}ᶜ : Set V)).dist ⟨x, hx⟩ ⟨y, hy⟩ := by
  let T' := T.induce ({v}ᶜ : Set V)
  have hT' : T'.IsTree := isTree_induce_compl_singleton_of_degree_le_one hT hv h2
  let f : T' →g T := ⟨Subtype.val, fun h ↦ h⟩
  have hle : T.dist x y ≤ T'.dist ⟨x, hx⟩ ⟨y, hy⟩ :=
    f.dist_le (hT'.connected ⟨x, hx⟩ ⟨y, hy⟩)
  obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist x y
  have hnot : v ∉ p.support :=
    not_mem_support_of_isPath_of_degree_le_one T hv p hp_path hx hy
  have hs : ∀ z ∈ p.support, z ≠ v := fun z hz hzv ↦ by subst z; exact hnot hz
  let q : T'.Walk ⟨x, hx⟩ ⟨y, hy⟩ := walk_induce_of_not_mem_support p hs hx hy
  have hlen : q.length = p.length := walk_induce_length p hs hx hy
  have hge : T'.dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ T.dist x y := by
    rw [← hp_len, ← hlen]
    exact SimpleGraph.dist_le q
  exact le_antisymm hle hge

private theorem dist_leaf_eq_one_add {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {v u : V} (hv_nbr : T.neighborFinset v = {u}) (h2 : 2 ≤ Fintype.card V)
    {y : V} (hy : y ≠ v) :
    T.dist v y = 1 + (T.induce ({v}ᶜ : Set V)).dist ⟨u, by
      have hvu := (T.mem_neighborFinset v u).mp (hv_nbr ▸ Finset.mem_singleton_self u)
      exact hvu.ne.symm⟩ ⟨y, hy⟩ := by
  have hvu : T.Adj v u := (T.mem_neighborFinset v u).mp (hv_nbr ▸ Finset.mem_singleton_self u)
  have huv : u ≠ v := hvu.ne.symm
  have hv_deg : T.degree v ≤ 1 := by
    rw [← T.card_neighborFinset_eq_degree, hv_nbr, Finset.card_singleton]
  have hdist_uv : T.dist u y = (T.induce ({v}ᶜ : Set V)).dist ⟨u, huv⟩ ⟨y, hy⟩ :=
    dist_induce_compl_eq hT hv_deg h2 huv hy
  have hle : T.dist v y ≤ 1 + (T.induce ({v}ᶜ : Set V)).dist ⟨u, huv⟩ ⟨y, hy⟩ := by
    have htri := hT.connected.dist_triangle (u := v) (v := u) (w := y)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hvu, hdist_uv] at htri
    exact htri
  obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist v y
  have hge : 1 + (T.induce ({v}ᶜ : Set V)).dist ⟨u, huv⟩ ⟨y, hy⟩ ≤ T.dist v y := by
    cases p with
    | nil => exact absurd rfl hy.symm
    | cons hvw q =>
      rename_i w
      have hwu : w = u := Finset.mem_singleton.mp (hv_nbr ▸ (T.mem_neighborFinset v w).mpr hvw)
      subst hwu
      have hq := SimpleGraph.dist_le q
      simp only [SimpleGraph.Walk.length_cons] at hp_len
      omega
  omega

private theorem range_card_of_downward_closed {D : Finset ℕ}
    (hdown : ∀ d : ℕ, d + 1 ∈ D → d ∈ D) : D = Finset.range D.card := by
  let r := D.card
  have hsub : D ⊆ Finset.range r := by
    intro x hx
    rw [Finset.mem_range]
    by_contra hge
    have hrx : r ≤ x := by omega
    have hall : ∀ k ≤ x, k ∈ D := by
      intro k hk
      obtain ⟨d, hd⟩ : ∃ d, x - k = d := ⟨x - k, rfl⟩
      induction d generalizing k with
      | zero =>
        have hkx : k = x := by omega
        exact hkx ▸ hx
      | succ d ih =>
        exact hdown k (ih (k + 1) (by omega) (by omega))
    have hrange : Finset.range (r + 1) ⊆ D := fun k hk ↦
      hall k (by have := Finset.mem_range.mp hk; omega)
    have hcard := Finset.card_le_card hrange
    rw [Finset.card_range] at hcard
    change r + 1 ≤ r at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

private theorem exists_adj_dist_pred {W : Type*} (H : SimpleGraph W) (hH : H.Connected)
    {u₀ y : W} {d : ℕ} (hdy : H.dist u₀ y = d + 1) :
    ∃ w : W, H.Adj y w ∧ H.dist u₀ w = d := by
  obtain ⟨p, hp_len⟩ := hH.exists_walk_length_eq_dist y u₀
  cases p with
  | nil =>
    rw [SimpleGraph.dist_comm] at hdy
    simp only [SimpleGraph.Walk.length_nil] at hp_len
    omega
  | cons hyw q =>
    rename_i w
    have htri : H.dist u₀ y ≤ 1 + H.dist u₀ w := by
      have ht := hH.dist_triangle (u := u₀) (v := w) (w := y)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hyw.symm] at ht
      omega
    have hle : H.dist u₀ w ≤ d := by
      have hq := SimpleGraph.dist_le q
      rw [SimpleGraph.dist_comm]
      simp only [SimpleGraph.Walk.length_cons] at hp_len
      rw [SimpleGraph.dist_comm] at hdy
      omega
    exact ⟨w, hyw, by omega⟩

private theorem dist_image_eq_range {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hH : H.Connected) (u₀ : W) :
    Finset.univ.image (fun y : W ↦ H.dist u₀ y) =
      Finset.range (Finset.univ.image fun y : W ↦ H.dist u₀ y).card :=
  range_card_of_downward_closed fun _ hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨z, _, hdz⟩
    obtain ⟨w, _, hw⟩ := exists_adj_dist_pred H hH hdz
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩

private theorem two_mul_sum_dist_le_and_eq {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hH : H.Connected) (u₀ : W) {k : ℕ} (hk : Fintype.card W = k) :
    2 * (∑ y : W, H.dist u₀ y) ≤ k * (k - 1) ∧
      (2 * (∑ y : W, H.dist u₀ y) = k * (k - 1) →
        (Finset.univ.image fun y : W ↦ H.dist u₀ y).card = k) := by
  classical
  let D := Finset.univ.image fun y : W ↦ H.dist u₀ y
  have h0 : 0 ∈ D := Finset.mem_image.mpr ⟨u₀, Finset.mem_univ u₀, H.dist_self⟩
  have hD_eq : D = Finset.range D.card := dist_image_eq_range H hH u₀
  let r := D.card
  have hr_pos : 1 ≤ r := Finset.card_pos.mpr ⟨0, h0⟩
  have hr_le : r ≤ k := by
    rw [← hk, ← Finset.card_univ]
    exact Finset.card_image_le
  have hex : ∀ i : Fin r, ∃ y : W, H.dist u₀ y = i.val := by
    intro i
    have hi : i.val ∈ D := by rw [hD_eq, Finset.mem_range]; exact i.isLt
    exact let ⟨y, _, hy⟩ := Finset.mem_image.mp hi; ⟨y, hy⟩
  let g : Fin r → W := fun i ↦ (hex i).choose
  have hg_val : ∀ i : Fin r, H.dist u₀ (g i) = i.val := fun i ↦ (hex i).choose_spec
  have hg_inj : Function.Injective g := fun i j h ↦ by
    have := congrArg (H.dist u₀) h
    rw [hg_val i, hg_val j] at this
    exact Fin.ext this
  let S := Finset.univ.image g
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_fin]
  have hS_sum : 2 * (∑ y ∈ S, H.dist u₀ y) = r * (r - 1) := by
    have h1 : (∑ y ∈ S, H.dist u₀ y) = ∑ i : Fin r, i.val := by
      rw [Finset.sum_image (f := H.dist u₀) (fun a _ b _ h ↦ hg_inj h)]
      exact Finset.sum_congr rfl fun i _ ↦ hg_val i
    rw [h1]
    have h2 : ∀ m : ℕ, 2 * (∑ i : Fin m, i.val) = m * (m - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ t ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        cases t with
        | zero => simp
        | succ s =>
          have ha : s + 1 - 1 = s := rfl
          have hb : s + 1 + 1 - 1 = s + 1 := rfl
          rw [ha] at ih
          rw [hb]
          linarith
    exact h2 r
  have hrest_sum : ∑ y ∈ Finset.univ \ S, H.dist u₀ y ≤ (k - r) * (r - 1) := by
    have hpt : ∀ y ∈ Finset.univ \ S, H.dist u₀ y ≤ r - 1 := by
      intro y _
      have hy : H.dist u₀ y ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ y)
      rw [hD_eq, Finset.mem_range] at hy
      omega
    have hle := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, hk, hS_card, smul_eq_mul] at hle
    exact hle
  have hsplit : ∑ y : W, H.dist u₀ y =
      (∑ y ∈ S, H.dist u₀ y) + ∑ y ∈ Finset.univ \ S, H.dist u₀ y := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    exact add_comm _ _
  obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, k = r + d := ⟨k - r, by omega⟩
  have hmain_id : k * (k - 1) = (r * (r - 1) + 2 * ((k - r) * (r - 1))) + d * (d + 1) := by
    have h1 : k - r = d := by omega
    have h2 : r - 1 = t := by omega
    have hk_eq : k = t + 1 + d := by omega
    have hk1 : k - 1 = t + d := by omega
    rw [h1, h2, hk1, hk_eq, ht]
    ring
  have hupper : 2 * (∑ y : W, H.dist u₀ y) ≤ r * (r - 1) + 2 * ((k - r) * (r - 1)) := by
    rw [hsplit, mul_add, hS_sum]
    omega
  refine ⟨by omega, fun heq ↦ ?_⟩
  have hd0 : d * (d + 1) = 0 := by omega
  have hd_zero : d = 0 := by
    by_contra h
    have : 1 ≤ d * (d + 1) := Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.succ_pos d)
    omega
  exact (by rw [hd, hd_zero, add_zero] : r = k)

private theorem iso_pathGraph_of_dist_surj {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) (u₀ : W) {k : ℕ}
    (hk : Fintype.card W = k + 1)
    (hsurj : (Finset.univ.image fun y : W ↦ T.dist u₀ y).card = k + 1) :
    ∃ e : T ≃g SimpleGraph.pathGraph (k + 1), e u₀ = 0 := by
  classical
  let D := Finset.univ.image fun y : W ↦ T.dist u₀ y
  have hD_eq : D = Finset.range (k + 1) := by
    rw [← hsurj]
    exact dist_image_eq_range T hT.connected u₀
  have hlt : ∀ y : W, T.dist u₀ y < k + 1 := fun y ↦ by
    have hy : T.dist u₀ y ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ y)
    rw [hD_eq, Finset.mem_range] at hy
    exact hy
  let f : W → Fin (k + 1) := fun y ↦ ⟨T.dist u₀ y, hlt y⟩
  have hf_surj : Function.Surjective f := fun j ↦ by
    have hj : j.val ∈ D := by rw [hD_eq, Finset.mem_range]; exact j.isLt
    rcases Finset.mem_image.mp hj with ⟨y, _, hy⟩
    exact ⟨y, Fin.ext hy⟩
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, by rw [hk, Fintype.card_fin]⟩
  let eqv := Equiv.ofBijective f hf_bij
  have hstep : ∀ i : ℕ, (hi : i + 1 < k + 1) →
      T.Adj (eqv.symm ⟨i, by omega⟩) (eqv.symm ⟨i + 1, hi⟩) := by
    intro i hi
    let y := eqv.symm ⟨i + 1, hi⟩
    have hy_dist : T.dist u₀ y = i + 1 := congrArg Fin.val (eqv.apply_symm_apply ⟨i + 1, hi⟩)
    obtain ⟨w, hyw, hw_dist⟩ := exists_adj_dist_pred T hT.connected hy_dist
    have hweqv : eqv w = ⟨i, by omega⟩ := Fin.ext hw_dist
    have hweq : w = eqv.symm ⟨i, by omega⟩ := (Equiv.eq_symm_apply eqv).mpr hweqv
    exact hweq ▸ hyw.symm
  have hpath_le : (SimpleGraph.pathGraph (k + 1)).edgeFinset ⊆
      T.edgeFinset.image (Sym2.map eqv) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
      have hadj : T.Adj (eqv.symm a) (eqv.symm b) := by
        rcases he with hab | hba
        · have h := hstep a.val (by omega)
          have ha : eqv.symm ⟨a.val, by omega⟩ = eqv.symm a := congrArg eqv.symm (Fin.ext rfl)
          have hb : eqv.symm ⟨a.val + 1, by omega⟩ = eqv.symm b :=
            congrArg eqv.symm (Fin.ext hab)
          rwa [ha, hb] at h
        · have h := hstep b.val (by omega)
          have hb : eqv.symm ⟨b.val, by omega⟩ = eqv.symm b := congrArg eqv.symm (Fin.ext rfl)
          have ha : eqv.symm ⟨b.val + 1, by omega⟩ = eqv.symm a :=
            congrArg eqv.symm (Fin.ext hba)
          rw [hb, ha] at h
          exact h.symm
      refine Finset.mem_image.mpr ⟨s(eqv.symm a, eqv.symm b), ?_, by simp⟩
      simpa [SimpleGraph.mem_edgeFinset] using hadj
  have hcard_eq : (T.edgeFinset.image (Sym2.map eqv)).card =
      (SimpleGraph.pathGraph (k + 1)).edgeFinset.card := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective eqv.injective)]
    have h1 := hT.card_edgeFinset
    have h2 := (SimpleGraph.isTree_pathGraph.mpr (by omega : k + 1 ≠ 0)).card_edgeFinset
    rw [hk] at h1
    rw [Fintype.card_fin] at h2
    omega
  have hE_eq :
      (SimpleGraph.pathGraph (k + 1)).edgeFinset = T.edgeFinset.image (Sym2.map eqv) :=
    Finset.eq_of_subset_of_card_le hpath_le (le_of_eq hcard_eq)
  have heqv_adj : ∀ a b : W,
      (SimpleGraph.pathGraph (k + 1)).Adj (eqv a) (eqv b) ↔ T.Adj a b := by
    intro a b
    have := congrArg (fun E : Finset (Sym2 (Fin (k + 1))) ↦ s(eqv a, eqv b) ∈ E) hE_eq
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image] at this
    rw [this]
    constructor
    · rintro ⟨e, he, hmap⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        have hinj : Function.Injective (Sym2.map eqv) := Sym2.map.injective eqv.injective
        have hmap' : Sym2.map eqv s(x, y) = Sym2.map eqv s(a, b) := by simpa using hmap
        have hpair := hinj hmap'
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he
        · exact he.symm
    · intro hab
      refine ⟨s(a, b), ?_, rfl⟩
      simpa [SimpleGraph.mem_edgeFinset] using hab
  refine ⟨{ toEquiv := eqv, map_rel_iff' := fun {a b} ↦ heqv_adj a b }, ?_⟩
  exact Fin.ext T.dist_self

private theorem wienerSum_le_and_path_iff :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (T : SimpleGraph V),
      Fintype.card V = n → T.IsTree →
        wienerSum T ≤ 2 * (n + 1).choose 3 ∧
          (wienerSum T = 2 * (n + 1).choose 3 →
            Nonempty (T ≃g SimpleGraph.pathGraph n)) := by
  intro n
  induction n with
  | zero =>
    intro V _ T hcard hT
    exfalso
    rw [Fintype.card_eq_zero_iff] at hcard
    exact isEmptyElim (hT.nonempty).some
  | succ m ih =>
    intro V _ T hcard hT
    classical
    cases m with
    | zero =>
      obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hcard
      have hW0 : wienerSum T = 0 := by
        unfold wienerSum
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        rw [hv x, hv y, SimpleGraph.dist_self]
      refine ⟨by rw [hW0]; simp, fun _ ↦ ?_⟩
      let eqv : V ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ v
          left_inv := fun x ↦ (hv x).symm
          right_inv := fun j ↦ Fin.ext (by omega) }
      exact ⟨{ toEquiv := eqv, map_rel_iff' := fun {a b} ↦ by rw [hv a, hv b]; simp }⟩
    | succ k =>
      have hSne : (Finset.univ : Finset V).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
      obtain ⟨v, _, hvdeg⟩ := exists_deg_le_one_of_isAcyclic hT.isAcyclic hSne
      have hv_filt : (Finset.univ.filter (T.Adj v)) = T.neighborFinset v := by
        ext x; simp [SimpleGraph.mem_neighborFinset]
      rw [hv_filt] at hvdeg
      have hv1 : T.degree v = 1 := by
        have hpos : 1 ≤ T.degree v := by
          have hne_oth : ∃ w : V, w ≠ v := by
            by_contra h
            push Not at h
            have hc : Fintype.card V ≤ 1 :=
              Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
            omega
          obtain ⟨w, hwv⟩ := hne_oth
          obtain ⟨p⟩ := hT.connected v w
          cases p with
          | nil => exact absurd rfl hwv.symm
          | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset _ _).mpr hadj⟩
        rw [← T.card_neighborFinset_eq_degree] at hpos ⊢
        omega
      obtain ⟨u, hu_nbr⟩ := Finset.card_eq_one.mp hv1
      have hvu : T.Adj v u := (T.mem_neighborFinset v u).mp (hu_nbr ▸ Finset.mem_singleton_self u)
      have huv : u ≠ v := hvu.ne.symm
      let T' := T.induce ({v}ᶜ : Set V)
      have hT' : T'.IsTree := isTree_induce_compl_singleton_of_degree_le_one hT hvdeg (by omega)
      have hcard_er : (Finset.univ.erase v).card = k + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        omega
      let e_fin : ↥(Finset.univ.erase v) ≃ ↥({v}ᶜ : Set V) :=
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard' : Fintype.card ↥({v}ᶜ : Set V) = k + 1 := by
        rw [← Fintype.card_congr e_fin, Fintype.card_coe, hcard_er]
      let u' : ↥({v}ᶜ : Set V) := ⟨u, huv⟩
      have hsum_er : ∀ (g : V → ℕ) (g' : ↥({v}ᶜ : Set V) → ℕ),
          (∀ y (hy : y ≠ v), g y = g' ⟨y, hy⟩) →
            ∑ y ∈ Finset.univ.erase v, g y = ∑ y' : ↥({v}ᶜ : Set V), g' y' := by
        intro g g' hgg
        refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_erase.mp hy).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y' _ ↦ ⟨y'.1, Finset.mem_erase.mpr ⟨y'.2, Finset.mem_univ _⟩, rfl⟩)
          (fun y hy ↦ hgg y (Finset.mem_erase.mp hy).1)
      have hsplit_sum : wienerSum T =
          wienerSum T' + 2 * (k + 1) + 2 * ∑ y' : ↥({v}ᶜ : Set V), T'.dist u' y' := by
        have hrow_v : ∑ y : V, T.dist v y =
            (k + 1) + ∑ y' : ↥({v}ᶜ : Set V), T'.dist u' y' := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.dist_self, zero_add]
          have hsub_sum : ∑ y ∈ Finset.univ.erase v, T.dist v y =
              ∑ y' : ↥({v}ᶜ : Set V), (1 + T'.dist u' y') :=
            hsum_er (T.dist v) (fun y' ↦ 1 + T'.dist u' y') fun y hy ↦
              dist_leaf_eq_one_add hT hu_nbr (by omega) hy
          rw [hsub_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard',
            smul_eq_mul, mul_one]
        have hcol_v : ∑ x : V, T.dist x v =
            (k + 1) + ∑ y' : ↥({v}ᶜ : Set V), T'.dist u' y' := by
          have hc : ∀ x : V, T.dist x v = T.dist v x := fun x ↦ T.dist_comm
          simp_rw [hc]
          exact hrow_v
        have hrest : (∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, T.dist x y) =
            wienerSum T' := by
          have h1 : ∀ x (hx : x ≠ v), (∑ y ∈ Finset.univ.erase v, T.dist x y) =
              ∑ y' : ↥({v}ᶜ : Set V), T'.dist ⟨x, hx⟩ y' := fun x hx ↦
            hsum_er (T.dist x) (fun y' ↦ T'.dist ⟨x, hx⟩ y') fun y hy ↦
              dist_induce_compl_eq hT hvdeg (by omega) hx hy
          exact hsum_er (fun x ↦ ∑ y ∈ Finset.univ.erase v, T.dist x y)
            (fun x' ↦ ∑ y' : ↥({v}ᶜ : Set V), T'.dist x' y') h1
        have hsplit1 : wienerSum T =
            (∑ y : V, T.dist v y) + ∑ x ∈ Finset.univ.erase v, ∑ y : V, T.dist x y := by
          unfold wienerSum
          exact (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
        have hsplit2 : (∑ x ∈ Finset.univ.erase v, ∑ y : V, T.dist x y) =
            (∑ x ∈ Finset.univ.erase v, T.dist x v) +
              ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, T.dist x y := by
          have hrow_x : ∀ x : V,
              (∑ y : V, T.dist x y) = T.dist x v + ∑ y ∈ Finset.univ.erase v, T.dist x y :=
            fun x ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
          simp_rw [hrow_x, Finset.sum_add_distrib]
        have hcol_v' : (∑ x ∈ Finset.univ.erase v, T.dist x v) =
            (k + 1) + ∑ y' : ↥({v}ᶜ : Set V), T'.dist u' y' := by
          rw [← hcol_v, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
            SimpleGraph.dist_self, zero_add]
        rw [hsplit1, hsplit2, hrow_v, hcol_v', hrest]
        ring
      have hrec := (ih T' hcard' hT').1
      have hstar := two_mul_sum_dist_le_and_eq T' hT'.connected u' hcard'
      have hchoose : 2 * (k + 1 + 1 + 1).choose 3 =
          2 * (k + 1 + 1).choose 3 + (2 * (k + 1) + (k + 1) * k) := by
        rw [Nat.choose_succ_succ (k + 1 + 1) 2]
        have hc2 := two_mul_choose_two (k + 2)
        have h1 : k + 2 - 1 = k + 1 := rfl
        rw [h1] at hc2
        linarith
      have hc : (k + 1) * (k + 1 - 1) = (k + 1) * k := rfl
      have hle2 : 2 * ∑ y' : ↥({v}ᶜ : Set V), T'.dist u' y' ≤ (k + 1) * k := hc ▸ hstar.1
      have hupper : wienerSum T ≤ 2 * (k + 1 + 1 + 1).choose 3 := by
        rw [hsplit_sum, hchoose]
        omega
      refine ⟨hupper, fun heq ↦ ?_⟩
      have hEq_dist : 2 * ∑ y' : ↥({v}ᶜ : Set V), T'.dist u' y' = (k + 1) * k := by
        omega
      have hsurj := hstar.2 (hc.symm ▸ hEq_dist)
      obtain ⟨e', he'⟩ := iso_pathGraph_of_dist_surj T' hT' u' hcard' hsurj
      let f_to : V → Fin (k + 2) := fun x ↦ if hx : x = v then 0 else (e' ⟨x, hx⟩).succ
      let f_inv : Fin (k + 2) → V := Fin.cases v fun j ↦ (e'.symm j).1
      let f : V ≃ Fin (k + 2) :=
        { toFun := f_to
          invFun := f_inv
          left_inv := fun x ↦ by
            by_cases hx : x = v
            · subst x; simp [f_to, f_inv]
            · have h1 : f_to x = (e' ⟨x, hx⟩).succ := by simp [f_to, hx]
              rw [h1]
              simp [f_inv]
          right_inv := fun j ↦ by
            refine Fin.cases ?_ ?_ j
            · simp [f_inv, f_to]
            · intro i
              have hne : (e'.symm i).1 ≠ v := (e'.symm i).2
              have h1 : f_inv i.succ = (e'.symm i).1 := by simp [f_inv]
              rw [h1]
              dsimp only [f_to]
              split_ifs with h
              · exact absurd h hne
              · exact congrArg Fin.succ (e'.apply_symm_apply i) }
      have hf_v : f v = 0 := by simp [f, f_to]
      have hf_ne : ∀ z (hz : z ≠ v), f z = (e' ⟨z, hz⟩).succ := fun z hz ↦ by
        simp [f, f_to, hz]
      refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
      intro x y
      by_cases hx : x = v <;> by_cases hy : y = v
      · subst x y; simp
      · subst x
        have hTadj : T.Adj v y ↔ y = u := by
          rw [← T.mem_neighborFinset, hu_nbr, Finset.mem_singleton]
        rw [hf_v, hf_ne y hy, SimpleGraph.pathGraph_adj, Fin.val_zero, Fin.val_succ, hTadj]
        constructor
        · intro hord
          have h0 : e' ⟨y, hy⟩ = e' u' := by
            rw [he']
            exact Fin.ext (by rw [Fin.val_zero]; omega)
          exact congrArg Subtype.val (e'.injective h0)
        · rintro rfl
          left
          change 0 + 1 = (e' u').val + 1
          rw [he', Fin.val_zero]
      · subst y
        have hTadj : T.Adj x v ↔ x = u := by
          rw [T.adj_comm, ← T.mem_neighborFinset, hu_nbr, Finset.mem_singleton]
        rw [hf_ne x hx, hf_v, SimpleGraph.pathGraph_adj, Fin.val_zero, Fin.val_succ, hTadj]
        constructor
        · intro hord
          have h0 : e' ⟨x, hx⟩ = e' u' := by
            rw [he']
            exact Fin.ext (by rw [Fin.val_zero]; omega)
          exact congrArg Subtype.val (e'.injective h0)
        · rintro rfl
          right
          change 0 + 1 = (e' u').val + 1
          rw [he', Fin.val_zero]
      · rw [hf_ne x hx, hf_ne y hy, SimpleGraph.pathGraph_adj, Fin.val_succ, Fin.val_succ]
        have h1 : (e' ⟨x, hx⟩).val + 1 + 1 = (e' ⟨y, hy⟩).val + 1 ∨
            (e' ⟨y, hy⟩).val + 1 + 1 = (e' ⟨x, hx⟩).val + 1 ↔
            (e' ⟨x, hx⟩).val + 1 = (e' ⟨y, hy⟩).val ∨
            (e' ⟨y, hy⟩).val + 1 = (e' ⟨x, hx⟩).val := by omega
        rw [h1, ← SimpleGraph.pathGraph_adj, e'.map_rel_iff]
        rfl

/-- **Entringer–Jackson–Snyder extremal Wiener index theorem for trees.** Let $T$ be a tree on
the vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, with Wiener index
$W(T) = \sum_{\{u, v\}} d(u, v)$, the sum over unordered pairs of distinct vertices of their
path distance in $T$. Then

$$(n - 1)^2 \le W(T) \le \binom{n + 1}{3}.$$

For $n \ge 4$, equality on the left holds if and only if $T$ is isomorphic to a star
$K_{1,n-1}$, and equality on the right if and only if $T$ is isomorphic to the path $P_n$ on
$0, \dots, n - 1$. For $n \le 3$, $T$ is isomorphic both to a star $K_{1,n-1}$ and to $P_n$, and
both bounds are equalities.

Source: R. C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401 (Theorem
2.3, p. 285, with $n - 1$ edges), for the two bounds; M. Knor, R. Škrekovski and A. Tepeh,
*Mathematical aspects of Wiener index*, Ars Mathematica Contemporanea 11 (2016) 327–352,
https://doi.org/10.26493/1855-3974.795.ebf (Section 2, p. 330), which states that among trees on
$n$ vertices the star minimizes and the path maximizes the Wiener index. The sources cited here
do not state the characterization of equality for $n \ge 4$. The sources do not state the case
$n \le 3$. -/
public theorem extremal_wienerIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    (hT : T.IsTree) :
    (n - 1) ^ 2 ≤ wienerIndex T Finset.univ ∧
      wienerIndex T Finset.univ ≤ (n + 1).choose 3 ∧
      (4 ≤ n → (wienerIndex T Finset.univ = (n - 1) ^ 2 ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (4 ≤ n → (wienerIndex T Finset.univ = (n + 1).choose 3 ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (n ≤ 3 → (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        wienerIndex T Finset.univ = (n - 1) ^ 2 ∧
        wienerIndex T Finset.univ = (n + 1).choose 3) := by
  classical
  have hlow := le_wienerIndex_and_star_iff T hT
  have hupp_raw := wienerSum_le_and_path_iff n T (Finset.card_fin n) hT
  have hupp : wienerIndex T Finset.univ ≤ (n + 1).choose 3 := by
    have := hupp_raw.1
    rw [← two_mul_wienerIndex] at this
    omega
  refine ⟨hlow.1, hupp, hlow.2, fun hn4 ↦ ⟨fun heq ↦ ?_, ?_⟩, fun hn3 ↦ ?_⟩
  · refine hupp_raw.2 ?_
    rw [← two_mul_wienerIndex, heq]
  · rintro ⟨e⟩
    rw [wienerIndex_congr e]
    exact (wienerIndex_pathGraph n).1
  · interval_cases n
    · exfalso; exact isEmptyElim (hT.nonempty).some
    · have hiso_s : T ≃g SimpleGraph.starGraph (0 : Fin 1) :=
        { toEquiv := Equiv.refl _, map_rel_iff' := by
            intro a b; fin_cases a; fin_cases b; simp }
      have hiso_p : T ≃g SimpleGraph.pathGraph 1 :=
        { toEquiv := Equiv.refl _, map_rel_iff' := by
            intro a b; fin_cases a; fin_cases b; simp }
      refine ⟨⟨0, ⟨hiso_s⟩⟩, ⟨hiso_p⟩, ?_, ?_⟩
      · rw [wienerIndex_congr hiso_s, wienerIndex_starGraph]
      · rw [wienerIndex_congr hiso_p, (wienerIndex_pathGraph 1).1]
    · have h01 : T.Adj 0 1 := by
        obtain ⟨p⟩ := hT.connected (0 : Fin 2) 1
        cases p with
        | cons h0w q =>
          rename_i w
          clear q
          fin_cases w
          · exact absurd h0w (T.loopless.irrefl 0)
          · exact h0w
      have hiso_s : T ≃g SimpleGraph.starGraph (0 : Fin 2) :=
        { toEquiv := Equiv.refl _, map_rel_iff' := by
            intro a b; fin_cases a <;> fin_cases b <;> simp [h01, h01.symm] }
      have hiso_p : T ≃g SimpleGraph.pathGraph 2 :=
        { toEquiv := Equiv.refl _, map_rel_iff' := by
            intro a b; fin_cases a <;> fin_cases b <;>
              simp [h01, h01.symm, SimpleGraph.pathGraph_adj] }
      refine ⟨⟨0, ⟨hiso_s⟩⟩, ⟨hiso_p⟩, ?_, ?_⟩
      · rw [wienerIndex_congr hiso_s, wienerIndex_starGraph]
      · rw [wienerIndex_congr hiso_p, (wienerIndex_pathGraph 2).1]
    · have hcardE : T.edgeFinset.card = 2 := by
        have := hT.card_edgeFinset
        simp only [Fintype.card_fin] at this
        omega
      have hex_star : ∃ c : Fin 3, Nonempty (T ≃g SimpleGraph.starGraph c) := by
        obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < T.edgeFinset.card)
        have hinter : ∃ c : Fin 3, c ∈ e₁ ∧ c ∈ e₂ := by
          induction e₁ using Sym2.ind with
          | _ a b =>
            induction e₂ using Sym2.ind with
            | _ c d =>
              have hadj1 : T.Adj a b := by
                simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he₁
              have hadj2 : T.Adj c d := by
                simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he₂
              have hab : a ≠ b := hadj1.ne
              have hcd : c ≠ d := hadj2.ne
              by_contra hnone
              push Not at hnone
              fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
        obtain ⟨c, hc1, hc2⟩ := hinter
        have hmem_star : ∀ e ∈ T.edgeFinset, c ∈ e →
            e ∈ (SimpleGraph.starGraph c).edgeFinset := by
          intro e he hce
          induction e using Sym2.ind with
          | _ x y =>
            have hadj : T.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj]
            exact ⟨hadj.ne, by simpa [eq_comm] using hce⟩
        have hT_le : T.edgeFinset ⊆ (SimpleGraph.starGraph c).edgeFinset := by
          have hpair : ({e₁, e₂} : Finset (Sym2 (Fin 3))) = T.edgeFinset := by
            refine Finset.eq_of_subset_of_card_le
              (Finset.insert_subset he₁ (Finset.singleton_subset_iff.mpr he₂)) ?_
            rw [Finset.card_pair hne, hcardE]
          rw [← hpair]
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with he_eq | he_eq
          · exact hmem_star e (he_eq ▸ he₁) (he_eq ▸ hc1)
          · exact hmem_star e (he_eq ▸ he₂) (he_eq ▸ hc2)
        have hcard_star : (SimpleGraph.starGraph c).edgeFinset.card = T.edgeFinset.card := by
          have h1 := (SimpleGraph.isTree_starGraph c).card_edgeFinset
          simp only [Fintype.card_fin] at h1
          omega
        have hE_eq : T.edgeFinset = (SimpleGraph.starGraph c).edgeFinset :=
          Finset.eq_of_subset_of_card_le hT_le (le_of_eq hcard_star)
        refine ⟨c, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩⟩
        intro p q
        have := congrArg (fun E : Finset (Sym2 (Fin 3)) ↦ s(p, q) ∈ E) hE_eq
        simpa [SimpleGraph.mem_edgeFinset] using this.symm
      obtain ⟨c, ⟨hiso_s⟩⟩ := hex_star
      have hstar_iso_path : ∀ c : Fin 3,
          Nonempty (SimpleGraph.starGraph c ≃g SimpleGraph.pathGraph 3) := by
        intro c
        fin_cases c
        · refine ⟨{ toEquiv :=
              { toFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 2
                invFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 2
                left_inv := fun i ↦ by fin_cases i <;> rfl
                right_inv := fun i ↦ by fin_cases i <;> rfl }, map_rel_iff' := ?_ }⟩
          intro a b; fin_cases a <;> fin_cases b <;> decide
        · refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩
          intro a b; fin_cases a <;> fin_cases b <;> decide
        · refine ⟨{ toEquiv :=
              { toFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
                invFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
                left_inv := fun i ↦ by fin_cases i <;> rfl
                right_inv := fun i ↦ by fin_cases i <;> rfl }, map_rel_iff' := ?_ }⟩
          intro a b; fin_cases a <;> fin_cases b <;> decide
      have hW : wienerIndex T Finset.univ = (3 - 1) ^ 2 := by
        rw [wienerIndex_congr hiso_s, wienerIndex_starGraph]
      obtain ⟨hiso_sp⟩ := hstar_iso_path c
      exact ⟨⟨c, ⟨hiso_s⟩⟩, ⟨hiso_s.trans hiso_sp⟩, hW, by rw [hW]; decide⟩

end WantedExt.Chemistry.ChemicalGraphTheory
