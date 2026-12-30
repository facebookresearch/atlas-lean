/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthChordalBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PathwidthBipartiteMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PATHWIDTH OF CHORDAL BIPARTITE GRAPHS belongs to NP

Proves `pathwidthChordalBipartite_mem_NP`. The problem is the conjunction of
`PathwidthBipartite.pathwidthBipartiteDec`, which belongs to NP by
`PathwidthBipartite.pathwidthBipartite_mem_NP`, and `closedDec`: for every induced path
`a - b - c - d` of the edge list, no walk through `a`, `d` and vertices outside the closed
neighborhoods of `b` and `c` leads from `a` to `d`. On a simple edge list whose graph is bipartite,
this condition holds exactly when the graph has no induced cycle of length at least `6`. A
certificate for `closedDec` is a list of records `((a, b, c, d), S)`, where `S` is a list of
vertices; `check` asks that every induced path `a - b - c - d` have a record whose `S` contains
`a`, not `d`, and every allowed neighbor of its members. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (PathwidthChordalGraphsInstance Graph)

/-! ### Induced paths and walks around them -/

-- `u` and `v` are joined by an edge of the list, in either direction.
private abbrev adj (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- Stated separately to keep the instances for `IsP4` and `Allowed` below the size limit.
private instance instDecidableAdj (es : List (ℕ × ℕ)) (u v : ℕ) : Decidable (adj es u v) :=
  inferInstance

-- `a - b - c - d` is an induced path.
private abbrev IsP4 (es : List (ℕ × ℕ)) (a b c d : ℕ) : Prop :=
  adj es a b ∧ adj es b c ∧ adj es c d ∧ a ≠ c ∧ b ≠ d ∧ a ≠ d ∧ ¬adj es a c ∧ ¬adj es b d ∧
    ¬adj es a d

-- The vertex `w` is `a`, `d`, or a vertex outside the closed neighborhoods of `b` and `c`.
private abbrev Allowed (es : List (ℕ × ℕ)) (a b c d w : ℕ) : Prop :=
  w = a ∨ w = d ∨ (w ≠ b ∧ w ≠ c ∧ ¬adj es b w ∧ ¬adj es c w)

-- The simple edge list condition of the instances.
private def Simple (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

private theorem adj_lt {n : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es) {u v : ℕ}
    (h : adj es u v) : u < n ∧ v < n ∧ u ≠ v := by
  rcases h with h | h
  · exact ⟨(hs.2 _ h).1, (hs.2 _ h).2.1, (hs.2 _ h).2.2.1⟩
  · exact ⟨(hs.2 _ h).2.1, (hs.2 _ h).1, fun e => (hs.2 _ h).2.2.1 e.symm⟩

private theorem adj_symm {es : List (ℕ × ℕ)} {u v : ℕ} (h : adj es u v) : adj es v u :=
  h.symm

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ adj es u v :=
  Iff.rfl

-- Adjacency in the cycle graph, read on vertex numbers.
private theorem sub_mod_eq_one {k i j : ℕ} (hi : i < k) (hj : j < k) :
    (k - j + i) % k = 1 ↔ i = j + 1 ∨ (i = 0 ∧ j + 1 = k ∧ 1 < k) := by
  rcases le_or_gt j i with h | h
  · rw [show k - j + i = (i - j) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cycle_adj {k : ℕ} (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔ (i.val = j.val + 1 ∨ j.val = i.val + 1 ∨
      (i.val = 0 ∧ j.val + 1 = k ∧ 1 < k) ∨ (j.val = 0 ∧ i.val + 1 = k ∧ 1 < k)) := by
  rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub, sub_mod_eq_one i.2 j.2,
    sub_mod_eq_one j.2 i.2]
  tauto

-- A walk `f 0 = a, f 1, …, f m` through allowed vertices.
private def Chain (es : List (ℕ × ℕ)) (a b c d m : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = a ∧ (∀ i < m, adj es (f i) (f (i + 1))) ∧ ∀ i ≤ m, Allowed es a b c d (f i)

private def Reach (es : List (ℕ × ℕ)) (a b c d v : ℕ) : Prop :=
  ∃ m f, Chain es a b c d m f ∧ f m = v

private theorem reach_self (es : List (ℕ × ℕ)) (a b c d : ℕ) : Reach es a b c d a :=
  ⟨0, fun _ => a, ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => Or.inl rfl⟩, rfl⟩

private theorem reach_step {es : List (ℕ × ℕ)} {a b c d u v : ℕ} (hu : Reach es a b c d u)
    (h : adj es u v) (hv : Allowed es a b c d v) : Reach es a b c d v := by
  obtain ⟨m, f, ⟨h0, hadj, hall⟩, hfm⟩ := hu
  refine ⟨m + 1, fun t => if t ≤ m then f t else v, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using h0
  · intro i hi
    dsimp only
    rw [ite_eq_left (by omega)]
    by_cases him : i + 1 ≤ m
    · rw [ite_eq_left him]; exact hadj i (by omega)
    · rw [ite_eq_right him, show i = m by omega, hfm]; exact h
  · intro i hi
    dsimp only
    split_ifs
    · exact hall i (by omega)
    · exact hv
  · simp

/-! ### Separated induced paths rule out long induced cycles -/

private theorem no_long_cycle {n K : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es)
    (hc : ∀ a b c d, IsP4 es a b c d → ¬Reach es a b c d d) (k : ℕ) (hk : 6 ≤ k) :
    ¬(SimpleGraph.cycleGraph k).IsIndContained (Graph (n, es, K)) := by
  rintro ⟨φ⟩
  -- The vertex at position `j` of the cycle, with position `k` read as position `0`.
  let w : ℕ → ℕ := fun j => if h : j < k then (φ ⟨j, h⟩ : ℕ) else (φ ⟨0, by omega⟩ : ℕ)
  have hw : ∀ j (h : j < k), w j = φ ⟨j, h⟩ := fun j h => by simp [w, h]
  have hwk : w k = w 0 := by simp [w, show 0 < k by omega]
  have hadj : ∀ i j (hi : i < k) (hj : j < k), adj es (w i) (w j) ↔ (i = j + 1 ∨ j = i + 1 ∨
      (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)) := by
    intro i j hi hj
    have h := cycle_adj (k := k) ⟨i, hi⟩ ⟨j, hj⟩
    rw [← φ.map_adj_iff, graph_adj] at h
    rw [hw i hi, hw j hj]
    constructor
    · intro ha
      have := (h.mp ⟨fun e => (adj_lt hs ha).2.2 (congrArg Fin.val e), ha⟩)
      simp only at this
      omega
    · intro hij
      exact (h.mpr (by simp only; omega)).2
  have hinj : ∀ i j (hi : i < k) (hj : j < k), w i = w j → i = j := by
    intro i j hi hj h
    rw [hw i hi, hw j hj] at h
    have := φ.injective (Fin.ext h)
    simpa using congrArg Fin.val this
  have hP4 : IsP4 es (w 0) (w 1) (w 2) (w 3) := by
    refine ⟨(hadj 0 1 (by omega) (by omega)).mpr (by omega),
      (hadj 1 2 (by omega) (by omega)).mpr (by omega),
      (hadj 2 3 (by omega) (by omega)).mpr (by omega),
      fun h => absurd (hinj 0 2 (by omega) (by omega) h) (by omega),
      fun h => absurd (hinj 1 3 (by omega) (by omega) h) (by omega),
      fun h => absurd (hinj 0 3 (by omega) (by omega) h) (by omega),
      fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := (hadj 0 2 (by omega) (by omega)).mp h; omega
    · have := (hadj 1 3 (by omega) (by omega)).mp h; omega
    · have := (hadj 0 3 (by omega) (by omega)).mp h; omega
  have hstep : ∀ j, j < k → adj es (w (j + 1)) (w j) := by
    intro j hj
    rcases Nat.lt_or_ge (j + 1) k with h | h
    · exact (hadj _ _ h hj).mpr (by omega)
    · rw [show j + 1 = k by omega, hwk]
      exact (hadj _ _ (by omega) hj).mpr (by omega)
  have hmem : ∀ t, t ≤ k - 3 → Reach es (w 0) (w 1) (w 2) (w 3) (w (k - t)) := by
    intro t
    induction t with
    | zero => intro; simpa [hwk] using reach_self es _ _ _ _
    | succ t ih =>
      intro ht
      have hj : k - (t + 1) + 1 = k - t := by omega
      have hprev := ih (by omega)
      rw [← hj] at hprev
      refine reach_step hprev (hstep _ (by omega)) ?_
      by_cases h3 : k - (t + 1) = 3
      · rw [h3]; exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
        · have := hinj _ _ (by omega) (by omega) h; omega
        · have := hinj _ _ (by omega) (by omega) h; omega
        · have := (hadj 1 _ (by omega) (by omega)).mp h; omega
        · have := (hadj 2 _ (by omega) (by omega)).mp h; omega
  have := hmem (k - 3) le_rfl
  rw [show k - (k - 3) = 3 by omega] at this
  exact hc _ _ _ _ hP4 this

/-! ### Without long induced cycles, the vertices reachable from `a` avoid `d` -/

-- Skip the positions `i + 1, …, i + s` of a chain whose positions `i` and `i + s + 1` are equal
-- or adjacent.
private theorem chain_skip {es : List (ℕ × ℕ)} {a b c d m : ℕ} {f : ℕ → ℕ}
    (h : Chain es a b c d m f) {i s : ℕ} (hj : i + s < m)
    (hstep : adj es (f i) (f (i + s + 1))) :
    ∃ g, Chain es a b c d (m - s) g ∧ g (m - s) = f m := by
  obtain ⟨h0, hadj, hall⟩ := h
  refine ⟨fun t => if t ≤ i then f t else f (t + s), ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using h0
  · intro t ht
    dsimp only
    by_cases h1 : t + 1 ≤ i
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        rw [ite_eq_left le_rfl, ite_eq_right h1, show t + 1 + s = t + s + 1 by omega]
        exact hstep
      · rw [ite_eq_right (by omega), ite_eq_right h1, show t + 1 + s = t + s + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht
    dsimp only
    split_ifs
    · exact hall t (by omega)
    · exact hall _ (by omega)
  · dsimp only
    split_ifs with h'
    · omega
    · congr 1
      omega

-- Drop the positions `i + 1, …, i + s` of a chain whose positions `i` and `i + s` are equal.
private theorem chain_drop {es : List (ℕ × ℕ)} {a b c d m : ℕ} {f : ℕ → ℕ}
    (h : Chain es a b c d m f) {i s : ℕ} (hj : i + s ≤ m) (he : f i = f (i + s)) :
    ∃ g, Chain es a b c d (m - s) g ∧ g (m - s) = f m := by
  obtain ⟨h0, hadj, hall⟩ := h
  refine ⟨fun t => if t ≤ i then f t else f (t + s), ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using h0
  · intro t ht
    dsimp only
    by_cases h1 : t + 1 ≤ i
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        rw [ite_eq_left le_rfl, ite_eq_right h1, he, show t + 1 + s = t + s + 1 by omega]
        exact hadj _ (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right h1, show t + 1 + s = t + s + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht
    dsimp only
    split_ifs
    · exact hall t (by omega)
    · exact hall _ (by omega)
  · dsimp only
    split_ifs with h'
    · rw [show m - s = i by omega, he, show i + s = m by omega]
    · congr 1
      omega

-- A shortest chain from `a` to `d`, closed by `c` and `b`, is an induced cycle of length at
-- least `6`.
private theorem not_reach {n K : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es)
    (hb : (Graph (n, es, K)).IsBipartite)
    (hno : ∀ k, 6 ≤ k → ¬(SimpleGraph.cycleGraph k).IsIndContained (Graph (n, es, K)))
    {a b c d : ℕ} (hp : IsP4 es a b c d) : ¬Reach es a b c d d := by
  classical
  intro hr
  obtain ⟨hab, hbc, hcd, hac, hbd, had, nac, nbd, nad⟩ := hp
  have hex : ∃ m f, Chain es a b c d m f ∧ f m = d := hr
  obtain ⟨f, hf, hfm⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm
  have hmin : ∀ m' < m, ¬∃ f, Chain es a b c d m' f ∧ f m' = d := fun m' h =>
    Nat.find_min hex h
  have ⟨h0, hadj, hall⟩ := hf
  have nodup : ∀ i j, i < j → j ≤ m → f i ≠ f j := by
    intro i j hij hj he
    obtain ⟨g, hg, hgm⟩ := chain_drop hf (i := i) (s := j - i) (by omega)
      (by rwa [show i + (j - i) = j by omega])
    exact hmin (m - (j - i)) (by omega) ⟨g, hg, hgm.trans hfm⟩
  have nochord : ∀ i j, i + 1 < j → j ≤ m → ¬adj es (f i) (f j) := by
    intro i j hij hj ha
    obtain ⟨g, hg, hgm⟩ := chain_skip hf (i := i) (s := j - i - 1) (by omega)
      (by rwa [show i + (j - i - 1) + 1 = j by omega])
    exact hmin _ (by omega) ⟨g, hg, hgm.trans hfm⟩
  have hlt : ∀ i ≤ m, f i < n := by
    intro i
    induction i with
    | zero => intro; rw [h0]; exact (adj_lt hs hab).1
    | succ i ih => intro hi; exact (adj_lt hs (hadj i (by omega))).2.1
  -- Colors alternate along edges, so the cycle has even length.
  obtain ⟨C⟩ := hb
  let col : ℕ → ℕ := fun v => if h : v < n then (C ⟨v, h⟩ : ℕ) else 0
  have hcol : ∀ u v, adj es u v → col u + col v = 1 := by
    intro u v h
    obtain ⟨hu, hv, hne⟩ := adj_lt hs h
    have hval := C.valid ((graph_adj (K := K) ⟨u, hu⟩ ⟨v, hv⟩).mpr
      ⟨fun e => hne (congrArg Fin.val e), h⟩)
    have h1 := (C ⟨u, hu⟩).isLt
    have h2 := (C ⟨v, hv⟩).isLt
    have h3 : (C ⟨u, hu⟩ : ℕ) ≠ C ⟨v, hv⟩ := fun e => hval (Fin.ext e)
    simp only [col, hu, hv, dite_true]
    omega
  have hpar : ∀ i ≤ m, col (f i) = (col a + i) % 2 := by
    intro i
    induction i with
    | zero =>
      intro
      have : col a < 2 := by
        simp only [col]
        split_ifs
        · exact Fin.isLt _
        · omega
      rw [h0]; omega
    | succ i ih =>
      intro hi
      have := hcol _ _ (hadj i (by omega))
      have := ih (by omega)
      omega
  have hm0 : m ≠ 0 := fun h => had (by rw [← h0, ← hfm, h])
  have hm1 : m ≠ 1 := fun h => nad (by
    have := hadj 0 (by omega); rwa [h0, show (0 : ℕ) + 1 = m by omega, hfm] at this)
  have hodd : m % 2 = 1 := by
    have e1 := hcol _ _ hab
    have e2 := hcol _ _ hbc
    have e3 := hcol _ _ hcd
    have e4 := hpar m le_rfl
    rw [hfm] at e4
    omega
  -- The cycle `f 0, …, f m, c, b`.
  let gv : ℕ → ℕ := fun i => if i ≤ m then f i else if i = m + 1 then c else b
  have hc : c < n := (adj_lt hs hcd).1
  have hbn : b < n := (adj_lt hs hab).2.1
  have glt : ∀ i, gv i < n := by
    intro i
    simp only [gv]
    split_ifs with h1
    · exact hlt i h1
    · exact hc
    · exact hbn
  have hne_c : ∀ i ≤ m, f i ≠ c := by
    intro i hi
    rcases hall i hi with h | h | ⟨-, h, -⟩
    · rw [h]; exact hac
    · rw [h]; exact fun e => (adj_lt hs hcd).2.2 e.symm
    · exact h
  have hne_b : ∀ i ≤ m, f i ≠ b := by
    intro i hi
    rcases hall i hi with h | h | ⟨h, -⟩
    · rw [h]; exact (adj_lt hs hab).2.2
    · rw [h]; exact fun e => hbd e.symm
    · exact h
  have gv_f : ∀ i ≤ m, gv i = f i := fun i hi => by simp only [gv]; rw [ite_eq_left hi]
  have gv_c : gv (m + 1) = c := by
    simp only [gv]; rw [ite_eq_right (by omega), ite_eq_left trivial]
  have gv_b : gv (m + 2) = b := by
    simp only [gv]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have key : ∀ i j, i ≤ j → j < m + 3 → (adj es (gv i) (gv j) ↔ j = i + 1 ∨
      (i = 0 ∧ j + 1 = m + 3)) := by
    intro i j hij hj
    by_cases hjm : j ≤ m
    · rw [gv_f j hjm, gv_f i (by omega)]
      constructor
      · intro ha
        by_contra hn
        rcases Nat.lt_or_ge (i + 1) j with h | h
        · exact nochord i j h hjm ha
        · have : i = j := by omega
          subst this
          exact (adj_lt hs ha).2.2 rfl
      · intro h
        rcases h with h | h
        · subst h; exact hadj i (by omega)
        · omega
    by_cases hj1 : j = m + 1
    · subst hj1
      rw [gv_c]
      by_cases him : i ≤ m
      · rw [gv_f i him]
        constructor
        · intro ha
          by_contra hn
          have hi : i < m := by omega
          rcases hall i him with h | h | ⟨-, -, -, h⟩
          · rw [h] at ha; exact nac ha
          · exact nodup i m hi le_rfl (h.trans hfm.symm)
          · exact h (adj_symm ha)
        · intro h
          rcases h with h | h
          · rw [show i = m by omega, hfm]; exact adj_symm hcd
          · omega
      · have : i = m + 1 := by omega
        subst this
        rw [gv_c]
        constructor
        · intro ha; exact absurd rfl (adj_lt hs ha).2.2
        · intro h; omega
    · have hj2 : j = m + 2 := by omega
      subst hj2
      rw [gv_b]
      by_cases him : i ≤ m
      · rw [gv_f i him]
        constructor
        · intro ha
          by_contra hn
          have hi : 0 < i := by omega
          rcases hall i him with h | h | ⟨-, -, h, -⟩
          · exact nodup 0 i hi him (h0.trans h.symm)
          · rw [h] at ha; exact nbd (adj_symm ha)
          · exact h (adj_symm ha)
        · intro h
          rcases h with h | h
          · omega
          · rw [h.1, h0]; exact hab
      · by_cases hi1 : i = m + 1
        · subst hi1
          rw [gv_c]
          constructor
          · intro; omega
          · intro; exact adj_symm hbc
        · have : i = m + 2 := by omega
          subst this
          rw [gv_b]
          constructor
          · intro ha; exact absurd rfl (adj_lt hs ha).2.2
          · intro h; omega
  have kadj : ∀ i j, i < m + 3 → j < m + 3 → (adj es (gv i) (gv j) ↔ (i = j + 1 ∨ j = i + 1 ∨
      (i = 0 ∧ j + 1 = m + 3) ∨ (j = 0 ∧ i + 1 = m + 3))) := by
    intro i j hi hj
    rcases le_total i j with h | h
    · rw [key i j h hj]; omega
    · rw [show adj es (gv i) (gv j) ↔ adj es (gv j) (gv i) from ⟨adj_symm, adj_symm⟩,
        key j i h hi]
      omega
  have ginj : ∀ i j, i < m + 3 → j < m + 3 → gv i = gv j → i = j := by
    have hcb : c ≠ b := fun e => (adj_lt hs hbc).2.2 e.symm
    have val : ∀ i, i < m + 3 → (i ≤ m ∧ gv i = f i) ∨ (i = m + 1 ∧ gv i = c) ∨
        (i = m + 2 ∧ gv i = b) := by
      intro i hi
      rcases Nat.lt_or_ge m i with h | h
      · rcases (show i = m + 1 ∨ i = m + 2 by omega) with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, gv_c⟩)
        · exact Or.inr (Or.inr ⟨rfl, gv_b⟩)
      · exact Or.inl ⟨h, gv_f i h⟩
    intro i j hi hj h
    rcases val i hi with ⟨hi', ei⟩ | ⟨hi', ei⟩ | ⟨hi', ei⟩ <;>
      rcases val j hj with ⟨hj', ej⟩ | ⟨hj', ej⟩ | ⟨hj', ej⟩ <;> rw [ei, ej] at h
    · rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (nodup i j h' hj')
      · exact h'
      · exact absurd h.symm (nodup j i h' hi')
    · exact absurd h (hne_c i hi')
    · exact absurd h (hne_b i hi')
    · exact absurd h.symm (hne_c j hj')
    · omega
    · exact absurd h hcb
    · exact absurd h.symm (hne_b j hj')
    · exact absurd h.symm hcb
    · omega
  let emb : SimpleGraph.cycleGraph (m + 3) ↪g Graph (n, es, K) :=
    { toFun := fun i => ⟨gv i, glt i⟩
      inj' := fun i j h => Fin.ext (ginj i j i.2 j.2 (congrArg Fin.val h))
      map_rel_iff' := by
        intro i j
        change (Graph (n, es, K)).Adj ⟨gv i, glt i⟩ ⟨gv j, glt j⟩ ↔ _
        rw [graph_adj, cycle_adj]
        constructor
        · intro h
          have := (kadj i j i.2 j.2).mp h.2
          omega
        · intro h
          have ha := (kadj i j i.2 j.2).mpr (by omega)
          exact ⟨fun e => (adj_lt hs ha).2.2 (congrArg Fin.val e), ha⟩ }
  exact hno (m + 3) (by omega) ⟨emb⟩

/-! ### Certificates for the separation of induced paths -/

-- The endpoints of the edges, with repetitions.
private def ends (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private theorem length_ends (es : List (ℕ × ℕ)) : (ends es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ends] at ih ⊢; omega

private theorem mem_ends_of_adj {es : List (ℕ × ℕ)} {u v : ℕ} (h : adj es u v) :
    u ∈ ends es ∧ v ∈ ends es := by
  rcases h with h | h
  · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
  · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩

-- `S` contains `a`, not `d`, and every allowed neighbor of its members.
private abbrev Sep (es : List (ℕ × ℕ)) (a b c d : ℕ) (S : List ℕ) : Prop :=
  a ∈ S ∧ d ∉ S ∧ ∀ u ∈ S, ∀ v ∈ ends es, adj es u v → Allowed es a b c d v → v ∈ S

private abbrev Rec := (ℕ × ℕ × ℕ × ℕ) × List ℕ

-- Every induced path `a - b - c - d` has a record `((a, b, c, d), S)` with `S` separating.
private def check (z : PathwidthChordalGraphsInstance × List Rec) : Bool :=
  let V := ends z.1.2.1
  V.all fun a => V.all fun b => V.all fun c => V.all fun d => !decide (IsP4 z.1.2.1 a b c d) ||
    z.2.any fun r => decide (r.1 = (a, b, c, d)) && (decide (a ∈ r.2) && (!decide (d ∈ r.2) &&
      r.2.all fun u => V.all fun v => !decide (adj z.1.2.1 u v) ||
        (!decide (Allowed z.1.2.1 a b c d v) || decide (v ∈ r.2))))

private theorem check_iff {n K : ℕ} {es : List (ℕ × ℕ)} {rs : List Rec} :
    check ((n, es, K), rs) = true ↔ ∀ a ∈ ends es, ∀ b ∈ ends es, ∀ c ∈ ends es, ∀ d ∈ ends es,
      IsP4 es a b c d → ∃ r ∈ rs, r.1 = (a, b, c, d) ∧ Sep es a b c d r.2 := by
  simp only [check, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or]

private theorem polyRaw_check : PolyRaw check := by
  unfold check
  simp only [ends, IsP4, Allowed, adj, ne_eq, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

-- For every induced path `a - b - c - d`, no walk through allowed vertices leads from `a` to `d`.
private def Closed (i : PathwidthChordalGraphsInstance) : Prop :=
  ∀ a b c d, IsP4 i.2.1 a b c d → ¬Reach i.2.1 a b c d d

private theorem check_sound {i : PathwidthChordalGraphsInstance} {rs : List Rec}
    (h : check (i, rs) = true) : Closed i := by
  rintro a b c d hp ⟨m, f, ⟨h0, hadj, hall⟩, hfm⟩
  have ha := mem_ends_of_adj hp.1
  have hc := mem_ends_of_adj hp.2.2.1
  obtain ⟨r, -, -, hS, hd, hcl⟩ := check_iff.mp h a ha.1 b ha.2 c hc.1 d hc.2 hp
  have hmem : ∀ j ≤ m, f j ∈ r.2 := by
    intro j
    induction j with
    | zero => intro; rwa [h0]
    | succ j ih =>
      intro hj
      have hs := hadj j (by omega)
      exact hcl _ (ih (by omega)) _ (mem_ends_of_adj hs).2 hs (hall _ hj)
  exact hd (hfm ▸ hmem m le_rfl)

-- For every induced path, the record lists the endpoints of edges that walks through allowed
-- vertices reach from its start.
private theorem check_complete {i : PathwidthChordalGraphsInstance} (h : Closed i) :
    ∃ rs : List Rec, check (i, rs) = true ∧
      (bitEncode rs).length ≤ 272 * ((bitEncode i).length + 1) ^ 6 := by
  classical
  obtain ⟨n, es, K⟩ := i
  let V := ends es
  let keys := (V ×ˢ (V ×ˢ (V ×ˢ V))).filter fun q => decide (IsP4 es q.1 q.2.1 q.2.2.1 q.2.2.2)
  let S : ℕ × ℕ × ℕ × ℕ → List ℕ := fun q =>
    V.filter fun v => decide (Reach es q.1 q.2.1 q.2.2.1 q.2.2.2 v)
  refine ⟨keys.map fun q => (q, S q), check_iff.mpr fun a ha b hb c hc d hd hp => ?_, ?_⟩
  · refine ⟨((a, b, c, d), S (a, b, c, d)), List.mem_map.mpr ⟨(a, b, c, d), ?_, rfl⟩, rfl,
      List.mem_filter.mpr ⟨ha, decide_eq_true (reach_self es a b c d)⟩, fun hd' =>
        h a b c d hp (of_decide_eq_true (List.mem_filter.mp hd').2), fun u hu v hv huv hw =>
          List.mem_filter.mpr ⟨hv, decide_eq_true
            (reach_step (of_decide_eq_true (List.mem_filter.mp hu).2) huv hw)⟩⟩
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hp⟩
    simp only [List.mem_product]
    exact ⟨ha, hb, hc, hd⟩
  set L := (bitEncode ((n, es, K) : PathwidthChordalGraphsInstance)).length with hL
  have hes : (bitEncode es).length ≤ L := by
    simp only [hL, length_bitEncode_prod]
    omega
  have hV : V.length ≤ 2 * L := by
    have := length_le_length_bitEncode es
    have : V.length = 2 * es.length := length_ends es
    omega
  have hv : ∀ v ∈ V, (bitEncode v).length ≤ L := fun v hv => by
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    have := length_bitEncode_le_of_mem he
    rw [length_bitEncode_prod] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> omega
  have hrec : ∀ r ∈ keys.map fun q => (q, S q), (bitEncode r).length ≤ 8 * (L + 1) ^ 2 := by
    intro r hr
    obtain ⟨⟨a, b, c, d⟩, hq, rfl⟩ := List.mem_map.mp hr
    have hq := (List.mem_filter.mp hq).1
    simp only [List.mem_product] at hq
    have := hv _ hq.1
    have := hv _ hq.2.1
    have := hv _ hq.2.2.1
    have := hv _ hq.2.2.2
    have hS := length_bitEncode_list_le (l := S (a, b, c, d)) fun v h' =>
      hv v (List.mem_filter.mp h').1
    have := hS.trans (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hV))
    simp only [length_bitEncode_prod]
    nlinarith
  refine (length_bitEncode_list_le hrec).trans ?_
  have hk : keys.length ≤ (2 * L) ^ 4 := by
    refine (List.length_filter_le _ _).trans ?_
    simp only [List.length_product]
    calc _ = V.length ^ 4 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hV 4
  rw [List.length_map]
  calc _ ≤ (2 * (L + 1)) ^ 4 * (17 * (L + 1) ^ 2) := Nat.mul_le_mul
        (hk.trans (Nat.pow_le_pow_left (by omega) 4))
        (by have := Nat.one_le_pow 2 (L + 1) (by omega); omega)
    _ = 272 * (L + 1) ^ 6 := by ring

/-! ### Membership in NP -/

open Classical in
-- The bit strings that decode to an instance with `Closed`.
private noncomputable def closedDec : DecisionProblem := fun x =>
  match bitDecode (α := PathwidthChordalGraphsInstance) x with
  | some i => decide (Closed i)
  | none => false

private theorem closedDec_mem_NP : closedDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := Closed)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod cn
      (polyCanonical_prod cn cn))) (polyCanonical_list cn)))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod dn dn))) (polyDecodable_list dn)))
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (Polynomial.C 272 * (Polynomial.X + 1) ^ 6)
    (fun i hi => by simpa using check_complete hi)
  unfold closedDec
  cases bitDecode (α := PathwidthChordalGraphsInstance) x <;> simp

/-- **PATHWIDTH OF CHORDAL BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem pathwidthChordalBipartite_mem_NP :
    pathwidthChordalBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  convert Cslib.Complexity.and_mem_NP PathwidthBipartite.pathwidthBipartite_mem_NP
    closedDec_mem_NP using 1
  funext x
  unfold pathwidthChordalBipartiteDec PathwidthBipartite.pathwidthBipartiteDec closedDec
  rcases bitDecode (α := PathwidthChordalGraphsInstance) x with _ | i
  · rfl
  dsimp only
  rw [← Bool.decide_and]
  exact decide_eq_decide.mpr
    ⟨fun ⟨⟨hs, hb, hno, hK⟩, hf⟩ => ⟨⟨⟨hs, hb, hK⟩, hf⟩, fun _ _ _ _ => not_reach hs hb hno⟩,
      fun ⟨⟨⟨hs, hb, hK⟩, hf⟩, hc⟩ => ⟨⟨hs, hb, no_long_cycle hs hc, hK⟩, hf⟩⟩

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite
