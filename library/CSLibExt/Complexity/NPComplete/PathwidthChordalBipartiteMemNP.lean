/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthChordalBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.PathwidthBipartiteMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# PATHWIDTH OF CHORDAL BIPARTITE GRAPHS belongs to NP

Proves `pathwidthChordalBipartite_mem_NP`. A certificate is a pair: a certificate of the
verifier given by `PathwidthBipartite.pathwidthBipartite_mem_NP`, and a list of records
`((a, b, c, d), S)`, one for each induced path `a - b - c - d` of the graph, where `S` is a list
of vertices. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolyTimeKit
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polySize polyLengthLe)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (PathwidthChordalGraphsInstance Graph PathwidthChordalGraphsFeasible)

/-! ### Induced paths and separating sets -/

-- `u` and `v` are joined by an edge of the list, in either direction.
private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- `a - b - c - d` is an induced path.
private def IsP4 (es : List (ℕ × ℕ)) (a b c d : ℕ) : Prop :=
  adj es a b ∧ adj es b c ∧ adj es c d ∧ a ≠ c ∧ b ≠ d ∧ a ≠ d ∧ ¬adj es a c ∧ ¬adj es b d ∧
    ¬adj es a d

-- The vertex `w` is `a`, `d`, or a vertex outside the closed neighborhoods of `b` and `c`.
private def Allowed (es : List (ℕ × ℕ)) (a b c d w : ℕ) : Prop :=
  w = a ∨ w = d ∨ (w ≠ b ∧ w ≠ c ∧ ¬adj es b w ∧ ¬adj es c w)

-- `S` contains `a`, not `d`, and every allowed neighbor of its members.
private def Sep (es : List (ℕ × ℕ)) (a b c d : ℕ) (S : List ℕ) : Prop :=
  a ∈ S ∧ d ∉ S ∧ ∀ u v, adj es u v → u ∈ S → Allowed es a b c d v → v ∈ S

private abbrev Key := ℕ × ℕ × ℕ × ℕ

private abbrev Rec := Key × List ℕ

private def ChordOK (es : List (ℕ × ℕ)) (rs : List Rec) : Prop :=
  ∀ a b c d, IsP4 es a b c d → ∃ r ∈ rs, r.1 = (a, b, c, d) ∧ Sep es a b c d r.2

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

/-! ### A record for every induced path rules out long induced cycles -/

private theorem no_long_cycle {n K : ℕ} {es : List (ℕ × ℕ)} {rs : List Rec} (hs : Simple n es)
    (hc : ChordOK es rs) (k : ℕ) (hk : 6 ≤ k) :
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
  obtain ⟨r, -, hkey, ha, hd, hcl⟩ := hc _ _ _ _ hP4
  have hstep : ∀ j, j < k → adj es (w (j + 1)) (w j) := by
    intro j hj
    rcases Nat.lt_or_ge (j + 1) k with h | h
    · exact (hadj _ _ h hj).mpr (by omega)
    · rw [show j + 1 = k by omega, hwk]
      exact (hadj _ _ (by omega) hj).mpr (by omega)
  have hmem : ∀ t, t ≤ k - 3 → w (k - t) ∈ r.2 := by
    intro t
    induction t with
    | zero => intro; simpa [hwk] using ha
    | succ t ih =>
      intro ht
      have hj : k - (t + 1) + 1 = k - t := by omega
      have hprev := ih (by omega)
      rw [← hj] at hprev
      refine hcl _ _ (hstep _ (by omega)) hprev ?_
      by_cases h3 : k - (t + 1) = 3
      · rw [h3]; exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
        · have := hinj _ _ (by omega) (by omega) h; omega
        · have := hinj _ _ (by omega) (by omega) h; omega
        · have := (hadj 1 _ (by omega) (by omega)).mp h; omega
        · have := (hadj 2 _ (by omega) (by omega)).mp h; omega
  have := hmem (k - 3) le_rfl
  rw [show k - (k - 3) = 3 by omega] at this
  exact hd this

/-! ### Without long induced cycles, the vertices reachable from `a` avoid `d` -/

-- A walk `f 0 = a, f 1, …, f m` through allowed vertices.
private def Chain (es : List (ℕ × ℕ)) (a b c d m : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = a ∧ (∀ i < m, adj es (f i) (f (i + 1))) ∧ ∀ i ≤ m, Allowed es a b c d (f i)

private def Reach (es : List (ℕ × ℕ)) (a b c d v : ℕ) : Prop :=
  ∃ m f, Chain es a b c d m f ∧ f m = v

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

/-! ### The records of a chordal bipartite graph -/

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

private theorem lt_of_mem_ends {n : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es) {v : ℕ}
    (h : v ∈ ends es) : v < n := by
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (hs.2 e he).1
  · exact (hs.2 e he).2.1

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

private theorem chord_complete {n K : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es)
    (hb : (Graph (n, es, K)).IsBipartite)
    (hno : ∀ k, 6 ≤ k → ¬(SimpleGraph.cycleGraph k).IsIndContained (Graph (n, es, K))) :
    ∃ rs : List Rec, ChordOK es rs ∧ rs.length ≤ (2 * es.length) ^ 4 ∧
      ∀ r ∈ rs, (r.1.1 < n ∧ r.1.2.1 < n ∧ r.1.2.2.1 < n ∧ r.1.2.2.2 < n) ∧
        r.2.length ≤ 2 * es.length + 1 ∧ ∀ v ∈ r.2, v < n := by
  classical
  let V := ends es
  let keys : List Key := (V ×ˢ (V ×ˢ (V ×ˢ V))).filter fun q =>
    decide (IsP4 es q.1 q.2.1 q.2.2.1 q.2.2.2)
  let S : Key → List ℕ := fun q =>
    (q.1 :: V).filter fun v => decide (Reach es q.1 q.2.1 q.2.2.1 q.2.2.2 v)
  have hkeys : ∀ q ∈ keys, q.1 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2.1 ∈ V ∧ q.2.2.2 ∈ V := by
    rintro ⟨a, b, c, d⟩ hq
    have := (List.mem_filter.mp hq).1
    simp only [List.mem_product] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  refine ⟨keys.map fun q => (q, S q), ?_, ?_, ?_⟩
  · intro a b c d hp
    have ha := mem_ends_of_adj hp.1
    have hc := mem_ends_of_adj hp.2.2.1
    refine ⟨((a, b, c, d), S (a, b, c, d)), List.mem_map.mpr ⟨(a, b, c, d), ?_, rfl⟩, rfl,
      ?_, ?_, ?_⟩
    · refine List.mem_filter.mpr ⟨?_, decide_eq_true hp⟩
      simp only [List.mem_product]
      exact ⟨ha.1, ha.2, hc.1, hc.2⟩
    · exact List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true (reach_self es a b c d)⟩
    · intro hd
      exact not_reach hs hb hno hp (of_decide_eq_true (List.mem_filter.mp hd).2)
    · intro u v huv hu hv
      refine List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (mem_ends_of_adj huv).2,
        decide_eq_true (reach_step (of_decide_eq_true (List.mem_filter.mp hu).2) huv hv)⟩
  · rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    simp only [List.length_product, V, length_ends]
    ring_nf
    exact le_rfl
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2, h3, h4⟩ := hkeys q hq
    refine ⟨⟨lt_of_mem_ends hs h1, lt_of_mem_ends hs h2, lt_of_mem_ends hs h3,
      lt_of_mem_ends hs h4⟩, ?_, ?_⟩
    · refine (List.length_filter_le _ _).trans ?_
      simp [V, length_ends]
    · intro v hv
      rcases List.mem_cons.mp (List.mem_filter.mp hv).1 with rfl | hv'
      · exact lt_of_mem_ends hs h1
      · exact lt_of_mem_ends hs hv'

/-! ### The record check as a loop over oriented edges -/

-- The edge `e`, reversed when `f` holds.
private def o (f : Bool) (e : ℕ × ℕ) : ℕ × ℕ := if f then (e.2, e.1) else e

private def orients (P : Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun f₁ => [false, true].all fun f₂ => [false, true].all fun f₃ => P f₁ f₂ f₃

private theorem orients_iff {P : Bool → Bool → Bool → Bool} :
    orients P = true ↔ ∀ f₁ f₂ f₃, P f₁ f₂ f₃ = true := by
  simp only [orients, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.forall_bool]

-- The oriented edges `p`, `q`, `r` meet as a path `p.1 - p.2 - q.2 - r.2`, and if that path is
-- induced it has a record.
private def Tri (es : List (ℕ × ℕ)) (rs : List Rec) (p q r : ℕ × ℕ) : Prop :=
  p.2 = q.1 → q.2 = r.1 → IsP4 es p.1 p.2 q.2 r.2 →
    ∃ x ∈ rs, x.1 = (p.1, p.2, q.2, r.2) ∧ Sep es p.1 p.2 q.2 r.2 x.2

private theorem sep_iff {es : List (ℕ × ℕ)} {a b c d : ℕ} {S : List ℕ} :
    Sep es a b c d S ↔ a ∈ S ∧ d ∉ S ∧ ∀ e ∈ es,
      (e.1 ∈ S → Allowed es a b c d e.2 → e.2 ∈ S) ∧
        (e.2 ∈ S → Allowed es a b c d e.1 → e.1 ∈ S) := by
  unfold Sep
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h e he => ⟨h _ _ (Or.inl he),
    h _ _ (Or.inr he)⟩, fun h u v huv => ?_⟩)
  rcases huv with huv | huv
  · exact (h _ huv).1
  · exact (h _ huv).2

-- Use the bounded form of separation so that the record check also computes on examples.
private instance instDecidableAdj (es : List (ℕ × ℕ)) (u v : ℕ) : Decidable (adj es u v) := by
  unfold adj
  infer_instance

private instance instDecidableSep (es : List (ℕ × ℕ)) (a b c d : ℕ) (S : List ℕ) :
    Decidable (Sep es a b c d S) := by
  letI decAllowed (w : ℕ) : Decidable (Allowed es a b c d w) := by unfold Allowed; infer_instance
  exact decidable_of_iff _ sep_iff.symm

private def chk (es : List (ℕ × ℕ)) (rs : List Rec) : Bool :=
  es.all fun e₁ => es.all fun e₂ => es.all fun e₃ =>
    orients fun f₁ f₂ f₃ => @decide (Tri es rs (o f₁ e₁) (o f₂ e₂) (o f₃ e₃))
      (by unfold Tri IsP4; infer_instance)

private theorem adj_iff_orient {es : List (ℕ × ℕ)} {u v : ℕ} :
    adj es u v ↔ ∃ e ∈ es, ∃ f, o f e = (u, v) := by
  constructor
  · rintro (h | h)
    · exact ⟨_, h, false, rfl⟩
    · exact ⟨_, h, true, rfl⟩
  · rintro ⟨e, he, f, hf⟩
    cases f
    · left; simpa [o, ← hf] using he
    · right; simp only [o, ite_true, Prod.mk.injEq] at hf; rw [← hf.1, ← hf.2]; exact he

private theorem chk_iff {es : List (ℕ × ℕ)} {rs : List Rec} : chk es rs = true ↔ ChordOK es rs := by
  simp only [chk, List.all_eq_true, orients_iff, decide_eq_true_eq]
  constructor
  · intro h a b c d hp
    obtain ⟨e₁, h₁, f₁, o₁⟩ := adj_iff_orient.mp hp.1
    obtain ⟨e₂, h₂, f₂, o₂⟩ := adj_iff_orient.mp hp.2.1
    obtain ⟨e₃, h₃, f₃, o₃⟩ := adj_iff_orient.mp hp.2.2.1
    have := h e₁ h₁ e₂ h₂ e₃ h₃ f₁ f₂ f₃
    rw [o₁, o₂, o₃] at this
    exact this rfl rfl hp
  · intro h e₁ _ e₂ _ e₃ _ f₁ f₂ f₃ h₁ h₂ hp
    exact h _ _ _ _ hp

/-! ### Polynomial-time checks on decoded edges and records -/

section

variable {α : Type} [enc : BitstringEncoding α] {E : α → List (ℕ × ℕ)} {R : α → List Rec}
  {a b c d w : α → ℕ}

private theorem adjPoly (he : Reads E) (ha : Reads a) (hb : Reads b) :
    Checks (fun z => adj (E z) (a z) (b z)) :=
  (Checks.edge he ha hb).or (Checks.edge he hb ha)

private theorem allowedPoly (he : Reads E) (ha : Reads a) (hb : Reads b) (hc : Reads c)
    (hd : Reads d) (hw : Reads w) :
    Checks (fun z => Allowed (E z) (a z) (b z) (c z) (d z) (w z)) := by
  apply Checks.or (Checks.eq hw ha)
  apply Checks.or (Checks.eq hw hd)
  apply Checks.and (Checks.eq hw hb).not
  apply Checks.and (Checks.eq hw hc).not
  exact (adjPoly he hb hw).not.and (adjPoly he hc hw).not

private theorem sepPoly {S : α → List ℕ} (he : Reads E) (ha : Reads a) (hb : Reads b)
    (hc : Reads c) (hd : Reads d) (hs : Reads S) :
    Checks (fun z => Sep (E z) (a z) (b z) (c z) (d z) (S z)) := by
  simp only [sep_iff]
  apply Checks.and (Checks.mem ha hs)
  apply Checks.and (Checks.mem hd hs).not
  apply Checks.all he
  have close {u v : α × (ℕ × ℕ) → ℕ} (hu : Reads u) (hv : Reads v) :=
    (Checks.mem hu hs.lift).imp ((allowedPoly he.lift ha.lift hb.lift hc.lift hd.lift hv).imp
      (Checks.mem hv hs.lift))
  exact (close Reads.self.snd.fst Reads.self.snd.snd).and
    (close Reads.self.snd.snd Reads.self.snd.fst)

private theorem triPoly {p q r : α → ℕ × ℕ} (he : Reads E) (hr : Reads R) (hp : Reads p)
    (hq : Reads q) (ht : Reads r) : Checks (fun z => Tri (E z) (R z) (p z) (q z) (r z)) := by
  unfold Tri
  apply Checks.imp (Checks.eq hp.snd hq.fst)
  apply Checks.imp (Checks.eq hq.snd ht.fst)
  apply Checks.imp
  · apply Checks.and (adjPoly he hp.fst hp.snd)
    apply Checks.and (adjPoly he hp.snd hq.snd)
    apply Checks.and (adjPoly he hq.snd ht.snd)
    apply Checks.and (Checks.eq hp.fst hq.snd).not
    apply Checks.and (Checks.eq hp.snd ht.snd).not
    apply Checks.and (Checks.eq hp.fst ht.snd).not
    apply Checks.and (adjPoly he hp.fst hq.snd).not
    exact (adjPoly he hp.snd ht.snd).not.and (adjPoly he hp.fst ht.snd).not
  · apply Checks.any hr
    apply Checks.and
    · simp only [Prod.ext_iff]
      apply Checks.and (Checks.eq Reads.self.snd.fst.fst hp.fst.lift)
      apply Checks.and (Checks.eq Reads.self.snd.fst.snd.fst hp.snd.lift)
      exact (Checks.eq Reads.self.snd.fst.snd.snd.fst hq.snd.lift).and
        (Checks.eq Reads.self.snd.fst.snd.snd.snd ht.snd.lift)
    · exact sepPoly he.lift hp.fst.lift hp.snd.lift hq.snd.lift ht.snd.lift Reads.self.snd.snd

private theorem checksBoth {P : α → Bool → Prop} (h : ∀ f, Checks (fun z => P z f)) :
    Checks (fun z => ∀ f, P z f) := by
  simp only [Bool.forall_bool]
  exact (h false).and (h true)

private theorem readOrient {p : α → ℕ × ℕ} (f : Bool) (hp : Reads p) :
    Reads (fun z => o f (p z)) := by
  cases f
  · exact hp
  · exact hp.snd.pair hp.fst

private theorem chordPoly (he : Reads E) (hr : Reads R) :
    Checks (fun z => ChordOK (E z) (R z)) := by
  simp only [← chk_iff, chk, List.all_eq_true, orients_iff, decide_eq_true_eq]
  apply Checks.all he
  apply Checks.all he.lift
  apply Checks.all he.lift.lift
  apply checksBoth
  intro f₁
  apply checksBoth
  intro f₂
  apply checksBoth
  intro f₃
  exact triPoly he.lift.lift.lift hr.lift.lift.lift (readOrient f₁ Reads.self.fst.fst.snd)
    (readOrient f₂ Reads.self.fst.snd) (readOrient f₃ Reads.self.snd)

end

/-! ### The combined certificate -/

private abbrev Cert := Bits × List Rec

-- The bipartite verifier may depend on the precise input bits. Run it and measure its witness
-- on the same canonical encoding, even if the given instance had a noncanonical encoding.
private def check (p : Polynomial ℕ) (V : Bits × Bits → Bool)
    (i : PathwidthChordalGraphsInstance) (c : Cert) : Prop :=
  c.1.length ≤ p.eval (bitEncode i).length ∧ V (bitEncode i, c.1) = true ∧ ChordOK i.2.1 c.2

private theorem checkPoly (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hV : IsPolyTime V) :
    Checks (fun z : PathwidthChordalGraphsInstance × Cert => check p V z.1 z.2) := by
  have h := Reads.self (α := PathwidthChordalGraphsInstance × Cert)
  obtain ⟨I, hI, hi⟩ := Decodable.canon (α := PathwidthChordalGraphsInstance)
  obtain ⟨W, hW, hw⟩ := h.snd.fst
  have hx := polyFirstFrame.comp hI
  have hm := hW.comp (polyDecodeThen Cslib.Complexity.isPolyTime_id ([] : Bits))
  apply Checks.and
  · refine ⟨_, (polyPair (hx.comp (polySize p)) hm).comp polyLengthLe, ?_⟩
    intro s z hz
    simp only [Function.comp_apply, hi _ _ (decode_pair_fields hz).1, hw hz, Option.elim_some,
      id_eq, List.length_replicate, decide_eq_true_eq]
  apply Checks.and
  · refine ⟨_, (polyPair hx hm).comp hV, ?_⟩
    intro s z hz
    simp only [Function.comp_apply, hi _ _ (decode_pair_fields hz).1, hw hz, Option.elim_some,
      id_eq]
  · exact chordPoly h.fst.snd.fst h.snd.snd

-- Executable interfaces for the record and combined verifier examples.
private def chordR (E R : Bits) : Bool :=
  match bitDecode E, bitDecode R with
  | some es, some rs => chk es rs
  | _, _ => false

private def verify (p : Polynomial ℕ) (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  match bitDecode (α := PathwidthChordalGraphsInstance) q.1, bitDecode (α := Cert) q.2 with
  | some i, some c =>
    letI decChord : Decidable (ChordOK i.2.1 c.2) := decidable_of_iff _ chk_iff
    @decide (check p V i c) (by unfold check; infer_instance)
  | _, _ => false

private noncomputable def bound (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 6 * p + 1 + Polynomial.C 800 * (Polynomial.X + 1) ^ 6

private theorem cert_size {L n m : ℕ} {rs : List Rec} {w : Bits} (p : Polynomial ℕ)
    (hw : w.length ≤ p.eval L) (hm : m ≤ L) (hn : n.size ≤ L + 1)
    (hlen : rs.length ≤ (2 * m) ^ 4)
    (hb : ∀ r ∈ rs, (r.1.1 < n ∧ r.1.2.1 < n ∧ r.1.2.2.1 < n ∧ r.1.2.2.2 < n) ∧
      r.2.length ≤ 2 * m + 1 ∧ ∀ v ∈ r.2, v < n) :
    (bitEncode (w, rs)).length ≤ (bound p).eval L := by
  have hs : ∀ v, v < n → (bitEncode v).length ≤ L + 1 := fun v hv => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hv.le).trans hn
  have hrec : ∀ r ∈ rs, (bitEncode r).length ≤ 24 * (L + 1) ^ 2 := by
    intro r hr
    obtain ⟨⟨h1, h2, h3, h4⟩, hl, hv⟩ := hb r hr
    have hS := length_bitEncode_list_le (l := r.2) fun v h' => hs v (hv v h')
    simp only [length_bitEncode_prod]
    have := hs _ h1
    have := hs _ h2
    have := hs _ h3
    have := hs _ h4
    have : r.2.length * (2 * (L + 1) + 1) ≤ (2 * L + 1) * (2 * (L + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hR := length_bitEncode_list_le hrec
  have h4 : rs.length ≤ 16 * (L + 1) ^ 4 := hlen.trans (by
    have : 2 * m ≤ 2 * (L + 1) := by omega
    calc (2 * m) ^ 4 ≤ (2 * (L + 1)) ^ 4 := Nat.pow_le_pow_left this 4
      _ = 16 * (L + 1) ^ 4 := by ring)
  have h5 : rs.length * (2 * (24 * (L + 1) ^ 2) + 1) ≤ 16 * (L + 1) ^ 4 * (49 * (L + 1) ^ 2) :=
    Nat.mul_le_mul h4 (by nlinarith [Nat.one_le_pow 2 (L + 1) (by omega)])
  simp only [length_bitEncode_prod, length_bitEncode_bits, bound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]
  nlinarith [Nat.zero_le ((L + 1) ^ 6)]

/-- **PATHWIDTH OF CHORDAL BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem pathwidthChordalBipartite_mem_NP :
    pathwidthChordalBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hV, hspec⟩ := PathwidthBipartite.pathwidthBipartite_mem_NP
  -- Bound the canonical input length in terms of the length of the actual input.
  obtain ⟨I, hI, hi⟩ := Decodable.canon (α := PathwidthChordalGraphsInstance)
  obtain ⟨q, hq⟩ := polyLengthBound hI
  refine mem_NP_of_checks (check := check p V)
    (good := fun i => WellFormed i ∧ PathwidthChordalGraphsFeasible i)
    (fun _ hg => hg.comp Decodable.isSome) (fun _ hg => hg.comp Decodable.isSome)
    ((bound p).comp (q.comp (Polynomial.C 3 * Polynomial.X))) (fun x => ?_) (checkPoly p hV) ?_ ?_
  · cases hx : bitDecode (α := PathwidthChordalGraphsInstance) x <;>
      simp [pathwidthChordalBipartiteDec, hx]
  · rintro i ⟨w, rs⟩ ⟨hw, hv, hch⟩
    have hp := (hspec (bitEncode i)).mpr ⟨w, hw, hv⟩
    simp only [PathwidthBipartite.pathwidthBipartiteDec, bitDecode_bitEncode,
      decide_eq_true_eq] at hp
    obtain ⟨⟨hs, hb, hK⟩, hf⟩ := hp
    exact ⟨⟨hs, hb, fun k hk => no_long_cycle hs hch k hk, hK⟩, hf⟩
  · rintro x i hx ⟨⟨hs, hb, hno, hK⟩, hf⟩
    have hp : PathwidthBipartite.pathwidthBipartiteDec (bitEncode i) = true := by
      simp only [PathwidthBipartite.pathwidthBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
      exact ⟨⟨hs, hb, hK⟩, hf⟩
    obtain ⟨w, hw, hv⟩ := (hspec (bitEncode i)).mp hp
    obtain ⟨rs, hok, hlen, hrb⟩ := chord_complete hs hb hno
    refine ⟨(w, rs), ⟨hw, hv, hok⟩, ?_⟩
    have hn : i.1.size ≤ (bitEncode i).length + 1 := by
      rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hc := cert_size p hw (decoded_middle_list_length_le (bitDecode_bitEncode i)) hn hlen hrb
    have hsize := hq x
    rw [hi x i hx, length_bitEncode_bits, length_bitEncode_bits] at hsize
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact hc.trans (TM2Composition.eval_mono _ (by omega))

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite
