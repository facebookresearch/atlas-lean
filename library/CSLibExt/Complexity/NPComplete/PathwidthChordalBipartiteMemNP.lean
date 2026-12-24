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
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.PathwidthBipartiteMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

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
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyFromRaw polySize polyLengthLe)
open Computability (decodeNat encodeNat)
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

open Classical in
private noncomputable def chk (es : List (ℕ × ℕ)) (rs : List Rec) : Bool :=
  es.all fun e₁ => es.all fun e₂ => es.all fun e₃ =>
    orients fun f₁ f₂ f₃ => decide (Tri es rs (o f₁ e₁) (o f₂ e₂) (o f₃ e₃))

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

/-! ### The record check on raw bit strings

Vertex numbers are compared after decoding, so noncanonical payloads are read correctly. In each
loop the first argument is the context and the second the current frame. -/

private def eqN (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

-- The context is `delimit u ++ v`.
private def adjEdge (c e : Bits) : Bool :=
  eqN (firstFrame e) (firstFrame c) && eqN (afterFrame e) (afterFrame c) ||
    eqN (firstFrame e) (afterFrame c) && eqN (afterFrame e) (firstFrame c)

private def adjR (E u v : Bits) : Bool := anyF adjEdge (delimit u ++ v) E

private def memR (v S : Bits) : Bool := anyF eqN v S

-- The context `delimit E ++ (delimit a ++ (delimit b ++ (delimit c ++ d)))` and its fields.
private def quad (E a b c d : Bits) : Bits :=
  delimit E ++ (delimit a ++ (delimit b ++ (delimit c ++ d)))

private def qE (Q : Bits) : Bits := firstFrame Q
private def qa (Q : Bits) : Bits := firstFrame (afterFrame Q)
private def qb (Q : Bits) : Bits := firstFrame (afterFrame (afterFrame Q))
private def qc (Q : Bits) : Bits := firstFrame (afterFrame (afterFrame (afterFrame Q)))
private def qd (Q : Bits) : Bits := afterFrame (afterFrame (afterFrame (afterFrame Q)))

private def allowedR (Q w : Bits) : Bool :=
  eqN w (qa Q) || eqN w (qd Q) ||
    (!eqN w (qb Q) && !eqN w (qc Q) && !adjR (qE Q) (qb Q) w && !adjR (qE Q) (qc Q) w)

-- The context is `delimit S ++ Q`.
private def closeR (c e : Bits) : Bool :=
  (!memR (firstFrame e) (firstFrame c) || !allowedR (afterFrame c) (afterFrame e) ||
      memR (afterFrame e) (firstFrame c)) &&
    (!memR (afterFrame e) (firstFrame c) || !allowedR (afterFrame c) (firstFrame e) ||
      memR (firstFrame e) (firstFrame c))

-- A raw record `((k₁, k₂, k₃, k₄), S)` for the path stored in `Q`.
private def recR (Q r : Bits) : Bool :=
  eqN (firstFrame (firstFrame r)) (qa Q) &&
    eqN (firstFrame (afterFrame (firstFrame r))) (qb Q) &&
    eqN (firstFrame (afterFrame (afterFrame (firstFrame r)))) (qc Q) &&
    eqN (afterFrame (afterFrame (afterFrame (firstFrame r)))) (qd Q) &&
    memR (qa Q) (afterFrame r) && !memR (qd Q) (afterFrame r) &&
    allF closeR (delimit (afterFrame r) ++ Q) (qE Q)

private def p4R (Q : Bits) : Bool :=
  adjR (qE Q) (qa Q) (qb Q) && adjR (qE Q) (qb Q) (qc Q) && adjR (qE Q) (qc Q) (qd Q) &&
    !eqN (qa Q) (qc Q) && !eqN (qb Q) (qd Q) && !eqN (qa Q) (qd Q) &&
    !adjR (qE Q) (qa Q) (qc Q) && !adjR (qE Q) (qb Q) (qd Q) && !adjR (qE Q) (qa Q) (qd Q)

-- The endpoints of a raw edge, reversed when `f` holds.
private def src (f : Bool) (e : Bits) : Bits := if f then afterFrame e else firstFrame e
private def dst (f : Bool) (e : Bits) : Bits := if f then firstFrame e else afterFrame e

-- The context is `delimit e₂ ++ (delimit e₁ ++ (delimit E ++ R))`.
private def triR (f₁ f₂ f₃ : Bool) (c e₃ : Bits) : Bool :=
  let e₂ := firstFrame c
  let e₁ := firstFrame (afterFrame c)
  let E := firstFrame (afterFrame (afterFrame c))
  let R := afterFrame (afterFrame (afterFrame c))
  let Q := quad E (src f₁ e₁) (dst f₁ e₁) (dst f₂ e₂) (dst f₃ e₃)
  !(eqN (dst f₁ e₁) (src f₂ e₂) && eqN (dst f₂ e₂) (src f₃ e₃) && p4R Q) || anyF recR Q R

private def loop₃ (c e₃ : Bits) : Bool := orients fun f₁ f₂ f₃ => triR f₁ f₂ f₃ c e₃

-- The context is `delimit e₁ ++ (delimit E ++ R)`.
private def loop₂ (c e₂ : Bits) : Bool :=
  allF loop₃ (delimit e₂ ++ c) (firstFrame (afterFrame c))

-- The context is `delimit E ++ R`.
private def loop₁ (c e₁ : Bits) : Bool := allF loop₂ (delimit e₁ ++ c) (firstFrame c)

private def chordR (E R : Bits) : Bool := allF loop₁ (delimit E ++ R) E

/-! ### The raw check reads the decoded data -/

section Reading


open Classical in
private theorem nat_of_decode {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

open Classical in
private theorem fields {e : Bits} {p : ℕ × ℕ} (h : bitDecode e = some p) :
    decodeNat (firstFrame e) = p.1 ∧ decodeNat (afterFrame e) = p.2 :=
  ⟨nat_of_decode (decode_pair_fields h).1, nat_of_decode (decode_pair_fields h).2⟩

open Classical in
private theorem src_dst (f : Bool) {e : Bits} {p : ℕ × ℕ} (h : bitDecode e = some p) :
    decodeNat (src f e) = (o f p).1 ∧ decodeNat (dst f e) = (o f p).2 := by
  cases f <;> simp [src, dst, o, (fields h).1, (fields h).2]

open Classical in
private theorem adjR_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es) (u v : Bits) :
    adjR E u v = decide (adj es (decodeNat u) (decodeNat v)) := by
  rw [adjR, anyF_decode (Q := fun p => decide (p = (decodeNat u, decodeNat v) ∨
      p = (decodeNat v, decodeNat u))) hE fun e p he => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp [adjEdge, eqN, (fields he).1, (fields he).2, Prod.ext_iff]]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [List.any_eq_true, decide_eq_true_eq, adj]
  constructor
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

open Classical in
private theorem memR_eq {S : Bits} {ss : List ℕ} (hS : bitDecode S = some ss) (v : Bits) :
    memR v S = decide (decodeNat v ∈ ss) := by
  rw [memR, anyF_decode (Q := fun a => decide (decodeNat v = a)) hS fun b a hb => by
    rw [eqN, nat_of_decode hb]]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp

open Classical in
private theorem quad_fields (E a b c d : Bits) :
    qE (quad E a b c d) = E ∧ qa (quad E a b c d) = a ∧ qb (quad E a b c d) = b ∧
      qc (quad E a b c d) = c ∧ qd (quad E a b c d) = d := by
  simp [quad, qE, qa, qb, qc, qd]

open Classical in
private theorem allowedR_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (a b c d w : Bits) : allowedR (quad E a b c d) w = decide (Allowed es (decodeNat a)
      (decodeNat b) (decodeNat c) (decodeNat d) (decodeNat w)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := quad_fields E a b c d
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [allowedR, h1, h2, h3, h4, h5, adjR_eq hE, eqN, Allowed]
  tauto

open Classical in
private theorem closeR_eq {E S : Bits} {es : List (ℕ × ℕ)} {ss : List ℕ}
    (hE : bitDecode E = some es) (hS : bitDecode S = some ss) (a b c d : Bits) {e : Bits}
    {p : ℕ × ℕ} (he : bitDecode e = some p) :
    closeR (delimit S ++ quad E a b c d) e = decide
      ((p.1 ∈ ss → Allowed es (decodeNat a) (decodeNat b) (decodeNat c) (decodeNat d) p.2 →
          p.2 ∈ ss) ∧
        (p.2 ∈ ss → Allowed es (decodeNat a) (decodeNat b) (decodeNat c) (decodeNat d) p.1 →
          p.1 ∈ ss)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [closeR, firstFrame_delimit, afterFrame_delimit, memR_eq hS, allowedR_eq hE,
    (fields he).1, (fields he).2]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  tauto

open Classical in
private theorem recR_eq {E R' : Bits} {es : List (ℕ × ℕ)} {x : Rec}
    (hE : bitDecode E = some es) (hx : bitDecode R' = some x) (a b c d : Bits) :
    recR (quad E a b c d) R' = decide (x.1 = (decodeNat a, decodeNat b, decodeNat c, decodeNat d) ∧
      Sep es (decodeNat a) (decodeNat b) (decodeNat c) (decodeNat d) x.2) := by
  obtain ⟨⟨k₁, k₂, k₃, k₄⟩, ss⟩ := x
  obtain ⟨hk, hS⟩ := decode_pair_fields hx
  obtain ⟨hk1, hk'⟩ := decode_pair_fields hk
  obtain ⟨hk2, hk''⟩ := decode_pair_fields hk'
  obtain ⟨hk3, hk4⟩ := decode_pair_fields hk''
  obtain ⟨h1, h2, h3, h4, h5⟩ := quad_fields E a b c d
  have hcl := allF_decode (P := closeR) (c := delimit (afterFrame R') ++ quad E a b c d) hE
    fun e p he => closeR_eq hE hS a b c d he
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [recR, h1, h2, h3, h4, h5, hcl, eqN, memR_eq hS, nat_of_decode hk1, nat_of_decode hk2,
    nat_of_decode hk3, nat_of_decode hk4, sep_iff, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Prod.mk.injEq]
  tauto

open Classical in
private theorem p4R_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (a b c d : Bits) : p4R (quad E a b c d) = decide (IsP4 es (decodeNat a) (decodeNat b)
      (decodeNat c) (decodeNat d)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := quad_fields E a b c d
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [p4R, h1, h2, h3, h4, h5, adjR_eq hE, eqN, IsP4, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  tauto

open Classical in
private theorem triR_eq (f₁ f₂ f₃ : Bool) {E R e₁ e₂ e₃ : Bits} {es : List (ℕ × ℕ)}
    {rs : List Rec} {p₁ p₂ p₃ : ℕ × ℕ} (hE : bitDecode E = some es) (hR : bitDecode R = some rs)
    (h₁ : bitDecode e₁ = some p₁) (h₂ : bitDecode e₂ = some p₂) (h₃ : bitDecode e₃ = some p₃) :
    triR f₁ f₂ f₃ (delimit e₂ ++ (delimit e₁ ++ (delimit E ++ R))) e₃ =
      decide (Tri es rs (o f₁ p₁) (o f₂ p₂) (o f₃ p₃)) := by
  classical
  simp only [triR, firstFrame_delimit, afterFrame_delimit]
  rw [p4R_eq hE, anyF_decode (Q := fun x => decide (x.1 = (decodeNat (src f₁ e₁),
      decodeNat (dst f₁ e₁), decodeNat (dst f₂ e₂), decodeNat (dst f₃ e₃)) ∧
      Sep es (decodeNat (src f₁ e₁)) (decodeNat (dst f₁ e₁)) (decodeNat (dst f₂ e₂))
        (decodeNat (dst f₃ e₃)) x.2)) hR fun r x hx => recR_eq hE hx _ _ _ _]
  rw [(src_dst f₁ h₁).1, (src_dst f₁ h₁).2, (src_dst f₂ h₂).2, (src_dst f₃ h₃).2]
  simp only [eqN, (src_dst f₁ h₁).2, (src_dst f₂ h₂).1, (src_dst f₂ h₂).2, (src_dst f₃ h₃).1]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Tri, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true]
  tauto

open Classical in
private theorem chordR_eq {E R : Bits} {es : List (ℕ × ℕ)} {rs : List Rec}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) : chordR E R = chk es rs := by
  unfold chordR chk
  refine allF_decode hE fun e₁ p₁ h₁ => ?_
  unfold loop₁
  simp only [firstFrame_delimit]
  refine allF_decode hE fun e₂ p₂ h₂ => ?_
  unfold loop₂
  simp only [firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hE fun e₃ p₃ h₃ => ?_
  unfold loop₃ orients
  simp only [triR_eq _ _ _ hE hR h₁ h₂ h₃]

end Reading

/-! ### The raw check is polynomial-time -/

section Poly

variable {X Y Z W : Bits → Bits}

private theorem polyAdjR (hX : IsPolyTime X) (hY : IsPolyTime Y) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => adjR (X s) (Y s) (Z s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have he : IsPolyTime fun s => adjEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (a.comp f) (f.comp f)) (polyNatEq (a.comp a) (f.comp a)))
      (combine Bool.and (polyNatEq (a.comp f) (f.comp a)) (polyNatEq (a.comp a) (f.comp f)))
  exact polyAnyF he (polyAppend (hY.comp polyDelimit) hZ) hX

private theorem polyMemR (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => memR (X s) (Y s) :=
  polyAnyF (polyNatEq polyFirstFrame polyAfterFrame) hX hY

private theorem polyQuad (hX : IsPolyTime X) :
    IsPolyTime (fun s => qE (X s)) ∧ IsPolyTime (fun s => qa (X s)) ∧
      IsPolyTime (fun s => qb (X s)) ∧ IsPolyTime (fun s => qc (X s)) ∧
      IsPolyTime (fun s => qd (X s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact ⟨hX.comp f, (hX.comp a).comp f, ((hX.comp a).comp a).comp f,
    (((hX.comp a).comp a).comp a).comp f, (((hX.comp a).comp a).comp a).comp a⟩

private theorem polyAllowed (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => allowedR (X s) (Y s) := by
  obtain ⟨hE, ha, hb, hc, hd⟩ := polyQuad hX
  exact combine Bool.or (combine Bool.or (polyNatEq hY ha) (polyNatEq hY hd))
    (combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (polyNatEq hY hb))
      (polyNotB (polyNatEq hY hc))) (polyNotB (polyAdjR hE hb hY))) (polyNotB (polyAdjR hE hc hY)))

private theorem polyClose : IsPolyTime fun s => closeR (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hS := f.comp f
  have hQ := f.comp a
  have hu := a.comp f
  have hv := a.comp a
  exact combine Bool.and
    (combine Bool.or (combine Bool.or (polyNotB (polyMemR hu hS)) (polyNotB (polyAllowed hQ hv)))
      (polyMemR hv hS))
    (combine Bool.or (combine Bool.or (polyNotB (polyMemR hv hS)) (polyNotB (polyAllowed hQ hu)))
      (polyMemR hu hS))

private theorem polyRec : IsPolyTime fun s => recR (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  obtain ⟨hE, ha, hb, hc, hd⟩ := polyQuad f
  have hk := a.comp f
  have hS := a.comp a
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatEq (hk.comp f) ha) (polyNatEq ((hk.comp a).comp f) hb))
    (polyNatEq (((hk.comp a).comp a).comp f) hc)) (polyNatEq (((hk.comp a).comp a).comp a) hd))
    (polyMemR ha hS)) (polyNotB (polyMemR hd hS)))
    (polyAllF polyClose (polyAppend (hS.comp polyDelimit) f) hE)

private theorem polyP4 (hX : IsPolyTime X) : IsPolyTime fun s => p4R (X s) := by
  obtain ⟨hE, ha, hb, hc, hd⟩ := polyQuad hX
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyAdjR hE ha hb) (polyAdjR hE hb hc))
      (polyAdjR hE hc hd)) (polyNotB (polyNatEq ha hc))) (polyNotB (polyNatEq hb hd)))
      (polyNotB (polyNatEq ha hd))) (polyNotB (polyAdjR hE ha hc))) (polyNotB (polyAdjR hE hb hd)))
    (polyNotB (polyAdjR hE ha hd))

private theorem polySrcDst (f : Bool) (hX : IsPolyTime X) :
    IsPolyTime (fun s => src f (X s)) ∧ IsPolyTime (fun s => dst f (X s)) := by
  cases f
  · exact ⟨hX.comp polyFirstFrame, hX.comp polyAfterFrame⟩
  · exact ⟨hX.comp polyAfterFrame, hX.comp polyFirstFrame⟩

private theorem polyTri (f₁ f₂ f₃ : Bool) :
    IsPolyTime fun s => triR f₁ f₂ f₃ (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have he₂ := f.comp f
  have he₁ := (f.comp a).comp f
  have hE := ((f.comp a).comp a).comp f
  have hR := ((f.comp a).comp a).comp a
  obtain ⟨s₁, d₁⟩ := polySrcDst f₁ he₁
  obtain ⟨s₂, d₂⟩ := polySrcDst f₂ he₂
  obtain ⟨s₃, d₃⟩ := polySrcDst f₃ a
  have hQ : IsPolyTime fun s => quad (firstFrame (afterFrame (afterFrame (firstFrame s))))
      (src f₁ (firstFrame (afterFrame (firstFrame s))))
      (dst f₁ (firstFrame (afterFrame (firstFrame s))))
      (dst f₂ (firstFrame (firstFrame s))) (dst f₃ (afterFrame s)) :=
    polyAppend (hE.comp polyDelimit) (polyAppend (s₁.comp polyDelimit)
      (polyAppend (d₁.comp polyDelimit) (polyAppend (d₂.comp polyDelimit) d₃)))
  exact combine Bool.or (polyNotB (combine Bool.and (combine Bool.and (polyNatEq d₁ s₂)
    (polyNatEq d₂ s₃)) (polyP4 hQ))) (polyAnyF polyRec hQ hR)

private theorem polyChord (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => chordR (X s) (Y s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h₃ : IsPolyTime fun s => loop₃ (firstFrame s) (afterFrame s) := by
    unfold loop₃ orients
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact combine Bool.and (combine Bool.and (combine Bool.and (polyTri false false false)
      (polyTri false false true)) (combine Bool.and (polyTri false true false)
      (polyTri false true true))) (combine Bool.and (combine Bool.and (polyTri true false false)
      (polyTri true false true)) (combine Bool.and (polyTri true true false)
      (polyTri true true true)))
  have h₂ : IsPolyTime fun s => loop₂ (firstFrame s) (afterFrame s) :=
    polyAllF h₃ (polyAppend (a.comp polyDelimit) f) ((f.comp a).comp f)
  have h₁ : IsPolyTime fun s => loop₁ (firstFrame s) (afterFrame s) :=
    polyAllF h₂ (polyAppend (a.comp polyDelimit) f) (f.comp f)
  exact polyAllF h₁ (polyAppend (hX.comp polyDelimit) hY) hX

end Poly

/-! ### The verifier and membership -/

-- A certificate `delimit w ++ R`: a certificate `w` of the bipartite verifier `V` within its
-- bound `p`, and the records `R`.
private def verify (p : Polynomial ℕ) (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  decide ((firstFrame q.2).length ≤ (List.replicate (p.eval q.1.length) false).length) &&
    V (q.1, firstFrame q.2) && (bitDecode (α := List Rec) (afterFrame q.2)).isSome &&
    chordR (firstFrame (afterFrame q.1)) (afterFrame q.2)

private theorem polyVerify (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hV : IsPolyTime V) :
    IsPolyTime (verify p V) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have hn := polyDecodable_nat
  have hrec : PolyDecodable Rec :=
    polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn)))
      (polyDecodable_list hn)
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    ((polyPair (x.comp (polySize p)) (w.comp f)).comp polyLengthLe)
    ((polyPair x (w.comp f)).comp hV)) (polyDecodable_list hrec _ (w.comp a)))
    (polyChord ((x.comp a).comp f) (w.comp a))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private noncomputable def bound (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * p + 1 + Polynomial.C 800 * (Polynomial.X + 1) ^ 6

private theorem cert_size {L n m : ℕ} {rs : List Rec} {w : Bits} (p : Polynomial ℕ)
    (hw : w.length ≤ p.eval L) (hm : m ≤ L) (hn : n.size ≤ L + 1)
    (hlen : rs.length ≤ (2 * m) ^ 4)
    (hb : ∀ r ∈ rs, (r.1.1 < n ∧ r.1.2.1 < n ∧ r.1.2.2.1 < n ∧ r.1.2.2.2 < n) ∧
      r.2.length ≤ 2 * m + 1 ∧ ∀ v ∈ r.2, v < n) :
    (delimit w ++ bitEncode rs).length ≤ (bound p).eval L := by
  have hs : ∀ v, v < n → (bitEncode v).length ≤ L + 1 := fun v hv => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hv.le).trans hn
  have hrec : ∀ r ∈ rs, (bitEncode r).length ≤ 24 * (L + 1) ^ 2 := by
    intro r hr
    obtain ⟨⟨h1, h2, h3, h4⟩, hl, hv⟩ := hb r hr
    have hS := MinimumEquivalentDigraph.length_encode_list_le r.2 (L + 1) fun v h' => hs v (hv v h')
    change (delimit (delimit (bitEncode r.1.1) ++ (delimit (bitEncode r.1.2.1) ++
      (delimit (bitEncode r.1.2.2.1) ++ bitEncode r.1.2.2.2))) ++ bitEncode r.2).length ≤ _
    simp only [List.length_append, length_delimit]
    have := hs _ h1
    have := hs _ h2
    have := hs _ h3
    have := hs _ h4
    have : r.2.length * (2 * (L + 1) + 1) ≤ (2 * L + 1) * (2 * (L + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hR := MinimumEquivalentDigraph.length_encode_list_le rs _ hrec
  have h4 : rs.length ≤ 16 * (L + 1) ^ 4 := hlen.trans (by
    have : 2 * m ≤ 2 * (L + 1) := by omega
    calc (2 * m) ^ 4 ≤ (2 * (L + 1)) ^ 4 := Nat.pow_le_pow_left this 4
      _ = 16 * (L + 1) ^ 4 := by ring)
  have h5 : rs.length * (2 * (24 * (L + 1) ^ 2) + 1) ≤ 16 * (L + 1) ^ 4 * (49 * (L + 1) ^ 2) :=
    Nat.mul_le_mul h4 (by nlinarith [Nat.one_le_pow 2 (L + 1) (by omega)])
  simp only [List.length_append, length_delimit, bound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  nlinarith [Nat.zero_le ((L + 1) ^ 6)]

/-- **PATHWIDTH OF CHORDAL BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem pathwidthChordalBipartite_mem_NP :
    pathwidthChordalBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hV, hspec⟩ := PathwidthBipartite.pathwidthBipartite_mem_NP
  refine ⟨bound p, verify p V, polyVerify p hV, fun x => ?_⟩
  cases hx : bitDecode (α := PathwidthChordalGraphsInstance) x with
  | none =>
    simp only [pathwidthChordalBipartiteDec, hx, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    intro w _ hv
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate] at hv
    have := (hspec x).mpr ⟨_, hv.1.1.1, hv.1.1.2⟩
    simp [PathwidthBipartite.pathwidthBipartiteDec, hx] at this
  | some i =>
    obtain ⟨n, es, K⟩ := i
    obtain ⟨hn, hx'⟩ := decode_pair_fields hx
    obtain ⟨hE, -⟩ := decode_pair_fields hx'
    have hdec : pathwidthChordalBipartiteDec x = true ↔
        WellFormed (n, es, K) ∧ PathwidthChordalGraphsFeasible (n, es, K) := by
      simp [pathwidthChordalBipartiteDec, hx]
    rw [hdec]
    unfold WellFormed
    have hbip : PathwidthBipartite.pathwidthBipartiteDec x = true ↔
        PathwidthBipartite.WellFormed (n, es, K) ∧ PathwidthChordalGraphsFeasible (n, es, K) := by
      simp [PathwidthBipartite.pathwidthBipartiteDec, hx]
    constructor
    · rintro ⟨⟨hs, hb, hno, hK0⟩, hf⟩
      obtain ⟨w₁, hw₁, hv₁⟩ := (hspec x).mp (hbip.mpr ⟨⟨hs, hb, hK0⟩, hf⟩)
      obtain ⟨rs, hok, hlen, hrb⟩ := chord_complete hs hb hno
      refine ⟨delimit w₁ ++ bitEncode rs, cert_size p hw₁ (decoded_middle_list_length_le hx)
        ?_ hlen hrb, ?_⟩
      · obtain ⟨q, r, rfl, hq, -⟩ := decoded_pair_parts hx
        have hsz := MinimumEquivalentDigraph.size_decodeNat_le q
        rw [Option.some.inj hq] at hsz
        simp only [List.length_append, length_delimit]
        omega
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, List.length_replicate, hw₁,
          decide_true, hv₁, bitDecode_bitEncode, Option.isSome_some,
          chordR_eq hE (bitDecode_bitEncode rs), chk_iff.mpr hok, Bool.and_self]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate] at hv
      obtain ⟨⟨⟨hl, hv₁⟩, hdec⟩, hch⟩ := hv
      obtain ⟨⟨hs, hb, hK0⟩, hf⟩ := hbip.mp ((hspec x).mpr ⟨_, hl, hv₁⟩)
      obtain ⟨rs, hR⟩ := Option.isSome_iff_exists.mp hdec
      rw [chordR_eq hE hR, chk_iff] at hch
      exact ⟨⟨hs, hb, fun k hk => no_long_cycle hs hch k hk, hK0⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite
