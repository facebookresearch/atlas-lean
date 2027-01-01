/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordalDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaxCutIntervalGraphsSatDecPolyManyOneRedMaxCutIntervalGraphs

/-!
# SAT reduces to SIMPLE MAX CUT for strongly chordal graphs

Interval graphs are strongly chordal. In a cycle of an interval graph, take the vertex whose
interval has the leftmost right endpoint. Both of its neighbours on the cycle contain that
endpoint, so they are adjacent: the cycle is not induced if it has length at least `4`. In a
cycle of even length at least `6`, the other neighbour also meets the vertex just beyond the
neighbour whose interval ends first, which gives a chord between positions at distance `3`, an
odd chord.

The reduction from SAT to MAX CUT on interval graphs of
`CSLibExt.Complexity.NPComplete.MaxCutIntervalGraphsSatDecPolyManyOneRedMaxCutIntervalGraphs`
only outputs encodings of instances whose graph is an interval graph. On such an instance the two
problems agree: an interval graph is strongly chordal, and a feasible cut bound is at most the
number of edges. So the same map reduces SAT to SIMPLE MAX CUT for strongly chordal graphs.

The cyclic indexing of closed walks (`hasOddChord_of_mod_adj` and the facts about positions
modulo the length) and the adjacency facts for embedded cycle graphs follow
`CSLibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplitMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordal

open _root_.SimpleGraph
open MaxCut (MaxCutInstance MaxCutFeasible)
open IntervalGraphCompletion (IsIntervalGraph)
open StronglyChordalSplitHamiltonianPath (HasOddChord IsStronglyChordal)
open MetaMathlibExt.BitstringEncoding

/-! ### Interval models -/

/-- In an interval model, distinct vertices are adjacent exactly when each interval starts no
later than the other one ends. -/
private theorem adj_iff_of_model {n : ℕ} {G : SimpleGraph (Fin n)} {l r : Fin n → ℝ}
    (hlr : ∀ v, l v ≤ r v)
    (hG : ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty))
    {u v : Fin n} (huv : u ≠ v) : G.Adj u v ↔ l u ≤ r v ∧ l v ≤ r u := by
  rw [hG u v huv]
  constructor
  · rintro ⟨x, ⟨hux, hxu⟩, hvx, hxv⟩
    exact ⟨hux.trans hxv, hvx.trans hxu⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨max (l u) (l v), ⟨le_max_left _ _, max_le (hlr u) h₂⟩, le_max_right _ _,
      max_le h₁ (hlr v)⟩

/-- Adding `s < k` to `t` modulo `k`. -/
private theorem add_mod_eq_ite_of_lt {t s k : ℕ} (hs : s < k) :
    (t + s) % k = if t % k + s < k then t % k + s else t % k + s - k := by
  have hp : t % k < k := Nat.mod_lt t (by omega)
  rw [Nat.add_mod t s k, Nat.mod_eq_of_lt hs]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (show k ≤ t % k + s by omega),
      Nat.mod_eq_of_lt (show t % k + s - k < k by omega)]

/-! ### No induced cycles of length at least four -/

/-- An interval graph has no induced cycle of length at least `4`. -/
private theorem not_isIndContained_cycleGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIntervalGraph G) : ∀ k, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G := by
  obtain ⟨l, r, hlr, hmodel⟩ := hG
  intro k hk ⟨f⟩
  have hk0 : 0 < k := by omega
  have hadj_succ : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
    intro i hi
    refine f.map_rel_iff.mpr (cycleGraph_adj'.mpr (Or.inr ?_))
    rw [Fin.sub_val_of_le (show (⟨i, by omega⟩ : Fin k) ≤ ⟨i + 1, hi⟩ by simp [Fin.le_def])]
    simp
  have hwrap : G.Adj (f ⟨k - 1, by omega⟩) (f ⟨0, hk0⟩) := by
    refine f.map_rel_iff.mpr (cycleGraph_adj'.mpr (Or.inr ?_))
    rw [Fin.coe_sub_iff_lt.mpr
      (Fin.mk_lt_mk.mpr (by omega) : (⟨0, hk0⟩ : Fin k) < ⟨k - 1, by omega⟩)]
    change k + 0 - (k - 1) = 1
    omega
  have hnot_adj : ∀ a b : ℕ, (ha : a < k) → (hb : b < k) → a + 2 ≤ b → b + 2 ≤ a + k →
      ¬ G.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
    intro a b ha hb h1 h2
    rw [f.map_rel_iff, cycleGraph_adj']
    rintro (h | h)
    · rw [Fin.coe_sub_iff_lt.mpr
          (show (⟨a, ha⟩ : Fin k) < ⟨b, hb⟩ by simp [Fin.lt_def]; omega)] at h
      simp at h; omega
    · rw [Fin.sub_val_of_le
          (show (⟨a, ha⟩ : Fin k) ≤ ⟨b, hb⟩ by simp [Fin.le_def]; omega)] at h
      simp at h; omega
  -- The cycle as a sequence indexed by all natural numbers.
  let g : ℕ → Fin n := fun t => f ⟨t % k, Nat.mod_lt _ hk0⟩
  have hg : ∀ t i (hi : i < k), t % k = i → g t = f ⟨i, hi⟩ := by
    intro t i hi h
    have h' : (⟨t % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨i, hi⟩ := Fin.ext h
    exact congrArg (⇑f) h'
  have hg_adj : ∀ t, G.Adj (g t) (g (t + 1)) := by
    intro t
    have hp : t % k < k := Nat.mod_lt t hk0
    have h1 := add_mod_eq_ite_of_lt (t := t) (show 1 < k by omega)
    split_ifs at h1 with hlt
    · rw [hg t (t % k) hp rfl, hg (t + 1) (t % k + 1) hlt h1]
      exact hadj_succ _ hlt
    · rw [hg t (k - 1) (by omega) (by omega), hg (t + 1) 0 hk0 (by omega)]
      exact hwrap
  have hnot2 : ∀ t, ¬ G.Adj (g t) (g (t + 2)) := by
    intro t
    have hp : t % k < k := Nat.mod_lt t hk0
    have h2 := add_mod_eq_ite_of_lt (t := t) (show 2 < k by omega)
    split_ifs at h2 with hlt
    · rw [hg t (t % k) hp rfl, hg (t + 2) (t % k + 2) hlt h2]
      exact hnot_adj (t % k) (t % k + 2) hp hlt (by omega) (by omega)
    · rw [hg t (t % k) hp rfl, hg (t + 2) (t % k + 2 - k) (by omega) h2]
      exact fun h => hnot_adj (t % k + 2 - k) (t % k) (by omega) hp (by omega) (by omega) h.symm
  have hper : ∀ t, g (t + k) = g t := fun t =>
    hg (t + k) (t % k) (Nat.mod_lt _ hk0) (Nat.add_mod_right t k)
  -- The vertex whose interval has the leftmost right endpoint.
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (fun i : Fin k => r (f i))
    ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
  have hga : g a.val = f a := hg a.val a.val a.isLt (Nat.mod_eq_of_lt a.isLt)
  have hmin : ∀ t, r (g a.val) ≤ r (g t) := by
    intro t
    rw [hga]
    exact ha ⟨t % k, Nat.mod_lt _ hk0⟩ (Finset.mem_univ _)
  have hP : G.Adj (g (a.val + (k - 1))) (g a.val) := by
    have h := hg_adj (a.val + (k - 1))
    rwa [show a.val + (k - 1) + 1 = a.val + k by omega, hper] at h
  have hN : G.Adj (g a.val) (g (a.val + 1)) := hg_adj a.val
  have hPN : g (a.val + (k - 1) + 2) = g (a.val + 1) := by
    rw [show a.val + (k - 1) + 2 = a.val + 1 + k by omega, hper]
  have hne : g (a.val + (k - 1)) ≠ g (a.val + 1) := by
    intro h
    have h' : (a.val + (k - 1)) % k = (a.val + 1) % k := congrArg Fin.val (f.injective h)
    have e1 := add_mod_eq_ite_of_lt (t := a.val) (show k - 1 < k by omega)
    have e2 := add_mod_eq_ite_of_lt (t := a.val) (show 1 < k by omega)
    rw [Nat.mod_eq_of_lt a.isLt] at e1 e2
    split_ifs at e1 e2 <;> omega
  -- Both neighbours contain the leftmost right endpoint, so they are adjacent.
  have hP' := (adj_iff_of_model hlr hmodel hP.ne).mp hP
  have hN' := (adj_iff_of_model hlr hmodel hN.ne).mp hN
  have hchord : G.Adj (g (a.val + (k - 1))) (g (a.val + 1)) :=
    (adj_iff_of_model hlr hmodel hne).mpr
      ⟨hP'.1.trans (hmin (a.val + 1)), hN'.2.trans (hmin (a.val + (k - 1)))⟩
  exact hnot2 (a.val + (k - 1)) (by rw [hPN]; exact hchord)

/-! ### Odd chords of even cycles -/

/-- A chord between positions of different parity that are not consecutive along the cycle is an
odd chord. -/
private theorem hasOddChord_of_mod_adj {V : Type*} {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (heven : Even c.length) (hlen : 6 ≤ c.length)
    {a b : ℕ} (hpar : a % 2 ≠ b % 2)
    (h1 : b % c.length ≠ (a + 1) % c.length) (h2 : a % c.length ≠ (b + 1) % c.length)
    (hadj : G.Adj (c.getVert (a % c.length)) (c.getVert (b % c.length))) : HasOddChord c := by
  obtain ⟨m, hm⟩ := heven
  set ℓ := c.length
  set d := a % ℓ
  set e := b % ℓ
  have hd_lt : d < ℓ := Nat.mod_lt _ (by omega)
  have he_lt : e < ℓ := Nat.mod_lt _ (by omega)
  have hd_par : d % 2 = a % 2 := by
    have : 2 ∣ ℓ := ⟨m, by omega⟩
    exact Nat.mod_mod_of_dvd a this
  have he_par : e % 2 = b % 2 := by
    have : 2 ∣ ℓ := ⟨m, by omega⟩
    exact Nat.mod_mod_of_dvd b this
  have hde_ne : d ≠ e := fun h => hpar (by omega)
  have h1' : e ≠ (d + 1) % ℓ := by simpa [d, e, Nat.add_mod] using h1
  have h2' : d ≠ (e + 1) % ℓ := by simpa [d, e, Nat.add_mod] using h2
  rcases lt_or_gt_of_ne hde_ne with hlt | hgt
  · refine ⟨d, e, hlt, he_lt, ?_, ?_, ?_, hadj⟩
    · rw [Nat.odd_iff]; omega
    · by_contra hsmall
      have : e = d + 1 := by omega
      apply h1'
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · by_contra hbig
      have : d = 0 ∧ e = ℓ - 1 := by omega
      apply h2'
      rw [this.1, this.2, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
  · refine ⟨e, d, hgt, hd_lt, ?_, ?_, ?_, hadj.symm⟩
    · rw [Nat.odd_iff]; omega
    · by_contra hsmall
      have : d = e + 1 := by omega
      apply h2'
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · by_contra hbig
      have : e = 0 ∧ d = ℓ - 1 := by omega
      apply h1'
      rw [this.1, this.2, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]

/-- In an interval graph, every cycle of even length at least `6` has an odd chord. -/
private theorem hasOddChord_of_isIntervalGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIntervalGraph G) {v : Fin n} (c : G.Walk v v) (hc : c.IsCycle)
    (heven : Even c.length) (hlen : 6 ≤ c.length) : HasOddChord c := by
  obtain ⟨l, r, hlr, hmodel⟩ := hG
  obtain ⟨m, hm⟩ := heven
  set ℓ := c.length
  -- The cycle as a sequence indexed by all natural numbers.
  let w : ℕ → Fin n := fun t => c.getVert (t % ℓ)
  have hw_adj : ∀ t, G.Adj (w t) (w (t + 1)) := by
    intro t
    have hlt : t % ℓ < ℓ := Nat.mod_lt _ (by omega)
    by_cases hlast : t % ℓ + 1 < ℓ
    · have hmod : (t + 1) % ℓ = t % ℓ + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < ℓ by omega), Nat.mod_eq_of_lt hlast]
      simp only [w, hmod]
      exact c.adj_getVert_succ hlt
    · have heq : t % ℓ + 1 = ℓ := by omega
      have hmod : (t + 1) % ℓ = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < ℓ by omega), heq, Nat.mod_self]
      have hw1 : w (t + 1) = c.getVert ℓ := by
        simp only [w, hmod, Walk.getVert_zero]
        exact (Walk.getVert_length c).symm
      rw [hw1, ← heq]
      exact c.adj_getVert_succ hlt
  have hw_inj : ∀ a b, a % ℓ ≠ b % ℓ → w a ≠ w b := by
    intro a b hne heq
    have ha : a % ℓ ≤ ℓ - 1 := by have := Nat.mod_lt a (by omega : 0 < ℓ); omega
    have hb : b % ℓ ≤ ℓ - 1 := by have := Nat.mod_lt b (by omega : 0 < ℓ); omega
    exact hne (hc.getVert_injOn' ha hb heq)
  have hmod_ne : ∀ a i j : ℕ, i < ℓ → j < ℓ → i ≠ j → (a + i) % ℓ ≠ (a + j) % ℓ := by
    intro a i j hi hj hij h
    have h1 : (a + i) % ℓ = (a % ℓ + i) % ℓ := by rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
    have h2 : (a + j) % ℓ = (a % ℓ + j) % ℓ := by rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
    rw [h1, h2] at h
    have hlt : a % ℓ < ℓ := Nat.mod_lt _ (by omega)
    have reduce : ∀ x, x < 2 * ℓ → x % ℓ = if x < ℓ then x else x - ℓ := by
      intro x hx
      split_ifs with hlt'
      · exact Nat.mod_eq_of_lt hlt'
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [reduce (a % ℓ + i) (by omega), reduce (a % ℓ + j) (by omega)] at h
    split_ifs at h <;> omega
  have hper : ∀ t, w (t + ℓ) = w t := by
    intro t
    simp only [w, Nat.add_mod_right]
  -- The vertex whose interval has the leftmost right endpoint.
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image (Finset.range ℓ) (fun t => r (w t))
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hmin : ∀ t, r (w a) ≤ r (w t) := by
    intro t
    have hwt : w (t % ℓ) = w t := by simp only [w, Nat.mod_mod]
    exact (ha (t % ℓ) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))).trans_eq
      (congrArg r hwt)
  have hP : G.Adj (w (a + (ℓ - 1))) (w a) := by
    have h := hw_adj (a + (ℓ - 1))
    rwa [show a + (ℓ - 1) + 1 = a + ℓ by omega, hper] at h
  have hN : G.Adj (w a) (w (a + 1)) := hw_adj a
  have hNN : G.Adj (w (a + 1)) (w (a + 2)) := hw_adj (a + 1)
  have hPP : G.Adj (w (a + (ℓ - 2))) (w (a + (ℓ - 1))) := by
    have h := hw_adj (a + (ℓ - 2))
    rwa [show a + (ℓ - 2) + 1 = a + (ℓ - 1) by omega] at h
  rcases le_total (r (w (a + 1))) (r (w (a + (ℓ - 1)))) with hle | hle
  · -- The next vertex ends first: a chord from the previous vertex to the one after the next.
    have hne : w (a + (ℓ - 1)) ≠ w (a + 2) :=
      hw_inj _ _ (hmod_ne a (ℓ - 1) 2 (by omega) (by omega) (by omega))
    have hchord : G.Adj (w (a + (ℓ - 1))) (w (a + 2)) :=
      (adj_iff_of_model hlr hmodel hne).mpr
        ⟨((adj_iff_of_model hlr hmodel hP.ne).mp hP).1.trans (hmin (a + 2)),
          ((adj_iff_of_model hlr hmodel hNN.ne).mp hNN).2.trans hle⟩
    have h1 : (a + 2) % ℓ ≠ (a + (ℓ - 1) + 1) % ℓ := by
      rw [show a + (ℓ - 1) + 1 = a + ℓ by omega, Nat.add_mod_right]
      have h := hmod_ne a 2 0 (by omega) (by omega) (by omega)
      rwa [Nat.add_zero] at h
    have h2 : (a + (ℓ - 1)) % ℓ ≠ (a + 2 + 1) % ℓ := by
      rw [show a + 2 + 1 = a + 3 by omega]
      exact hmod_ne a (ℓ - 1) 3 (by omega) (by omega) (by omega)
    exact hasOddChord_of_mod_adj ⟨m, hm⟩ hlen (by omega) h1 h2 hchord
  · -- The previous vertex ends first: a chord from the next vertex to the one before the
    -- previous.
    have hne : w (a + 1) ≠ w (a + (ℓ - 2)) :=
      hw_inj _ _ (hmod_ne a 1 (ℓ - 2) (by omega) (by omega) (by omega))
    have hchord : G.Adj (w (a + 1)) (w (a + (ℓ - 2))) :=
      (adj_iff_of_model hlr hmodel hne).mpr
        ⟨((adj_iff_of_model hlr hmodel hN.ne).mp hN).2.trans (hmin (a + (ℓ - 2))),
          ((adj_iff_of_model hlr hmodel hPP.ne).mp hPP).1.trans hle⟩
    have h1 : (a + (ℓ - 2)) % ℓ ≠ (a + 1 + 1) % ℓ := by
      rw [show a + 1 + 1 = a + 2 by omega]
      exact hmod_ne a (ℓ - 2) 2 (by omega) (by omega) (by omega)
    have h2 : (a + 1) % ℓ ≠ (a + (ℓ - 2) + 1) % ℓ := by
      rw [show a + (ℓ - 2) + 1 = a + (ℓ - 1) by omega]
      exact hmod_ne a 1 (ℓ - 1) (by omega) (by omega) (by omega)
    exact hasOddChord_of_mod_adj ⟨m, hm⟩ hlen (by omega) h1 h2 hchord

/-- Interval graphs are strongly chordal. -/
private theorem isStronglyChordal_of_isIntervalGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIntervalGraph G) : IsStronglyChordal G :=
  ⟨not_isIndContained_cycleGraph hG, fun _ c hc heven hlen =>
    hasOddChord_of_isIntervalGraph hG c hc heven hlen⟩

/-! ### The reduction -/

/-- A feasible MAXIMUM CUT bound is at most the number of listed edges. -/
private theorem bound_le_of_maxCutFeasible {i : MaxCutInstance} (h : MaxCutFeasible i) :
    i.2.2 ≤ i.2.1.length := by
  obtain ⟨_, -, cut, hsub, hlen, -⟩ := h
  exact hlen.trans hsub.length_le

/-- **SAT reduces to SIMPLE MAX CUT for strongly chordal graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), Table 1; de Figueiredo, de Melo, Sasaki and
Silva (2022); Sucupira, Faria and Klein (2013); Adhikary, Bose, Mukherjee and Roy (2023). -/
public theorem satDec_polyManyOneRed_simpleMaxCutStronglyChordal :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutStronglyChordalDec := by
  obtain ⟨f, hf, hdec, himg⟩ := MaxCutIntervalGraphs.exists_satDec_reduction_isIntervalGraph
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨i, hi, hint⟩ := himg x
  have key : (MaxCutIntervalGraphs.WellFormed i ∧
      MaxCutIntervalGraphs.MaxCutIntervalGraphsFeasible i) ↔
      (WellFormed i ∧ MaxCutFeasible i) := by
    constructor
    · rintro ⟨⟨hw, hI, hK, -⟩, hfeas⟩
      exact ⟨⟨hw, isStronglyChordal_of_isIntervalGraph hI, hK⟩, hfeas⟩
    · rintro ⟨⟨hw, -, hK⟩, hfeas⟩
      exact ⟨⟨hw, hint, hK, bound_le_of_maxCutFeasible hfeas⟩, hfeas⟩
  rw [hdec x, hi]
  apply Bool.eq_iff_iff.mpr
  simp only [MaxCutIntervalGraphs.maxCutIntervalGraphsDec, simpleMaxCutStronglyChordalDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  exact key

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordal
