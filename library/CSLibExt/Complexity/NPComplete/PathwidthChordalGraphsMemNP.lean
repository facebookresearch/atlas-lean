/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  CSLibExt.Complexity.NPComplete.PathwidthChordalGraphsSatDecPolyManyOneRedPathwidthChordalGraphs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.PathwidthBagCertificates
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith

/-!
# PATHWIDTH OF CHORDAL GRAPHS belongs to NP

`pathwidthChordalGraphs_mem_NP`: PATHWIDTH restricted to chordal graphs,
`pathwidthChordalGraphsDec`, belongs to `Cslib.Complexity.NP`.

With a binary vertex count, the graph can have exponentially many isolated vertices, so the
certificate only names vertices that lie on an edge. It holds a colouring for edge-list validity
(as in `PathwidthCocomparabilityGraphsMemNP`), a list of endpoints, records for chordality and
sparse bags for the width bound (`PathwidthBagCertificates`).
-/

-- Chordality is certified as in `HamiltonianCircuitChordalGraphsMemNP`, restricted to the listed
-- endpoints: records `(b, v, ℓ)`, one for each listed vertex `b` and each listed vertex `v` other
-- than `b` and not adjacent to it, with labels `ℓ` equal along edges between such vertices `v`.
-- No two distinct non-adjacent neighbours of `b` may be adjacent to vertices with a common label
-- for `b`; this rules out an induced cycle of length at least `4` through `b`
-- (`chordal_of_labels`), since every vertex of such a cycle lies on an edge. For a chordal graph,
-- the connected components of the graph induced on these vertices give such labels
-- (`not_chordal_of_reachable`).

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs

open SimpleGraph

/-! ### Holes and the vertices far from a vertex -/

section Holes

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices other than `b` that are not adjacent to `b`. -/
private def Far (G : SimpleGraph V) (b : V) : Set V := {v | v ≠ b ∧ ¬G.Adj b v}

/-- Two vertices of the cycle graph on `k ≥ 2` vertices are adjacent exactly when their values
differ by one, or one is `0` and the other `k - 1`. -/
private theorem cycle_adj {k : ℕ} (hk : 2 ≤ k) {u v : Fin k} :
    (cycleGraph k).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = k) ∨ (v.val = 0 ∧ u.val + 1 = k) := by
  have key : ∀ x y : Fin k,
      ((x - y : Fin k) : ℕ) = 1 ↔ x.val = y.val + 1 ∨ (x.val = 0 ∧ y.val + 1 = k) := by
    intro x y
    have hx := x.isLt
    have hy := y.isLt
    rcases le_or_gt y x with h | h
    · rw [Fin.coe_sub_iff_le.2 h]
      have : y.val ≤ x.val := h
      omega
    · rw [Fin.coe_sub_iff_lt.2 h]
      have : x.val < y.val := h
      omega
  rw [cycleGraph_adj', key, key]
  omega

/-- A walk from `x` to `y` in the graph induced on the far vertices of `b`, a neighbour `z` of `x`
and a neighbour `c` of `y` give a walk `g : ℕ → V` from `z` to `c` along `0, …, m` whose inner
vertices are far from `b`. -/
private theorem exists_path_of_walk {b c : V} :
    ∀ {x y : Far G b}, (G.induce (Far G b)).Walk x y → G.Adj y.val c →
      ∀ z, G.Adj z x.val → ∃ (m : ℕ) (g : ℕ → V), g 0 = z ∧ g m = c ∧
        (∀ t < m, G.Adj (g t) (g (t + 1))) ∧ ∀ t, 0 < t → t < m → g t ∈ Far G b := by
  intro x y q
  induction q with
  | nil =>
    rename_i x
    intro hc z hz
    refine ⟨2, fun t => if t = 0 then z else if t = 1 then x.val else c, by simp, by simp,
      fun t ht => ?_, fun t h₀ h₂ => ?_⟩
    · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · simpa using hz
      · simpa using hc
    · obtain rfl : t = 1 := by omega
      simp
  | cons h q ih =>
    rename_i x y w
    intro hc z hz
    obtain ⟨m, g, h₀, hm, hadj, hfar⟩ := ih hc x.val h
    refine ⟨m + 1, fun t => match t with | 0 => z | t + 1 => g t, rfl, hm,
      fun t ht => ?_, fun t ht₀ ht₂ => ?_⟩
    · rcases t with _ | t
      · simpa [h₀] using hz
      · exact hadj t (by omega)
    · rcases t with _ | t
      · omega
      · rcases t with _ | t
        · change g 0 ∈ Far G b
          rw [h₀]
          exact x.prop
        · exact hfar (t + 1) (by omega) (by omega)

/-- A path from `a` to `c` along `g : ℕ → V` over `0, …, m` whose inner vertices are far from
`b`. -/
private def IsFarPath (G : SimpleGraph V) (b a c : V) (m : ℕ) (g : ℕ → V) : Prop :=
  g 0 = a ∧ g m = c ∧ (∀ t < m, G.Adj (g t) (g (t + 1))) ∧
    ∀ t, 0 < t → t < m → g t ∈ Far G b

/-- A chord `g i g j` with `i + 2 ≤ j` shortens a far path. -/
private theorem IsFarPath.shortcut {b a c : V} {m : ℕ} {g : ℕ → V} (hp : IsFarPath G b a c m g)
    {i j : ℕ} (hij : i + 2 ≤ j) (hjm : j ≤ m) (hadj : G.Adj (g i) (g j)) :
    IsFarPath G b a c (m - (j - i - 1)) fun t => if t ≤ i then g t else g (t + (j - i - 1)) := by
  obtain ⟨h₀, hm, hchain, hfar⟩ := hp
  refine ⟨by simpa using h₀, ?_, fun t ht => ?_, fun t ht₀ ht => ?_⟩
  · dsimp only
    split_ifs with h
    · omega
    · rw [show m - (j - i - 1) + (j - i - 1) = m by omega, hm]
  · dsimp only
    split_ifs with h₁ h₂ h₂
    · exact hchain t (by omega)
    · obtain rfl : t = i := by omega
      rw [show t + 1 + (j - t - 1) = j by omega]
      exact hadj
    · omega
    · rw [show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega]
      exact hchain _ (by omega)
  · dsimp only
    split_ifs with h
    · exact hfar t ht₀ (by omega)
    · exact hfar _ (by omega) (by omega)

/-- **A hole through a vertex.** If `a` and `c` are distinct non-adjacent neighbours of `b`,
and some neighbour of `a` and some neighbour of `c` are joined by a walk among the vertices far
from `b`, then `G` has an induced cycle of length at least `4`. -/
private theorem not_chordal_of_reachable {b a c u w : V} (hab : G.Adj a b) (hcb : G.Adj c b)
    (hac : a ≠ c) (hnac : ¬G.Adj a c) (hau : G.Adj a u) (hcw : G.Adj c w) {hu : u ∈ Far G b}
    {hw : w ∈ Far G b} (hr : (G.induce (Far G b)).Reachable ⟨u, hu⟩ ⟨w, hw⟩) :
    ∃ k, 4 ≤ k ∧ (cycleGraph k).IsIndContained G := by
  classical
  obtain ⟨q⟩ := hr
  have hex : ∃ m g, IsFarPath G b a c m g :=
    exists_path_of_walk (c := c) q hcw.symm a hau
  let m := Nat.find hex
  obtain ⟨g, hp⟩ := Nat.find_spec hex
  have hmin : ∀ m' < m, ∀ g', ¬IsFarPath G b a c m' g' := fun m' hm' g' h =>
    Nat.find_min hex hm' ⟨g', h⟩
  obtain ⟨h₀, hm, hchain, hfar⟩ := hp
  -- No chord between path vertices two or more steps apart.
  have nochord : ∀ i j, i + 2 ≤ j → j ≤ m → ¬G.Adj (g i) (g j) := fun i j hij hjm hadj =>
    hmin _ (by omega) _ (IsFarPath.shortcut ⟨h₀, hm, hchain, hfar⟩ hij hjm hadj)
  have hm2 : 2 ≤ m := by
    by_contra h
    rcases (show m = 0 ∨ m = 1 by omega) with h' | h'
    · exact hac (h₀.symm.trans (h' ▸ hm))
    · have := hchain 0 (by omega)
      rw [h₀, show (0 : ℕ) + 1 = m by omega, hm] at this
      exact hnac this
  -- Distinct positions carry distinct vertices.
  have inj : ∀ i j, i < j → j ≤ m → g i ≠ g j := by
    intro i j hij hjm he
    by_cases h1 : j = i + 1
    · subst h1
      exact (hchain i (by omega)).ne he
    by_cases hjm' : j = m
    · subst hjm'
      exact hmin i (by omega) g ⟨h₀, he.trans hm, fun t ht => hchain t (by omega),
        fun t ht₀ ht => hfar t ht₀ (by omega)⟩
    · refine nochord i (j + 1) (by omega) (by omega) ?_
      rw [he]
      exact hchain j (by omega)
  -- Adjacency of `b` to the path.
  have adjb : ∀ t ≤ m, (G.Adj b (g t) ↔ t = 0 ∨ t = m) := by
    intro t ht
    constructor
    · intro h
      by_contra h'
      exact (hfar t (by omega) (by omega)).2 h
    · rintro (rfl | rfl)
      · rw [h₀]; exact hab.symm
      · rw [hm]; exact hcb.symm
  have neb : ∀ t ≤ m, g t ≠ b := by
    intro t ht he
    rcases Nat.eq_zero_or_pos t with rfl | ht₀
    · exact hab.ne (h₀.symm.trans he)
    by_cases htm : t = m
    · subst htm
      exact hcb.ne (hm.symm.trans he)
    · exact (hfar t ht₀ (by omega)).1 he
  let f : Fin (m + 2) → V := fun i => if i.val = 0 then b else g (i.val - 1)
  have finj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp only [f] at he
    split_ifs at he with h₁ h₂ h₂
    · omega
    · exact absurd he.symm (neb _ (by omega))
    · exact absurd he (neb _ (by omega))
    · by_contra hne
      rcases lt_or_gt_of_ne (show i.val - 1 ≠ j.val - 1 by omega) with h | h
      · exact inj _ _ h (by omega) he
      · exact inj _ _ h (by omega) he.symm
  have fadj : ∀ i j : Fin (m + 2), G.Adj (f i) (f j) ↔ (cycleGraph (m + 2)).Adj i j := by
    intro i j
    rw [cycle_adj (by omega)]
    have hi := i.isLt
    have hj := j.isLt
    simp only [f]
    split_ifs with h₁ h₂ h₂
    · simp only [SimpleGraph.irrefl, false_iff]
      omega
    · rw [adjb _ (by omega)]
      omega
    · rw [G.adj_comm, adjb _ (by omega)]
      omega
    · constructor
      · intro h
        by_contra h'
        rcases lt_trichotomy (i.val - 1) (j.val - 1) with hl | he | hl
        · exact nochord _ _ (by omega) (by omega) h
        · rw [he] at h
          exact G.irrefl h
        · exact nochord _ _ (by omega) (by omega) h.symm
      · intro h
        rcases h with h | h | h | h
        · rw [show j.val - 1 = i.val - 1 + 1 by omega]
          exact hchain _ (by omega)
        · rw [show i.val - 1 = j.val - 1 + 1 by omega]
          exact (hchain _ (by omega)).symm
        · omega
        · omega
  exact ⟨m + 2, by omega, ⟨⟨⟨f, finj⟩, fun {i j} => fadj i j⟩⟩⟩

/-- **Labels that rule out holes.** Let `S` contain every vertex with a neighbour. Suppose every
vertex of `S` far from a vertex `b` of `S` carries a label for `b` (`L b v ℓ`), adjacent vertices
carry equal labels for the same `b`, and no two distinct non-adjacent neighbours of `b` are
adjacent to two vertices with a common label for `b`. Then `G` has no induced cycle of length at
least `4`. -/
private theorem chordal_of_labels (S : V → Prop) (hS : ∀ u w, G.Adj u w → S u)
    (L : V → V → ℕ → Prop)
    (cov : ∀ b v, S b → S v → v ∈ Far G b → ∃ ℓ, L b v ℓ)
    (clo : ∀ b u w ℓ ℓ', L b u ℓ → L b w ℓ' → G.Adj u w → ℓ = ℓ')
    (sep : ∀ b u w ℓ a c, L b u ℓ → L b w ℓ → G.Adj a b → G.Adj c b → a ≠ c → ¬G.Adj a c →
      G.Adj a u → G.Adj c w → False) :
    ∀ k, 4 ≤ k → ¬(cycleGraph k).IsIndContained G := by
  rintro k hk ⟨f⟩
  let F : ℕ → V := fun t => f ⟨t % k, Nat.mod_lt _ (by omega)⟩
  have hF : ∀ s t, s < k → t < k → (G.Adj (F s) (F t) ↔ s + 1 = t ∨ t + 1 = s ∨
      (s = 0 ∧ t + 1 = k) ∨ (t = 0 ∧ s + 1 = k)) := by
    intro s t hs ht
    simp only [F, f.map_adj_iff, cycle_adj (by omega : 2 ≤ k), Nat.mod_eq_of_lt hs,
      Nat.mod_eq_of_lt ht]
  have hFi : ∀ s t, s < k → t < k → F s = F t → s = t := by
    intro s t hs ht he
    have := congrArg Fin.val (f.injective he)
    simpa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] using this
  have hSF : ∀ t, t + 1 < k → S (F t) := fun t ht =>
    hS _ _ ((hF t (t + 1) (by omega) ht).2 (Or.inl rfl))
  have far : ∀ t, 2 ≤ t → t + 2 ≤ k → F t ∈ Far G (F 0) := by
    intro t h2 hk2
    refine ⟨fun he => ?_, fun ha => ?_⟩
    · have := hFi t 0 (by omega) (by omega) he
      omega
    · have := (hF 0 t (by omega) (by omega)).1 ha
      omega
  obtain ⟨ℓ, hℓ⟩ := cov _ _ (hSF 0 (by omega)) (hSF 2 (by omega)) (far 2 le_rfl (by omega))
  have run : ∀ t, 2 ≤ t → t + 2 ≤ k → L (F 0) (F t) ℓ := by
    intro t h2
    induction t, h2 using Nat.le_induction with
    | base => exact fun _ => hℓ
    | succ t h2 ih =>
      intro hk2
      obtain ⟨ℓ', hℓ'⟩ := cov _ _ (hSF 0 (by omega)) (hSF (t + 1) (by omega))
        (far (t + 1) (by omega) hk2)
      have := clo _ _ _ _ _ (ih (by omega)) hℓ'
        ((hF t (t + 1) (by omega) (by omega)).2 (Or.inl rfl))
      rwa [this]
  refine sep (F 0) (F 2) (F (k - 2)) ℓ (F 1) (F (k - 1)) (run 2 le_rfl (by omega))
    (run (k - 2) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hF 1 0 (by omega) (by omega)).2 (by omega)
  · exact (hF (k - 1) 0 (by omega) (by omega)).2 (by omega)
  · intro he
    have := hFi 1 (k - 1) (by omega) (by omega) he
    omega
  · intro ha
    have := (hF 1 (k - 1) (by omega) (by omega)).1 ha
    omega
  · exact (hF 1 2 (by omega) (by omega)).2 (by omega)
  · exact (hF (k - 1) (k - 2) (by omega) (by omega)).2 (by omega)

end Holes

/-! ### Labels by components -/

section Labels

variable {n : ℕ} {G : SimpleGraph (Fin n)}

open Classical in
/-- The label of a far vertex `v` of `b`: the index of its connected component in the graph
induced on the far vertices of `b`; `0` for the other vertices. -/
private noncomputable def label (G : SimpleGraph (Fin n)) (b v : Fin n) : ℕ :=
  if h : v ∈ Far G b then
    (Fintype.equivFin (G.induce (Far G b)).ConnectedComponent
      ((G.induce (Far G b)).connectedComponentMk ⟨v, h⟩) : ℕ)
  else 0

private theorem label_eq_iff {b u w : Fin n} (hu : u ∈ Far G b) (hw : w ∈ Far G b) :
    label G b u = label G b w ↔ (G.induce (Far G b)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  classical
  unfold label
  simp only [hu, hw, ↓reduceDIte, Fin.val_inj, Equiv.apply_eq_iff_eq, ConnectedComponent.eq]

private theorem label_lt (b v : Fin n) : label G b v < n := by
  classical
  unfold label
  split_ifs with h
  · refine lt_of_lt_of_le (Fin.isLt _) ?_
    refine (Fintype.card_le_of_surjective _ fun c => c.ind fun x => ⟨x, rfl⟩).trans ?_
    exact (Fintype.card_subtype_le _).trans (by simp)
  · exact lt_of_le_of_lt (Nat.zero_le _) v.isLt

open Classical in
/-- The records `(b, v, ℓ)` of the vertices `v` of `us` far from each vertex `b` of `us`, with
their labels. -/
private noncomputable def records (G : SimpleGraph (Fin n)) (us : List (Fin n)) :
    List (ℕ × ℕ × ℕ) :=
  us.flatMap fun b => (us.filter fun v => v ∈ Far G b).map fun v => (b.val, v.val, label G b v)

private theorem mem_records_of {us : List (Fin n)} {b v : Fin n} (hb : b ∈ us) (hv : v ∈ us)
    (hf : v ∈ Far G b) : (b.val, v.val, label G b v) ∈ records G us := by
  classical
  unfold records
  exact List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨v, List.mem_filter.2 ⟨hv, by simpa using hf⟩,
    rfl⟩⟩

private theorem exists_of_mem_records {us : List (Fin n)} {r : ℕ × ℕ × ℕ}
    (hr : r ∈ records G us) : ∃ b v, v ∈ Far G b ∧ r = (b.val, v.val, label G b v) := by
  classical
  unfold records at hr
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
  exact ⟨b, v, by simpa using (List.mem_filter.1 hv).2, rfl⟩

private theorem length_records (us : List (Fin n)) :
    (records G us).length ≤ us.length * us.length := by
  classical
  simp only [records, List.length_flatMap, List.length_map]
  refine (List.sum_le_length_nsmul _ us.length ?_).trans (by simp)
  intro m hm
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hm
  exact List.length_filter_le _ _

end Labels

/-! ### The check on decoded data -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open PathwidthBagCertificates
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open MaximumLeafSpanningTree (inListRaw pairEqRaw)

/-- A certificate: a colouring, a list of endpoints, chordality records and sparse bags. -/
private abbrev Certificate :=
  List (ℕ × ℕ) × List ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × List ℕ)

/-- Adjacency of two numbers in the graph of an edge list. -/
private def linked (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es))

private theorem linked_iff {es : List (ℕ × ℕ)} {n K : ℕ} {a b : Fin n} :
    linked es a.val b.val = true ↔ (Graph (n, es, K)).Adj a b := by
  simp only [linked, decide_eq_true_eq, ne_eq, Fin.val_inj]
  rfl

/-- Two records with the same first entry and adjacent second entries have equal labels. -/
private def closed (es : List (ℕ × ℕ)) (R : List (ℕ × ℕ × ℕ)) : Bool :=
  R.all fun r => R.all fun s =>
    !(decide (r.1 = s.1) && linked es r.2.1 s.2.1) || decide (r.2.2 = s.2.2)

/-- Every two distinct non-adjacent listed numbers `b` and `v` have a record `(b, v, ℓ)`. -/
private def covered (es : List (ℕ × ℕ)) (vs : List ℕ) (R : List (ℕ × ℕ × ℕ)) : Bool :=
  vs.all fun b => vs.all fun v => linked es b v || decide (b = v) ||
    !R.all fun r => !(decide (r.1 = b) && decide (r.2.1 = v))

/-- `a` and `c` are distinct non-adjacent neighbours of `b`, adjacent to `u` and to `w`. -/
private def hole (es : List (ℕ × ℕ)) (b u w a c : ℕ) : Bool :=
  linked es a b && linked es c b && !decide (a = c) && !linked es a c && linked es a u &&
    linked es c w

/-- No two records with the same first entry `b` and the same label have second entries
adjacent to two distinct non-adjacent listed neighbours of `b`. -/
private def separated (es : List (ℕ × ℕ)) (vs : List ℕ) (R : List (ℕ × ℕ × ℕ)) : Bool :=
  R.all fun r => R.all fun s => !(decide (r.1 = s.1) && decide (r.2.2 = s.2.2)) ||
    vs.all fun a => vs.all fun c => !hole es r.1 r.2.1 s.2.1 a c

/-- `V` holds both ends of every edge, and the records `R` pass `closed`, `covered` and
`separated`. -/
private def chordOK (es : List (ℕ × ℕ)) (V : List ℕ) (R : List (ℕ × ℕ × ℕ)) : Bool :=
  (es.all fun e => V.contains e.1 && V.contains e.2) && closed es R && covered es V R &&
    separated es V R

/-- **Soundness of the chordality check.** Passing records rule out an induced cycle of length at
least `4`. -/
private theorem chordal_of_chordOK {n K : ℕ} {es : List (ℕ × ℕ)} {V : List ℕ}
    {R : List (ℕ × ℕ × ℕ)} (h : chordOK es V R = true) :
    ∀ k, 4 ≤ k → ¬(cycleGraph k).IsIndContained (Graph (n, es, K)) := by
  simp only [chordOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hends, hclo⟩, hcov⟩, hsep⟩ := h
  have hS : ∀ u w : Fin n, (Graph (n, es, K)).Adj u w → u.val ∈ V := by
    intro u w huw
    change u ≠ w ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es) at huw
    rcases huw.2 with he | he
    · have := List.all_eq_true.1 hends _ he
      simp only [Bool.and_eq_true, List.contains_iff_mem] at this
      exact this.1
    · have := List.all_eq_true.1 hends _ he
      simp only [Bool.and_eq_true, List.contains_iff_mem] at this
      exact this.2
  refine chordal_of_labels (fun v => v.val ∈ V) hS (fun b v ℓ => (b.val, v.val, ℓ) ∈ R) ?_ ?_ ?_
  · intro b v hb hv hfar
    have := List.all_eq_true.1 (List.all_eq_true.1 hcov _ hb) _ hv
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_false,
      Bool.not_eq_false, Bool.and_eq_true] at this
    rcases this with (h | h) | ⟨r, hr, h₁, h₂⟩
    · exact absurd ((linked_iff (K := K)).1 h) hfar.2
    · exact absurd (Fin.ext h).symm hfar.1
    · exact ⟨r.2.2, by rw [← h₁, ← h₂]; exact hr⟩
  · intro b u w ℓ ℓ' hu hw hadj
    have := List.all_eq_true.1 (List.all_eq_true.1 hclo _ hu) _ hw
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq] at this
    rcases this with (h | h) | h
    · exact (h trivial).elim
    · exact absurd ((linked_iff (K := K)).2 hadj) (by simpa using h)
    · exact h
  · intro b u w ℓ a c hu hw hab hcb hac hnac hau hcw
    have := List.all_eq_true.1 (List.all_eq_true.1 hsep _ hu) _ hw
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_true_eq_false, or_self, false_or] at this
    have h := List.all_eq_true.1 (List.all_eq_true.1 this _ (hS a b hab)) _ (hS c b hcb)
    simp only [hole, (linked_iff (K := K)).2 hab, (linked_iff (K := K)).2 hcb,
      (linked_iff (K := K)).2 hau, (linked_iff (K := K)).2 hcw, Bool.true_and, Bool.and_true,
      Bool.not_eq_true', Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact hac (Fin.ext (by simpa using h))
    · exact hnac ((linked_iff (K := K)).1 (by simpa using h))

/-- **Completeness of the chordality check.** For a well-formed instance, the ends of the edges
and the records of their far vertices pass, with at most twice as many endpoints as edges, at most
the square of that many records, and every entry below `n`. -/
private theorem exists_chordOK {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K)) :
    ∃ V : List ℕ, ∃ R : List (ℕ × ℕ × ℕ), chordOK es V R = true ∧ V.length ≤ 2 * es.length ∧
      (∀ v ∈ V, v < n) ∧ R.length ≤ V.length * V.length ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n := by
  classical
  obtain ⟨⟨-, hes⟩, hch, -⟩ := hw
  let G := Graph (n, es, K)
  let V := es.map Prod.fst ++ es.map Prod.snd
  have hVn : ∀ v ∈ V, v < n := by
    intro v hv
    rcases List.mem_append.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exacts [(hes e he).1, (hes e he).2.1]
  let us : List (Fin n) := (List.finRange n).filter fun v => decide (v.val ∈ V)
  have hus : ∀ {v : Fin n}, v ∈ us ↔ v.val ∈ V := by
    intro v
    simp [us]
  have hlen : us.length ≤ V.length := by
    have hnd : (us.map Fin.val).Nodup :=
      ((List.nodup_finRange n).filter _).map Fin.val_injective
    have hsub : us.map Fin.val ⊆ V := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact hus.1 hv
    simpa using (List.subperm_of_subset hnd hsub).length_le
  refine ⟨V, records G us, ?_, by simp [V, two_mul], hVn,
    (length_records us).trans (Nat.mul_le_mul hlen hlen), fun r hr => ?_⟩
  swap
  · obtain ⟨b, v, -, rfl⟩ := exists_of_mem_records hr
    exact ⟨b.isLt, v.isLt, label_lt b v⟩
  simp only [chordOK, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- Both ends of every edge are listed.
    simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem]
    exact fun e he => ⟨List.mem_append_left _ (List.mem_map_of_mem he),
      List.mem_append_right _ (List.mem_map_of_mem he)⟩
  · -- Labels are constant along edges among the far vertices.
    rw [closed, List.all_eq_true]
    intro r hr
    rw [List.all_eq_true]
    intro s hs
    obtain ⟨b, u, hu, rfl⟩ := exists_of_mem_records hr
    obtain ⟨b', w, hw, rfl⟩ := exists_of_mem_records hs
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq]
    by_cases hbb : b.val = b'.val
    · obtain rfl := Fin.ext hbb
      by_cases hadj : linked es u.val w.val = true
      · exact Or.inr ((label_eq_iff hu hw).2 (Adj.reachable ((linked_iff (K := K)).1 hadj)))
      · exact Or.inl (Or.inr (by simpa using hadj))
    · exact Or.inl (Or.inl hbb)
  · -- Every listed far vertex of a listed vertex has a record.
    rw [covered, List.all_eq_true]
    intro x hx
    rw [List.all_eq_true]
    intro y hy
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_false,
      Bool.not_eq_false, Bool.and_eq_true]
    by_cases hl : linked es x y = true
    · exact Or.inl (Or.inl hl)
    by_cases hxy : x = y
    · exact Or.inl (Or.inr hxy)
    refine Or.inr ⟨(x, y, label G ⟨x, hVn x hx⟩ ⟨y, hVn y hy⟩),
      mem_records_of (G := G) (b := ⟨x, hVn x hx⟩) (v := ⟨y, hVn y hy⟩) (hus.2 hx) (hus.2 hy)
        ⟨fun h => hxy (congrArg Fin.val h).symm, fun h => hl ((linked_iff (K := K)).2 h)⟩,
      rfl, rfl⟩
  · -- No hole through a vertex.
    rw [separated, List.all_eq_true]
    intro r hr
    rw [List.all_eq_true]
    intro s hs
    obtain ⟨b, u, hu, rfl⟩ := exists_of_mem_records hr
    obtain ⟨b', w, hw, rfl⟩ := exists_of_mem_records hs
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hbb : b.val = b'.val
    · obtain rfl := Fin.ext hbb
      by_cases hlab : label G b u = label G b w
      · refine Or.inr ?_
        rw [List.all_eq_true]
        intro x hx
        rw [List.all_eq_true]
        intro y hy
        rw [Bool.not_eq_true']
        by_contra hcon
        simp only [Bool.not_eq_false, hole, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hcon
        obtain ⟨⟨⟨⟨⟨hxb, hyb⟩, hxy⟩, hnxy⟩, hxu⟩, hyw⟩ := hcon
        let x' : Fin n := ⟨x, hVn x hx⟩
        let y' : Fin n := ⟨y, hVn y hy⟩
        obtain ⟨k, hk, hind⟩ := not_chordal_of_reachable (G := G) (b := b) (a := x') (c := y')
          ((linked_iff (K := K)).1 hxb) ((linked_iff (K := K)).1 hyb)
          (fun h => hxy (congrArg Fin.val h))
          (fun h => (Bool.eq_false_iff.1 hnxy) ((linked_iff (K := K)).2 h))
          ((linked_iff (K := K)).1 hxu) ((linked_iff (K := K)).1 hyw)
          ((label_eq_iff hu hw).1 hlab)
        exact hch k hk hind
      · exact Or.inl (Or.inr hlab)
    · exact Or.inl (Or.inl hbb)

/-- Check the simple edge list with `n` colours, positivity of the bound, chordality and the
sparse bags. -/
private def check (i : PathwidthChordalGraphsInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 && decide (0 < i.2.2) &&
    chordOK i.2.1 c.2.1 c.2.2.1 && bagsOK i.2.1 i.2.2 c.2.2.2

private theorem check_sound {i : PathwidthChordalGraphsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨cs, V, R, B⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok, hK⟩, hc⟩, hb⟩ := h
  exact ⟨⟨(GraphColoring.Verification.sound hok).1, chordal_of_chordOK hc, hK⟩,
    feasible_of_bagsOK hb⟩

private theorem check_complete {x : List Bool} {i : PathwidthChordalGraphsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : PathwidthChordalGraphsFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 512 * (x.length + 1) ^ 3 := by
  obtain ⟨n, es, K⟩ := i
  have hes := hw.1.2
  obtain ⟨B, hB, hlen, hrow⟩ := exists_bagsOK_of_feasible (n := n) (K := K) (es := es)
    (fun e he => ⟨(hes e he).1, (hes e he).2.1, (hes e he).2.2.1⟩) hf
  obtain ⟨V, R, hVR, hVlen, hVn, hRlen, hRn⟩ := exists_chordOK hw
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have h := (GraphColoring.Graph (n, es, n)).colorable_of_fintype
    rwa [Fintype.card_fin] at h
  obtain ⟨cs, hcs, hc, hb⟩ := GraphColoring.Verification.complete
    (n := n) (K := n) (es := es) hw.1 hcol
  refine ⟨(cs, V, R, B), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hcs, hw.2.2⟩, hVR⟩, hB⟩
  set L := x.length with hL
  have he : es.length ≤ L := decoded_middle_list_length_le hx
  have hn : n.size ≤ L + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have hs := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [Option.some.inj hp] at hs
    simp only [hL, List.length_append, length_delimit]
    omega
  have hcolors := GraphColoring.Verification.witness_length_le cs _ hb
  rw [hc] at hcolors
  have h₁ : (bitEncode cs).length ≤ L * (12 * L + 3) :=
    hcolors.trans (Nat.mul_le_mul he (by omega))
  have h₂ : (bitEncode V).length ≤ (2 * L) * (2 * (L + 1) + 1) :=
    (list_nat_encode_length_le V (L + 1) fun v hv =>
      (Nat.size_le_size (hVn v hv).le).trans hn).trans
        (Nat.mul_le_mul_right _ (hVlen.trans (by omega)))
  have hrec (r : ℕ × ℕ × ℕ) (hr : r ∈ R) : (bitEncode r).length ≤ 5 * L + 8 := by
    obtain ⟨hr₁, hr₂, hr₃⟩ := hRn r hr
    have s₁ := (Nat.size_le_size hr₁.le).trans hn
    have s₂ := (Nat.size_le_size hr₂.le).trans hn
    have s₃ := (Nat.size_le_size hr₃.le).trans hn
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hRl : R.length ≤ (2 * L) * (2 * L) :=
    hRlen.trans (Nat.mul_le_mul (hVlen.trans (by omega)) (hVlen.trans (by omega)))
  have h₃ : (bitEncode R).length ≤ (2 * L) * (2 * L) * (2 * (5 * L + 8) + 1) :=
    (MinimumEquivalentDigraph.length_encode_list_le R _ hrec).trans (Nat.mul_le_mul_right _ hRl)
  have hbits := MinimumEquivalentDigraph.length_encode_list_le B
    (2 * L + 1 + 2 * L * (2 * (L + 1) + 1)) fun b h => by
      obtain ⟨ht, hl, hv⟩ := hrow b h
      have hs : b.1.size ≤ L := Nat.size_le.mpr ((ht.trans_le he).trans Nat.lt_two_pow_self)
      have hu := list_nat_encode_length_le b.2 (L + 1) fun v hv' =>
        (Nat.size_le_size (hv v hv').le).trans hn
      change (delimit (bitEncode b.1) ++ bitEncode b.2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add (by omega) (hu.trans (Nat.mul_le_mul_right _ (by omega)))
  have h₄ := hbits.trans (Nat.mul_le_mul_right _ (hlen.trans he))
  change (delimit (bitEncode cs) ++ (delimit (bitEncode V) ++
    (delimit (bitEncode R) ++ bitEncode B))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (L ^ 3), Nat.zero_le (L ^ 2), Nat.zero_le L]

/-! ### The check on raw bit strings -/

private abbrev Bits := List Bool

-- The chordality checks run on the raw tuple `E, V, R` of the edge list, the listed endpoints and
-- the records, and loop over the frames of `V` or `R`, putting each frame in front of the tuple
-- (`allP`); `nth k` and `rest k` read the tuple.

/-- The frame at position `k` of a raw tuple. -/
private def nth : ℕ → List Bool → List Bool
  | 0, c => firstFrame c
  | k + 1, c => nth k (afterFrame c)

/-- A raw tuple without its first `k + 1` frames. -/
private def rest : ℕ → List Bool → List Bool
  | 0, c => afterFrame c
  | k + 1, c => rest k (afterFrame c)

@[simp] private theorem nth_zero (p r : List Bool) : nth 0 (delimit p ++ r) = p :=
  firstFrame_delimit p r

@[simp] private theorem nth_succ (k : ℕ) (p r : List Bool) :
    nth (k + 1) (delimit p ++ r) = nth k r := by
  simp [nth]

@[simp] private theorem rest_zero (p r : List Bool) : rest 0 (delimit p ++ r) = r :=
  afterFrame_delimit p r

@[simp] private theorem rest_succ (k : ℕ) (p r : List Bool) :
    rest (k + 1) (delimit p ++ r) = rest k r := by
  simp [rest]

private theorem polyNth (k : ℕ) : IsPolyTime (nth k) := by
  induction k with
  | zero => exact polyFirstFrame
  | succ k ih => exact polyAfterFrame.comp ih

private theorem polyRest (k : ℕ) : IsPolyTime (rest k) := by
  induction k with
  | zero => exact polyAfterFrame
  | succ k ih => exact polyAfterFrame.comp ih

/-- The frames `nth 0`, `nth 1` and `rest 1` of a raw record that decodes to `x` decode to its
three entries. -/
private theorem decode_rec {r : List Bool} {x : ℕ × ℕ × ℕ} (h : bitDecode r = some x) :
    decodeNat (nth 0 r) = x.1 ∧ decodeNat (nth 1 r) = x.2.1 ∧ decodeNat (rest 1 r) = x.2.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact ⟨Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₄⟩

/-- Adjacency of the numbers in `u` and `v` in the raw edge list `E`. -/
private def adj (E u v : List Bool) : Bool :=
  !decide (decodeNat u = decodeNat v) &&
    (inListRaw E (delimit u ++ v) || inListRaw E (delimit v ++ u))

private theorem inList_iff {E u v : List Bool} {es : List (ℕ × ℕ)} (he : bitDecode E = some es) :
    inListRaw E (delimit u ++ v) = true ↔ (decodeNat u, decodeNat v) ∈ es := by
  rw [inListRaw, anyF_decode (Q := fun e => decide ((decodeNat u, decodeNat v) = e)) he]
  · simp [List.any_eq_true]
  · intro f p hp
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
      Option.some.inj h₂, Prod.ext_iff, Bool.decide_and]

private theorem adj_eq {E u v : List Bool} {es : List (ℕ × ℕ)} (he : bitDecode E = some es) :
    adj E u v = linked es (decodeNat u) (decodeNat v) := by
  rw [Bool.eq_iff_iff]
  simp only [adj, linked, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, inList_iff he, decide_eq_true_eq, ne_eq]

private theorem polyAdj {E u v : List Bool → List Bool} (he : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => adj (E s) (u s) (v s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hm : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact combine Bool.and (polyNotB (polyNatEq hu hv))
    (combine Bool.or (polyAnyF hm (polyPack hu hv) he) (polyAnyF hm (polyPack hv hu) he))

/-- Check `P` on the raw tuple `c` with each frame of `sel c` put in front of it. -/
private def allP (sel : List Bool → List Bool) (P : List Bool → Bool) (c : List Bool) : Bool :=
  allF (fun t v => P (delimit v ++ t)) c (sel c)

private theorem allP_eq {α : Type} [BitstringEncoding α] {sel : List Bool → List Bool}
    {P : List Bool → Bool}
    {c : List Bool} {xs : List α} {Q : α → Bool} (hs : bitDecode (sel c) = some xs)
    (h : ∀ v x, bitDecode v = some x → P (delimit v ++ c) = Q x) : allP sel P c = xs.all Q :=
  allF_decode hs h

private theorem polyAllP {sel : List Bool → List Bool} {P : List Bool → Bool}
    (hsel : IsPolyTime sel)
    (hP : ∀ {g : List Bool → List Bool}, IsPolyTime g → IsPolyTime fun s => P (g s))
    {g : List Bool → List Bool} (hg : IsPolyTime g) : IsPolyTime fun s => allP sel P (g s) :=
  polyAllF (hP (polyPack polyAfterFrame polyFirstFrame)) hg (hg.comp hsel)

/-- `closed` for two records, on the raw tuple `s, r, E, …`. -/
private def closeTop (c : List Bool) : Bool :=
  !(decide (decodeNat (nth 0 (nth 1 c)) = decodeNat (nth 0 (nth 0 c))) &&
      adj (nth 2 c) (nth 1 (nth 1 c)) (nth 1 (nth 0 c))) ||
    decide (decodeNat (rest 1 (nth 1 c)) = decodeNat (rest 1 (nth 0 c)))

/-- `closed`, on the raw tuple `E, V, R`. -/
private def closedRaw (c : List Bool) : Bool := allP (rest 1) (allP (rest 2) closeTop) c

/-- The record `r` is not `(b, v, ℓ)` for any `ℓ`, on the raw tuple `r, v, b, …`. -/
private def coverIn (c : List Bool) : Bool :=
  !(decide (decodeNat (nth 0 (nth 0 c)) = decodeNat (nth 2 c)) &&
    decide (decodeNat (nth 1 (nth 0 c)) = decodeNat (nth 1 c)))

/-- `covered` for one pair, on the raw tuple `v, b, E, V, R`. -/
private def coverTop (c : List Bool) : Bool :=
  adj (nth 2 c) (nth 1 c) (nth 0 c) || decide (decodeNat (nth 1 c) = decodeNat (nth 0 c)) ||
    !allP (rest 3) coverIn c

/-- `covered`, on the raw tuple `E, V, R`. -/
private def coveredRaw (c : List Bool) : Bool := allP (nth 1) (allP (nth 2) coverTop) c

/-- `hole` on raw numbers and a raw edge list. -/
private def holeRaw (E b u w a c : List Bool) : Bool :=
  adj E a b && adj E c b && !decide (decodeNat a = decodeNat c) && !adj E a c && adj E a u &&
    adj E c w

/-- `!hole` for two records and two vertices, on the raw tuple `c, a, s, r, E, …`. -/
private def sepTop (c : List Bool) : Bool :=
  !holeRaw (nth 4 c) (nth 0 (nth 3 c)) (nth 1 (nth 3 c)) (nth 1 (nth 2 c)) (nth 1 c) (nth 0 c)

/-- `separated` for two records, on the raw tuple `s, r, E, V, R`. -/
private def sepMid (c : List Bool) : Bool :=
  !(decide (decodeNat (nth 0 (nth 1 c)) = decodeNat (nth 0 (nth 0 c))) &&
      decide (decodeNat (rest 1 (nth 1 c)) = decodeNat (rest 1 (nth 0 c)))) ||
    allP (nth 3) (allP (nth 4) sepTop) c

/-- `separated`, on the raw tuple `E, V, R`. -/
private def separatedRaw (c : List Bool) : Bool := allP (rest 1) (allP (rest 2) sepMid) c

private theorem closedRaw_eq {E V R : List Bool} {es : List (ℕ × ℕ)} {recs : List (ℕ × ℕ × ℕ)}
    (hE : bitDecode E = some es) (hR : bitDecode R = some recs) :
    closedRaw (delimit E ++ (delimit V ++ R)) = closed es recs := by
  refine allP_eq (by simpa using hR) fun r x hr => allP_eq (by simpa using hR) fun s y hs => ?_
  obtain ⟨hr₁, hr₂, hr₃⟩ := decode_rec hr
  obtain ⟨hs₁, hs₂, hs₃⟩ := decode_rec hs
  simp only [closeTop, nth_zero, nth_succ, adj_eq hE, hr₁, hr₂, hr₃, hs₁, hs₂, hs₃]

private theorem coveredRaw_eq {E V R : List Bool} {es : List (ℕ × ℕ)} {vs : List ℕ}
    {recs : List (ℕ × ℕ × ℕ)}
    (hE : bitDecode E = some es) (hV : bitDecode V = some vs) (hR : bitDecode R = some recs) :
    coveredRaw (delimit E ++ (delimit V ++ R)) = covered es vs recs := by
  refine allP_eq (by simpa using hV) fun b x hb => allP_eq (by simpa using hV) fun v y hv => ?_
  have hb' : decodeNat b = x := Option.some.inj hb
  have hv' : decodeNat v = y := Option.some.inj hv
  have hin : allP (rest 3) coverIn (delimit v ++ (delimit b ++ (delimit E ++ (delimit V ++ R)))) =
      recs.all fun r => !(decide (r.1 = x) && decide (r.2.1 = y)) := by
    refine allP_eq (by simpa using hR) fun r z hr => ?_
    obtain ⟨hr₁, hr₂, -⟩ := decode_rec hr
    simp only [coverIn, nth_zero, nth_succ, hr₁, hr₂, hb', hv']
  simp only [coverTop, nth_zero, nth_succ, adj_eq hE, hb', hv', hin]

private theorem separatedRaw_eq {E V R : List Bool} {es : List (ℕ × ℕ)} {vs : List ℕ}
    {recs : List (ℕ × ℕ × ℕ)}
    (hE : bitDecode E = some es) (hV : bitDecode V = some vs) (hR : bitDecode R = some recs) :
    separatedRaw (delimit E ++ (delimit V ++ R)) = separated es vs recs := by
  refine allP_eq (by simpa using hR) fun r x hr => allP_eq (by simpa using hR) fun s y hs => ?_
  obtain ⟨hr₁, hr₂, hr₃⟩ := decode_rec hr
  obtain ⟨hs₁, hs₂, hs₃⟩ := decode_rec hs
  have hin : allP (nth 3) (allP (nth 4) sepTop)
      (delimit s ++ (delimit r ++ (delimit E ++ (delimit V ++ R)))) =
      vs.all fun a => vs.all fun c => !hole es x.1 x.2.1 y.2.1 a c := by
    refine allP_eq (by simpa using hV) fun a u ha => allP_eq (by simpa using hV) fun c w hc => ?_
    simp only [sepTop, holeRaw, hole, nth_zero, nth_succ, adj_eq hE, hr₁, hr₂, hs₂,
      Option.some.inj ha, Option.some.inj hc]
  simp only [sepMid, nth_zero, nth_succ, hr₁, hr₃, hs₁, hs₃, hin]

private theorem polyCloseTop {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => closeTop (g s) := by
  have r := hg.comp (polyNth 1)
  have t := hg.comp (polyNth 0)
  exact combine Bool.or (polyNotB (combine Bool.and
      (polyNatEq (r.comp (polyNth 0)) (t.comp (polyNth 0)))
      (polyAdj (hg.comp (polyNth 2)) (r.comp (polyNth 1)) (t.comp (polyNth 1)))))
    (polyNatEq (r.comp (polyRest 1)) (t.comp (polyRest 1)))

private theorem polyCoverIn {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => coverIn (g s) := by
  have t := hg.comp (polyNth 0)
  exact polyNotB (combine Bool.and (polyNatEq (t.comp (polyNth 0)) (hg.comp (polyNth 2)))
    (polyNatEq (t.comp (polyNth 1)) (hg.comp (polyNth 1))))

private theorem polyCoverTop {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => coverTop (g s) :=
  combine Bool.or (combine Bool.or
      (polyAdj (hg.comp (polyNth 2)) (hg.comp (polyNth 1)) (hg.comp (polyNth 0)))
      (polyNatEq (hg.comp (polyNth 1)) (hg.comp (polyNth 0))))
    (polyNotB (polyAllP (polyRest 3) polyCoverIn hg))

private theorem polySepTop {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => sepTop (g s) := by
  have E := hg.comp (polyNth 4)
  have r := hg.comp (polyNth 3)
  have b := r.comp (polyNth 0)
  have u := r.comp (polyNth 1)
  have w := (hg.comp (polyNth 2)).comp (polyNth 1)
  have a := hg.comp (polyNth 1)
  have c := hg.comp (polyNth 0)
  have h₁ := combine Bool.and (combine Bool.and (polyAdj E a b) (polyAdj E c b))
    (polyNotB (polyNatEq a c))
  exact polyNotB (combine Bool.and (combine Bool.and (combine Bool.and h₁
    (polyNotB (polyAdj E a c))) (polyAdj E a u)) (polyAdj E c w))

private theorem polySepMid {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => sepMid (g s) := by
  have r := hg.comp (polyNth 1)
  have t := hg.comp (polyNth 0)
  exact combine Bool.or (polyNotB (combine Bool.and
      (polyNatEq (r.comp (polyNth 0)) (t.comp (polyNth 0)))
      (polyNatEq (r.comp (polyRest 1)) (t.comp (polyRest 1)))))
    (polyAllP (polyNth 3) (fun h => polyAllP (polyNth 4) polySepTop h) hg)

/- Context `V`, frame an edge `e`. -/
private def coverRaw (V e : Bits) : Bool :=
  natMemRaw V (firstFrame e) && natMemRaw V (afterFrame e)

/-- `chordOK`, on the raw edge list `E`, endpoints `V` and records `R`. -/
private def readChord (E V R : Bits) : Bool :=
  allF coverRaw V E && closedRaw (delimit E ++ (delimit V ++ R)) &&
    coveredRaw (delimit E ++ (delimit V ++ R)) && separatedRaw (delimit E ++ (delimit V ++ R))

private theorem readChord_eq {E V R : Bits} {es : List (ℕ × ℕ)} {vs : List ℕ}
    {recs : List (ℕ × ℕ × ℕ)} (hE : bitDecode E = some es) (hV : bitDecode V = some vs)
    (hR : bitDecode R = some recs) : readChord E V R = chordOK es vs recs := by
  have h₁ : allF coverRaw V E = es.all fun e => vs.contains e.1 && vs.contains e.2 :=
    allF_decode hE fun e p hp => by
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
      simp only [coverRaw, natMemRaw_eq hV, (Option.some.inj h₁ : decodeNat (firstFrame e) = p₁),
        (Option.some.inj h₂ : decodeNat (afterFrame e) = p₂)]
  rw [readChord, chordOK, h₁, closedRaw_eq hE hR, coveredRaw_eq hE hV hR,
    separatedRaw_eq hE hV hR]

private def readCheck (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let V := firstFrame (afterFrame w)
  let R := firstFrame (afterFrame (afterFrame w))
  let B := afterFrame (afterFrame (afterFrame w))
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) (firstFrame w) &&
    decide (0 < decodeNat K) && readChord E V R && readBags E K B

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PathwidthChordalGraphsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && readCheck q.1 q.2

private theorem readCheck_eq {x w : Bits} {i : PathwidthChordalGraphsInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : readCheck x w = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, vs, rs, bs⟩ := c
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hx'
  obtain ⟨hcs, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hv, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hr, hb⟩ := decode_pair_fields hw₂
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [readCheck, check, GraphColoring.Verification.gcCheck, hg, hcs, Option.some.inj hk,
    readChord_eq he hv hr, readBags_eq he hk hb]

/-! ### Polynomial time on all inputs -/

private theorem polyReadChord {E V R : Bits → Bits} (he : IsPolyTime E) (hv : IsPolyTime V)
    (hr : IsPolyTime R) : IsPolyTime fun s => readChord (E s) (V s) (R s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hcov : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatMemRaw F (A.comp F)) (polyNatMemRaw F (A.comp A))
  have hb : IsPolyTime fun s => delimit (E s) ++ (delimit (V s) ++ R s) :=
    polyPack he (polyPack hv hr)
  have hclo := polyAllP (polyRest 1) (fun h => polyAllP (polyRest 2) polyCloseTop h) hb
  have hcvd := polyAllP (polyNth 1) (fun h => polyAllP (polyNth 2) polyCoverTop h) hb
  have hsep := polyAllP (polyRest 1) (fun h => polyAllP (polyRest 2) polySepMid h) hb
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyAllF hcov hv he) hclo) hcvd)
    hsep

private theorem polyReadCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => readCheck (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hN := hx.comp F
  have hE := (hx.comp A).comp F
  have hK := (hx.comp A).comp A
  have hV := (hw.comp A).comp F
  have hR := ((hw.comp A).comp A).comp F
  have hB := ((hw.comp A).comp A).comp A
  have const := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hgraph := polyPack hN (polyPack hE hN)
  have hgc := (StreamScan.polyPair hgraph (hw.comp F)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and hgc (polyNatLt (const []) hK))
    (polyReadChord hE hV hR)) (polyReadBags hE hK hB)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have nat := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod nat nat)
  have hi : PolyDecodable PathwidthChordalGraphsInstance :=
    polyDecodable_prod nat (polyDecodable_prod pairs nat)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod pairs (polyDecodable_prod (polyDecodable_list nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat nat)))
        (polyDecodable_list (polyDecodable_prod nat (polyDecodable_list nat)))))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyReadCheck hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **PATHWIDTH OF CHORDAL GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pathwidthChordalGraphs_mem_NP :
    pathwidthChordalGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 512 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PathwidthChordalGraphsInstance) x with
  | none => simp [pathwidthChordalGraphsDec, hx, verify]
  | some i =>
    simp only [pathwidthChordalGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      simp [verify, hx, readCheck_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply check_sound (c := c)
        rwa [← readCheck_eq hx hw, ← show verify (x, w) = readCheck x w by simp [verify, hx, hw]]

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
