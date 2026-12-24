/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT on chordal graphs belongs to NP

`hamiltonianCircuitChordalGraphs_mem_NP`: HAMILTONIAN CIRCUIT restricted to chordal graphs,
`hamiltonianCircuitChordalGraphsDec`, belongs to `Cslib.Complexity.NP`.
-/

-- A certificate lists the vertices in increasing order and in the order of a Hamiltonian cycle,
-- and gives chordality by records `(b, v, ℓ)`: one for each vertex `b` and each vertex `v` other
-- than `b` and not adjacent to it, with labels `ℓ` equal along edges between such vertices `v`.
-- No two distinct non-adjacent neighbours of `b` may be adjacent to vertices with a common label
-- for `b`; this rules out an induced cycle of length at least `4` through `b`
-- (`chordal_of_labels`). For a chordal graph, the connected components of the graph induced on
-- these vertices give such labels (`not_chordal_of_reachable`).

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs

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

/-- **Labels that rule out holes.** Suppose every vertex far from `b` carries a label for `b`
(`L b v ℓ`), adjacent vertices carry equal labels for the same `b`, and no two distinct
non-adjacent neighbours of `b` are adjacent to two vertices with a common label for `b`. Then `G`
has no induced cycle of length at least `4`. -/
private theorem chordal_of_labels (L : V → V → ℕ → Prop)
    (cov : ∀ b v, v ∈ Far G b → ∃ ℓ, L b v ℓ)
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
  have far : ∀ t, 2 ≤ t → t + 2 ≤ k → F t ∈ Far G (F 0) := by
    intro t h2 hk2
    refine ⟨fun he => ?_, fun ha => ?_⟩
    · have := hFi t 0 (by omega) (by omega) he
      omega
    · have := (hF 0 t (by omega) (by omega)).1 ha
      omega
  obtain ⟨ℓ, hℓ⟩ := cov _ _ (far 2 le_rfl (by omega))
  have run : ∀ t, 2 ≤ t → t + 2 ≤ k → L (F 0) (F t) ℓ := by
    intro t h2
    induction t, h2 using Nat.le_induction with
    | base => exact fun _ => hℓ
    | succ t h2 ih =>
      intro hk2
      obtain ⟨ℓ', hℓ'⟩ := cov _ _ (far (t + 1) (by omega) hk2)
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
/-- The records `(b, v, ℓ)` of the far vertices `v` of each vertex `b`, with their labels. -/
private noncomputable def records (G : SimpleGraph (Fin n)) : List (ℕ × ℕ × ℕ) :=
  (List.finRange n).flatMap fun b =>
    ((List.finRange n).filter fun v => v ∈ Far G b).map fun v => (b.val, v.val, label G b v)

private theorem mem_records {r : ℕ × ℕ × ℕ} :
    r ∈ records G ↔ ∃ b v, v ∈ Far G b ∧ r = (b.val, v.val, label G b v) := by
  classical
  simp only [records, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨b, v, hv, rfl⟩
    exact ⟨b, v, hv, rfl⟩
  · rintro ⟨b, v, hv, rfl⟩
    exact ⟨b, v, hv, rfl⟩

private theorem length_records : (records G).length ≤ n * n := by
  classical
  simp only [records, List.length_flatMap, List.length_map]
  refine (List.sum_le_length_nsmul _ n ?_).trans (by simp)
  intro m hm
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hm
  exact (List.length_filter_le _ _).trans (by simp)

end Labels

/-! ### The check on decoded data -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise gcInst gcCheck_eq natLtRaw
  natLtRaw_eq inListRaw pairEqRaw decode_shift length_encode_list_le)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Certificate := List ℕ × List ℕ × List (ℕ × ℕ × ℕ)

/-- Adjacency of two numbers in the graph of an edge list. -/
private def linked (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es))

private theorem linked_iff {es : List (ℕ × ℕ)} {n : ℕ} {a b : Fin n} :
    linked es a.val b.val = true ↔ (Graph (n, es)).Adj a b := by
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

/-- The check of a certificate `(l, vs, R)` against an instance `(n, E)`: `n ≥ 3`, the edge list
is simple, `l` lists `0, …, n - 1` in increasing order and `vs` lists each of them once, in the
order of a Hamiltonian cycle, and the records `R` pass `closed`, `covered` and `separated`. -/
private def check (n : ℕ) (es : List (ℕ × ℕ)) (l vs : List ℕ) (R : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (2 < n) && GraphColoring.Verification.ok n n es es && decide (l.length = n) &&
    decide (vs.length = n) && ascending id l n && l.all (fun a => vs.any fun v => decide (a = v)) &&
    (decide (vs.length = (vs.tail ++ [vs.headD 0]).length) &&
      (vs.zip (vs.tail ++ [vs.headD 0])).all fun p => linked es p.1 p.2) &&
    closed es R && covered es vs R && separated es vs R

/-- The tour check passes on a nonempty list of vertices exactly when each vertex is adjacent to
the next, and the last to the first. -/
private theorem tour_iff {n : ℕ} {es : List (ℕ × ℕ)} {us : List (Fin n)} (hne : us ≠ []) :
    ((us.map Fin.val).length =
        ((us.map Fin.val).tail ++ [(us.map Fin.val).headD 0]).length ∧
      (((us.map Fin.val).zip ((us.map Fin.val).tail ++ [(us.map Fin.val).headD 0])).all
        fun p => linked es p.1 p.2) = true) ↔
      (us ++ [us.head hne]).IsChain (Graph (n, es)).Adj := by
  obtain _ | ⟨u, us⟩ := us
  · contradiction
  have h := List.isChain_cons_append_singleton_iff_forall₂
    (R := fun x y => linked es x y = true) (a := u.val) (l := us.map Fin.val) (b := u.val)
  rw [List.forall₂_iff_zip] at h
  have hh : ((u :: us ++ [u]).map Fin.val).IsChain (fun x y => linked es x y = true) ↔
      (u :: us ++ [u]).IsChain (Graph (n, es)).Adj := by
    rw [List.isChain_map]
    simp only [linked_iff]
  rw [List.map_append, List.map_cons, List.map_singleton, h] at hh
  simpa only [List.map_cons, List.tail_cons, List.headD_cons, List.head_cons, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Prod.forall] using hh

/-- If the graph of an edge list on `n ≥ 3` vertices is Hamiltonian, then `n` is at most twice the
length of the list. -/
private theorem vertices_le {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (hg : (Graph (n, es)).IsHamiltonian) :
    n ≤ 2 * es.length := by
  -- Every vertex lies on an edge, and each entry of the list gives two vertices.
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hs : List.range n ⊆ es.flatMap fun e => [e.1, e.2] := by
    intro i hi
    obtain ⟨u, hu⟩ := hg.connected.preconnected.exists_adj_of_nontrivial
      (⟨i, List.mem_range.1 hi⟩ : Fin n)
    rw [← linked_iff] at hu
    simp only [linked, decide_eq_true_eq] at hu
    rcases hu.2 with h | h
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
  simpa [List.length_flatMap, Nat.mul_comm] using
    (List.subperm_of_subset List.nodup_range hs).length_le

/-- **Soundness of the check.** A passing certificate gives a well-formed instance with a
Hamiltonian cycle. -/
private theorem check_sound {n : ℕ} {es : List (ℕ × ℕ)} {l vs : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    (h : check n es l vs R = true) :
    WellFormed (n, es) ∧ HamiltonianCycleUndirectedFeasible (n, es) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hok⟩, hl⟩, hv⟩, hasc⟩, hsub⟩, htour⟩, hclo⟩, hcov⟩, hsep⟩ := h
  have hgc := (GraphColoring.Verification.sound hok).1
  obtain ⟨-, hpw, hlt⟩ := ascending_iff.1 hasc
  rw [List.map_id] at hpw
  have hsub' : ∀ a ∈ l, a ∈ vs := by
    simpa [List.all_eq_true, List.any_eq_true] using hsub
  have hrange : ∀ v < n, v ∈ vs := fun v hv =>
    hsub' v (mem_of_pairwise hpw (fun a ha => hlt a ha) hl hv)
  have hperm : (List.range n).Perm vs :=
    (List.subperm_of_subset List.nodup_range fun v hv =>
      hrange v (List.mem_range.1 hv)).perm_of_length_le (by simp [hv])
  have hbound : ∀ v ∈ vs, v < n := fun v hv => List.mem_range.1 (hperm.mem_iff.2 hv)
  have hall : ∀ v : Fin n, v.val ∈ vs := fun v => hrange v v.isLt
  refine ⟨⟨⟨by change 0 < n; omega, hgc⟩, ?_⟩, by change 3 ≤ n; omega, ?_⟩
  · -- Chordality, from the records.
    refine chordal_of_labels (fun b v ℓ => (b.val, v.val, ℓ) ∈ R) ?_ ?_ ?_
    · intro b v hfar
      have := List.all_eq_true.1 (List.all_eq_true.1 hcov _ (hall b)) _ (hall v)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_false,
        Bool.not_eq_false, Bool.and_eq_true] at this
      rcases this with (h | h) | ⟨r, hr, h₁, h₂⟩
      · exact absurd (linked_iff.1 h) hfar.2
      · exact absurd (Fin.ext h).symm hfar.1
      · exact ⟨r.2.2, by rw [← h₁, ← h₂]; exact hr⟩
    · intro b u w ℓ ℓ' hu hw hadj
      have := List.all_eq_true.1 (List.all_eq_true.1 hclo _ hu) _ hw
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq] at this
      rcases this with (h | h) | h
      · exact (h trivial).elim
      · exact absurd (linked_iff.2 hadj) (by simpa using h)
      · exact h
    · intro b u w ℓ a c hu hw hab hcb hac hnac hau hcw
      have := List.all_eq_true.1 (List.all_eq_true.1 hsep _ hu) _ hw
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, not_true_eq_false, or_self, false_or] at this
      have h := List.all_eq_true.1 (List.all_eq_true.1 this _ (hall a)) _ (hall c)
      simp only [hole, linked_iff.2 hab, linked_iff.2 hcb, linked_iff.2 hau, linked_iff.2 hcw,
        Bool.true_and, Bool.and_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
      rcases h with h | h
      · exact hac (Fin.ext (by simpa using h))
      · exact hnac (linked_iff.1 (by simpa using h))
  · -- The Hamiltonian cycle, from the tour.
    let us : List (Fin n) := vs.attach.map fun a => ⟨a.val, hbound a.val a.2⟩
    have hmap : us.map Fin.val = vs := by simp [us, Function.comp_def]
    have hlen : us.length = n := by simp [us, hv]
    have hne : us ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hnd : us.Nodup := List.Nodup.of_map Fin.val (hmap ▸ hperm.nodup_iff.1 List.nodup_range)
    have hmem : ∀ v, v ∈ us := fun v => by
      rw [← List.mem_map_of_injective Fin.val_injective, hmap]
      exact hall v
    rw [← hmap] at htour
    have hchain := (tour_iff hne).1 htour
    obtain _ | ⟨u, t⟩ := us
    · contradiction
    have hrot : (t ++ [u]).Perm (u :: t) := List.perm_append_singleton u t
    refine SimpleGraph.IsHamiltonian.of_cyclic_list _ (u :: t ++ [u]) (by simp) (by simp) hchain
      ?_ ?_ ?_
    · simpa using hrot.nodup_iff.2 hnd
    · intro v
      simpa using hrot.mem_iff.2 (hmem v)
    · simp only [List.length_append, List.length_cons] at hlen ⊢
      omega

/-- **Completeness of the check.** A well-formed instance with a Hamiltonian cycle has a passing
certificate whose first list is `0, …, n - 1` and whose second list has length `n`, with every
entry below `n` and at most `n²` records. -/
private theorem check_complete {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ vs R, check n es (List.range n) vs R = true ∧ vs.length = n ∧ (∀ v ∈ vs, v < n) ∧
      R.length ≤ n * n ∧ ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n := by
  obtain ⟨hn, hg⟩ := hf
  change 3 ≤ n at hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨a, b, p, hab, hp, -⟩ := SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.1 hg
  let G := Graph (n, es)
  have hch := hw.2
  refine ⟨p.support.map Fin.val, records G, ?_, by simp [hp.length_support], ?_, length_records,
    ?_⟩
  rotate_left
  · intro v hv
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hv
    exact v.isLt
  · intro r hr
    obtain ⟨b, v, -, rfl⟩ := mem_records.1 hr
    exact ⟨b.isLt, v.isLt, label_lt b v⟩
  have hvs : ∀ v ∈ p.support.map Fin.val, v < n := by
    intro v hv
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hv
    exact v.isLt
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, ?_⟩, by simp⟩, by simp [hp.length_support]⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩
  · -- The edge list is simple: color each vertex by itself.
    obtain ⟨⟨-, hnd, hwf⟩, -⟩ := hw
    have hr := GraphColoring.Verification.recs_map es id
    rw [List.map_id] at hr
    simp only [GraphColoring.Verification.ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      bne_iff_ne, List.all_eq_true, List.forall_mem_map, GraphColoring.Verification.allPairs_iff,
      List.pairwise_map, id_eq]
    refine ⟨⟨⟨trivial, Or.inr (by omega)⟩, fun e he => ?_⟩, ?_⟩
    · obtain ⟨hu, hv, huv, -⟩ := hwf e he
      exact (GraphColoring.Verification.single_iff ..).2 ⟨hu, hv, hu, hv, huv, huv⟩
    · refine hnd.imp_of_mem fun {e f} he hf hne => (GraphColoring.Verification.pairOk_iff ..).2 ?_
      exact ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hwf e he).2.2.2
        (by rw [show (e.2, e.1) = f from Prod.ext h.2 h.1]; exact hf), id, id, id, id⟩
  · refine ascending_iff.2 ⟨List.ne_nil_of_length_pos (by simp; omega), ?_, ?_⟩
    · simpa using (List.pairwise_lt_range (n := n))
    · exact fun _ h => List.mem_range.1 h
  · simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq, exists_eq_right']
    intro i hi
    exact List.mem_map.2 ⟨⟨i, List.mem_range.1 hi⟩, hp.mem_support _, rfl⟩
  · refine (tour_iff p.support_ne_nil).2 ?_
    refine List.isChain_append.2 ⟨p.isChain_adj_support, .singleton _, ?_⟩
    simp [List.getLast?_eq_some_getLast p.support_ne_nil, hab.symm]
  · -- Labels are constant along edges among the far vertices.
    rw [closed, List.all_eq_true]
    intro r hr
    rw [List.all_eq_true]
    intro s hs
    obtain ⟨b, u, hu, rfl⟩ := mem_records.1 hr
    obtain ⟨b', w, hw, rfl⟩ := mem_records.1 hs
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq]
    by_cases hbb : b.val = b'.val
    · obtain rfl := Fin.ext hbb
      by_cases hadj : linked es u.val w.val = true
      · exact Or.inr ((label_eq_iff hu hw).2 (Adj.reachable (linked_iff.1 hadj)))
      · exact Or.inl (Or.inr (by simpa using hadj))
    · exact Or.inl (Or.inl hbb)
  · -- Every far vertex has a record.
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
    refine Or.inr ⟨(x, y, label G ⟨x, hvs x hx⟩ ⟨y, hvs y hy⟩), mem_records.2 ⟨⟨x, hvs x hx⟩,
      ⟨y, hvs y hy⟩, ⟨fun h => hxy (congrArg Fin.val h).symm, fun h => hl (linked_iff.2 h)⟩,
      rfl⟩, rfl, rfl⟩
  · -- No hole through a vertex.
    rw [separated, List.all_eq_true]
    intro r hr
    rw [List.all_eq_true]
    intro s hs
    obtain ⟨b, u, hu, rfl⟩ := mem_records.1 hr
    obtain ⟨b', w, hw, rfl⟩ := mem_records.1 hs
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
        let x' : Fin n := ⟨x, hvs x hx⟩
        let y' : Fin n := ⟨y, hvs y hy⟩
        obtain ⟨k, hk, hind⟩ := not_chordal_of_reachable (G := G) (b := b) (a := x') (c := y')
          (linked_iff.1 hxb) (linked_iff.1 hyb) (fun h => hxy (congrArg Fin.val h))
          (fun h => (Bool.eq_false_iff.1 hnxy) (linked_iff.2 h)) (linked_iff.1 hxu)
          (linked_iff.1 hyw) ((label_eq_iff hu hw).1 hlab)
        exact hch k hk hind
      · exact Or.inl (Or.inr hlab)
    · exact Or.inl (Or.inl hbb)

/-! ### The check on raw bit strings -/

-- A certificate is the triple `(l, vs, R)` of `List ℕ × List ℕ × List (ℕ × ℕ × ℕ)`. The raw
-- check reads the instance `(n, E)` and the certificate frame by frame. The chordality checks
-- run on the raw tuple `E, V, R` and loop over the frames of `V` or `R`, putting each frame in
-- front of the tuple (`allP`); `nth k` and `rest k` read the tuple.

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

/-- The frame at index `0` of a raw list of numbers decodes to its first entry, and to `0` when
the list is empty. -/
private theorem decode_frameAt {V : List Bool} {vs : List ℕ} (hv : bitDecode V = some vs) :
    bitDecode (α := ℕ) (frameAt [] V) = some (vs.headD 0) := by
  have h0 : decodeNat ([] : List Bool) = 0 := (decodeNat_eq_zero_iff _).2 rfl
  cases vs with
  | nil =>
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hv
    have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
    cases bs with
    | cons _ _ => simp at hl
    | nil =>
      simp only [frameAt, hb, List.getD_nil, List.headD_nil]
      exact congrArg some h0
  | cons v vs =>
    have := frameAt_decode hv (j := []) (by rw [h0]; simp)
    simpa [h0] using this

/-- The check on the raw fields `N`, `E` of an instance and `L`, `V`, `R` of a certificate. -/
private def fields (N E L V R : List Bool) : Bool :=
  decide (decodeNat (bitEncode (2 : ℕ)) < decodeNat N) &&
    GraphColoring.Verification.gcCheck (gcInst N E) E && frameCountEq N L && frameCountEq N V &&
    all2 natLtRaw [] L (afterFrame L ++ delimit N) &&
    allF (fun t a => anyF (fun x y => decide (decodeNat x = decodeNat y)) a t) V L &&
    all2 adj E V (afterFrame V ++ delimit (frameAt [] V)) &&
    closedRaw (delimit E ++ (delimit V ++ R)) && coveredRaw (delimit E ++ (delimit V ++ R)) &&
    separatedRaw (delimit E ++ (delimit V ++ R))

private theorem fields_eq {N E L V R : List Bool} {n : ℕ} {es : List (ℕ × ℕ)} {l vs : List ℕ}
    {recs : List (ℕ × ℕ × ℕ)}
    (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode E = some es)
    (hL : bitDecode L = some l) (hV : bitDecode V = some vs) (hR : bitDecode R = some recs) :
    fields N E L V R = check n es l vs recs := by
  have hn : decodeNat N = n := Option.some.inj hN
  have htwo : decodeNat (bitEncode (2 : ℕ)) = 2 := rfl
  have hmem : allF (fun t a => anyF (fun x y => decide (decodeNat x = decodeNat y)) a t) V L =
      l.all fun a => vs.any fun v => decide (a = v) :=
    allF_decode hL fun u a hu => anyF_decode hV fun y b hy => by
      rw [Option.some.inj hu, Option.some.inj hy]
  have htour : all2 adj E V (afterFrame V ++ delimit (frameAt [] V)) =
      (decide (vs.length = (vs.tail ++ [vs.headD 0]).length) &&
        (vs.zip (vs.tail ++ [vs.headD 0])).all fun p => linked es p.1 p.2) :=
    all2_decode hV (decode_shift hV (decode_frameAt hV))
      fun u v a b hu hv => by rw [adj_eq hE, Option.some.inj hu, Option.some.inj hv]
  rw [fields, check, gcCheck_eq hN hE hE, frameCountEq_decode hL, frameCountEq_decode hV, hn,
    htwo, all2_decode (Q := fun a b => decide (a < b)) hL (decode_shift hL hN)
      fun u v a b hu hv => natLtRaw_eq [] hu hv, hmem, htour,
    closedRaw_eq hE hR, coveredRaw_eq hE hV hR, separatedRaw_eq hE hV hR]
  rfl

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    fields (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) (firstFrame (afterFrame q.2))
      (afterFrame (afterFrame q.2))

private theorem verify_eq {x w : List Bool} {n : ℕ} {es : List (ℕ × ℕ)} {l vs : List ℕ}
    {recs : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some (l, vs, recs)) :
    verify (x, w) = check n es l vs recs := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hL, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hV, hR⟩ := decode_pair_fields hw₁
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  exact fields_eq hN hE hL hV hR

/-- **Completeness of the verifier.** A well-formed instance with a Hamiltonian cycle, encoded
by `x`, has a passing certificate of at most `200 (|x| + 1)³` bits. -/
private theorem verify_complete {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ w : List Bool, w.length ≤ 200 * (x.length + 1) ^ 3 ∧ verify (x, w) = true := by
  obtain ⟨vs, R, hc, hlen, hvs, hR, hRb⟩ := check_complete hw hf
  refine ⟨bitEncode (List.range n, vs, R), ?_, by
    rw [verify_eq hx (bitDecode_bitEncode _)]
    exact hc⟩
  have he := Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  have hnx : n ≤ 2 * x.length := (vertices_le hf.1 hf.2).trans (by omega)
  have h₁ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range n) n (by simp) (fun _ h => List.mem_range.1 h)
  have h₂ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le vs n hlen.le hvs
  have hs : ∀ a : ℕ, a < n → a.size ≤ n := fun a ha =>
    Nat.size_le.2 (ha.trans Nat.lt_two_pow_self)
  have h₃ : (bitEncode R).length ≤ R.length * (2 * (5 * n + 2) + 1) := by
    refine length_encode_list_le R fun r hr => ?_
    obtain ⟨hr₁, hr₂, hr₃⟩ := hRb r hr
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := hs _ hr₁
    have := hs _ hr₂
    have := hs _ hr₃
    omega
  change (delimit (bitEncode (List.range n)) ++
    (delimit (bitEncode vs) ++ bitEncode R)).length ≤ _
  simp only [List.length_append, length_delimit]
  set m := x.length + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hn2 : n ≤ 2 * m := by omega
  have k₁ : n * (2 * n + 1) ≤ 10 * m ^ 3 := by
    have := Nat.mul_le_mul hn2 (show 2 * n + 1 ≤ 4 * m + 1 by omega)
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hm1 hm1) hm1]
  have k₂ : R.length * (2 * (5 * n + 2) + 1) ≤ 100 * m ^ 3 := by
    have := Nat.mul_le_mul (hR.trans (Nat.mul_le_mul hn2 hn2))
      (show 2 * (5 * n + 2) + 1 ≤ 20 * m + 5 by omega)
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hm1 hm1) hm1]
  have k₃ : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm1
  omega

/-! ### Polynomial time on bit strings -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyFields {N E L V R : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E)
    (hl : IsPolyTime L) (hv : IsPolyTime V) (hr : IsPolyTime R) :
    IsPolyTime fun s => fields (N s) (E s) (L s) (V s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hgc : IsPolyTime fun s => GraphColoring.Verification.gcCheck (gcInst (N s) (E s)) (E s) :=
    (polyPair (polyAppend (polyAppend (hn.comp polyDelimit) (he.comp polyDelimit)) hn) he).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hlt := polyAll2 (P := natLtRaw) (polyNatLt (a.comp f) (a.comp a)) (polyConst []) hl
    (polyAppend (hl.comp a) (hn.comp polyDelimit))
  have hmem := polyAllF (P := fun t v => anyF (fun x y => decide (decodeNat x = decodeNat y)) v t)
    (polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y)) (polyNatEq f a) a f) hv hl
  have ht := polyAll2 (P := adj) (polyAdj f (a.comp f) (a.comp a)) he hv
    (polyAppend (hv.comp a) ((polyFrameAt (polyConst []) hv).comp polyDelimit))
  have hb : IsPolyTime fun s => delimit (E s) ++ (delimit (V s) ++ R s) :=
    polyPack he (polyPack hv hr)
  have hclo := polyAllP (polyRest 1) (fun h => polyAllP (polyRest 2) polyCloseTop h) hb
  have hcov := polyAllP (polyNth 1) (fun h => polyAllP (polyNth 2) polyCoverTop h) hb
  have hsep := polyAllP (polyRest 1) (fun h => polyAllP (polyRest 2) polySepMid h) hb
  have h₀ := combine Bool.and (polyNatLt (polyConst (bitEncode (2 : ℕ))) hn) hgc
  have h₁ := combine Bool.and (combine Bool.and h₀ (polyFrameCountEq hn hl))
    (polyFrameCountEq hn hv)
  have h₂ := combine Bool.and (combine Bool.and (combine Bool.and h₁ hlt) hmem) ht
  exact combine Bool.and (combine Bool.and (combine Bool.and h₂ hclo) hcov) hsep

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hlist := polyDecodable_list polyDecodable_nat
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hpair)
  have hc : PolyDecodable Certificate := polyDecodable_prod hlist (polyDecodable_prod hlist
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hpair)))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyFields (hx.comp polyFirstFrame) (hx.comp polyAfterFrame) (hw.comp polyFirstFrame)
      ((hw.comp polyAfterFrame).comp polyFirstFrame) ((hw.comp polyAfterFrame).comp polyAfterFrame))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **HAMILTONIAN CIRCUIT on chordal graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitChordalGraphs_mem_NP :
    hamiltonianCircuitChordalGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitChordalGraphsDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [hamiltonianCircuitChordalGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hbound, hcheck⟩ := verify_complete hx hw hf
      exact ⟨w, by simpa using hbound, hcheck⟩
    · rintro ⟨w, -, hcheck⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hcheck
      | some c =>
        obtain ⟨l, vs, R⟩ := c
        rw [verify_eq hx hw] at hcheck
        exact check_sound hcheck

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs
