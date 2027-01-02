/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT on chordal graphs belongs to NP

`hamiltonianCircuitChordalGraphs_mem_NP`: HAMILTONIAN CIRCUIT restricted to chordal graphs,
`hamiltonianCircuitChordalGraphsDec`, belongs to `Cslib.Complexity.NP`.
-/

-- For a well-formed instance with a Hamiltonian cycle on at least three vertices, `check_complete`
-- lists the vertices in cycle order and gives chordality records `(b, v, ℓ)`: one for each vertex
-- `b` and each vertex `v` far from it, with labels `ℓ` equal along edges between such vertices `v`.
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

open MetaMathlibExt BitstringEncoding
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Certificate := List ℕ × List (ℕ × ℕ × ℕ)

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

/-- For an instance `(n, es)` and certificate `(vs, R)`, check that `n ≥ 3`, the edges have
endpoints below `n` with no loops, duplicates or reversed pairs, `vs` lists all `n` vertices
once in cycle order, and `R` passes `closed`, `covered` and `separated`. -/
private def check (n : ℕ) (es : List (ℕ × ℕ)) (vs : List ℕ) (R : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (2 < n) && decide (es.dedup = es) &&
    (es.all fun e => decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)) &&
    -- Enumerate up to the tour length: on arbitrary inputs the binary count `n` can be much larger.
    decide (vs.length = n) && ((List.range vs.length).all fun a => decide (a ∈ vs)) &&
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
private theorem check_sound {n : ℕ} {es : List (ℕ × ℕ)} {vs : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    (h : check n es vs R = true) :
    WellFormed (n, es) ∧ HamiltonianCycleUndirectedFeasible (n, es) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hnd⟩, he⟩, hv⟩, hsub⟩, htour⟩, hclo⟩, hcov⟩, hsep⟩ := h
  simp only [List.all_eq_true, decide_eq_true_eq, hv] at he hsub
  have hperm : (List.range n).Perm vs :=
    (List.subperm_of_subset List.nodup_range fun v => hsub v).perm_of_length_le (by simp [hv])
  have hbound : ∀ v ∈ vs, v < n := fun v hv => List.mem_range.1 (hperm.mem_iff.2 hv)
  have hall : ∀ v : Fin n, v.val ∈ vs := fun v => hsub _ (List.mem_range.2 v.isLt)
  refine ⟨⟨⟨by change 0 < n; omega, hnd, he⟩, ?_⟩, by change 3 ≤ n; omega, ?_⟩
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

/-- A well-formed instance `(n, es)` with `n ≥ 3` and a Hamiltonian cycle has a passing
certificate with a tour of length `n` and at most `n²` records, with every tour entry and
all three fields of every record below `n`. -/
private theorem check_complete {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ vs R, check n es vs R = true ∧ vs.length = n ∧ (∀ v ∈ vs, v < n) ∧
      R.length ≤ n * n ∧ ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n := by
  obtain ⟨hn, hg⟩ := hf
  change 3 ≤ n at hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨a, b, p, hab, hp, -⟩ := SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.1 hg
  let G := Graph (n, es)
  have hch := hw.2
  have hvs : ∀ v ∈ p.support.map Fin.val, v < n := by
    intro v hv
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hv
    exact v.isLt
  have hlen : (p.support.map Fin.val).length = n := by simp [hp.length_support]
  refine ⟨p.support.map Fin.val, records G, ?_, hlen, hvs, length_records, ?fields⟩
  case fields =>
    intro r hr
    obtain ⟨b, v, -, rfl⟩ := mem_records.1 hr
    exact ⟨b.isLt, v.isLt, label_lt b v⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨by omega, hw.1.2.1⟩, ?_⟩, hlen⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa only [List.all_eq_true, decide_eq_true_eq] using hw.1.2.2
  · simp only [List.all_eq_true, decide_eq_true_eq, hlen]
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

/-! ### Polynomial time and membership in NP -/

attribute [local fun_prop] PolyRaw.tail PolyRaw.zip

private theorem polyCheck : PolyRaw (fun z : HamiltonianCycleUndirectedInstance × Certificate =>
    check z.1.1 z.1.2 z.2.1 z.2.2) := by
  simp only [check, closed, covered, separated, hole, linked, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not]
  fun_prop

/-- **HAMILTONIAN CIRCUIT on chordal graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitChordalGraphs_mem_NP :
    hamiltonianCircuitChordalGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat hc)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat hd)))
    (fun x => ?_) polyCheck (fun _ _ h => check_sound h) ((Polynomial.C 4 * Polynomial.X + 1) ^ 3)
    ?_
  · cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [hamiltonianCircuitChordalGraphsDec, hx]
  rintro ⟨n, es⟩ ⟨hw, hf⟩
  obtain ⟨vs, R, hcheck, hlen, hvs, hR, hfields⟩ := check_complete hw hf
  refine ⟨(vs, R), hcheck, ?_⟩
  let m := (bitEncode (n, es)).length
  have hn : n ≤ 2 * m := (vertices_le hf.1 hf.2).trans
    (Nat.mul_le_mul_left 2 ((PolyRaw.length_le_encode_list es).trans
      (PolyRaw.length_encode_snd_le (n, es))))
  have hentry (a : ℕ) (ha : a < n) : (bitEncode a).length ≤ m :=
    (PolyRaw.length_encode_nat_mono ha.le).trans (PolyRaw.length_encode_fst_le (n, es))
  have htour := PolyRaw.length_encode_list_le vs m fun a ha => hentry a (hvs a ha)
  have hrecs : (bitEncode R).length ≤ R.length * (2 * (5 * m + 2) + 1) := by
    refine PolyRaw.length_encode_list_le R _ fun r hr => ?_
    obtain ⟨hb, hv, hl⟩ := hfields r hr
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
    have := hentry _ hb
    have := hentry _ hv
    have := hentry _ hl
    omega
  rw [PolyRaw.length_encode_prod]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [hlen] at htour
  calc
    _ ≤ 2 * (2 * m * (2 * m + 1)) + 1 + (2 * m * (2 * m)) * (2 * (5 * m + 2) + 1) := by
      have ht := htour.trans (Nat.mul_le_mul_right _ hn)
      have hr := hrecs.trans (Nat.mul_le_mul_right _ (hR.trans (Nat.mul_le_mul hn hn)))
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _) hr
    _ ≤ (4 * m + 1) ^ 3 := by nlinarith [Nat.zero_le (m ^ 3)]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs
