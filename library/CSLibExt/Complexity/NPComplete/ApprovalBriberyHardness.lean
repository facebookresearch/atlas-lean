/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ApprovalBriberyDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to APPROVAL BRIBERY

* `satDec_polyManyOneRed_approvalBribery`: SAT has a polynomial-time many-one reduction to
  APPROVAL BRIBERY.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ApprovalBribery

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest
  mem_edges edge_increasing)

-- The reduction composes the library's reduction from SAT to VERTEX COVER (exact size `k`) with the
-- following map. A graph on `n` vertices with edges `e₀, …, e_{m-1}` and `k ≤ n` becomes the
-- election whose candidates are the edges and `p = m`. Each vertex `u` has a voter approving the
-- edges at `u`, one dummy voter approves `p`, and each edge has `k` pad voters approving it alone;
-- the bribe limit is `k`. So every edge starts with `k + 2` approvals and `p` with one. Bribing the
-- voters of a vertex cover of size `k` to approve `p` alone makes `p` a winner with `k + 1`
-- approvals. Conversely, after at most `k` bribes `p` has at most `k + 1` approvals, so every edge
-- has lost an approval: some bribed voter approved it, and these voters name a vertex cover of size
-- at most `k`. Inputs that do not encode a graph with a full adjacency table and `k ≤ n` go to a
-- fixed no-instance; the vertex count is written in unary there, so the election has polynomial
-- size.

/-! ### The election of a graph -/

-- The voter of vertex `u`, approving the edges at `u`.
private def vertexVote (E : List (ℕ × ℕ)) (u : ℕ) : List Bool :=
  E.map (fun e => decide (e.1 = u) || decide (e.2 = u)) ++ [false]

-- The dummy voter, approving `p`.
private def dummyVote (E : List (ℕ × ℕ)) : List Bool := E.map (fun _ => false) ++ [true]

-- A pad voter of the edge at position `t`, approving that edge alone.
private def padVote (E : List (ℕ × ℕ)) (t : ℕ) : List Bool :=
  E.zipIdx.map (fun q => decide (q.2 = t)) ++ [false]

private def votes (n k : ℕ) (E : List (ℕ × ℕ)) : List (List Bool) :=
  (List.range n).map (vertexVote E) ++
    dummyVote E :: (List.range E.length).flatMap fun t => List.replicate k (padVote E t)

private def election (n k : ℕ) (E : List (ℕ × ℕ)) : ApprovalBriberyInstance :=
  (E.length + 1, votes n k E, E.length, k)

private theorem getD_map_append {α : Type} (l : List α) (f : α → Bool) (b : Bool) (x : ℕ) :
    (l.map f ++ [b]).getD x false =
      if h : x < l.length then f l[x] else (decide (x = l.length) && b) := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy x l.length with hx | rfl | hx
  · simp [hx, List.getElem?_append_left (show x < (l.map f).length by simpa using hx)]
  · simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [show ¬x < l.length by omega, show x ≠ l.length by omega]

private theorem getD_vertexVote (E : List (ℕ × ℕ)) (u x : ℕ) :
    (vertexVote E u).getD x false = true ↔ ∃ h : x < E.length, E[x].1 = u ∨ E[x].2 = u := by
  rw [vertexVote, getD_map_append]
  split_ifs with h <;> simp [h]

private theorem getD_dummyVote (E : List (ℕ × ℕ)) (x : ℕ) :
    (dummyVote E).getD x false = true ↔ x = E.length := by
  rw [dummyVote, getD_map_append]
  split_ifs with h
  · simp only [false_iff]
    omega
  · simp

private theorem getD_padVote (E : List (ℕ × ℕ)) (t x : ℕ) :
    (padVote E t).getD x false = true ↔ x = t ∧ t < E.length := by
  rw [padVote, getD_map_append]
  split_ifs with h
  · simp only [List.getElem_zipIdx, zero_add, decide_eq_true_eq, List.length_zipIdx] at h ⊢
    constructor
    · rintro rfl
      exact ⟨rfl, h⟩
    · exact fun h' => h'.1
  · simp only [List.length_zipIdx, Bool.and_false, Bool.false_eq_true, false_iff, not_and]
    intro hxt
    simp only [List.length_zipIdx] at h
    omega

private theorem length_vertexVote (E : List (ℕ × ℕ)) (u : ℕ) :
    (vertexVote E u).length = E.length + 1 := by
  simp [vertexVote]

private theorem length_dummyVote (E : List (ℕ × ℕ)) : (dummyVote E).length = E.length + 1 := by
  simp [dummyVote]

private theorem length_padVote (E : List (ℕ × ℕ)) (t : ℕ) :
    (padVote E t).length = E.length + 1 := by
  simp [padVote]

/-! ### The voters by their roles -/

private inductive Role where
  | vertex (u : ℕ)
  | dummy
  | pad (t : ℕ)
  deriving DecidableEq

private def vote (E : List (ℕ × ℕ)) : Role → List Bool
  | .vertex u => vertexVote E u
  | .dummy => dummyVote E
  | .pad t => padVote E t

private def pads (k m : ℕ) : List Role := (List.range m).flatMap fun t => List.replicate k (.pad t)

private def roles (n k m : ℕ) : List Role :=
  (List.range n).map Role.vertex ++ Role.dummy :: pads k m

private theorem votes_eq (n k : ℕ) (E : List (ℕ × ℕ)) :
    votes n k E = (roles n k E.length).map (vote E) := by
  simp [votes, roles, pads, vote, List.map_flatMap, List.map_replicate, Function.comp_def]

private theorem length_vote (E : List (ℕ × ℕ)) (r : Role) : (vote E r).length = E.length + 1 := by
  cases r <;> simp [vote, length_vertexVote, length_dummyVote, length_padVote]

-- Approvals counted over the roles of the voters.
private theorem approvals_map (rs : List Role) (g : Role → List Bool) (x : ℕ) :
    approvals (rs.map g) x = rs.countP (fun r => (g r).getD x false) := by
  simp [approvals, List.countP_map, Function.comp_def]

-- The pad voters approving a candidate: `k` for an edge, none for `p`.
private theorem countP_pads (E : List (ℕ × ℕ)) (k x : ℕ) :
    ∀ m ≤ E.length, (pads k m).countP (fun r => (vote E r).getD x false) =
      if x < m then k else 0 := by
  intro m
  induction m with
  | zero => simp [pads]
  | succ m ih =>
    intro hm
    rw [pads, List.range_succ, List.flatMap_append, List.countP_append, ← pads, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_replicate]
    have hv : (vote E (.pad m)).getD x false = decide (x = m) := by
      rw [Bool.eq_iff_iff, vote, getD_padVote, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    rw [hv]
    by_cases hxm : x = m
    · simp [hxm]
    · simp only [hxm, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      split_ifs <;> omega

/-! ### Counting approvals -/

-- Changing some votes raises the approvals of a candidate by at most the number of changes.
private theorem countP_le_add_changes {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l l' : List α), l.length = l'.length →
      l'.countP p ≤ l.countP p + (l.zip l').countP (fun q => decide (q.1 ≠ q.2))
  | [], [], _ => by simp
  | a :: l, b :: l', h => by
    have ih := countP_le_add_changes p l l' (by simpa using h)
    simp only [List.zip_cons_cons, List.countP_cons]
    by_cases hab : a = b
    · subst hab
      have hd : decide (a ≠ a) = false := by simp
      simp only [hd, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    · have hd : decide (a ≠ b) = true := by simpa using hab
      simp only [hd, ↓reduceIte]
      split_ifs <;> omega

-- Changing some votes lowers the approvals of a candidate by at most the number of changed votes
-- that approved it.
private theorem countP_le_add_changes' {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l l' : List α), l.length = l'.length →
      l.countP p ≤ l'.countP p + (l.zip l').countP (fun q => decide (q.1 ≠ q.2) && p q.1)
  | [], [], _ => by simp
  | a :: l, b :: l', h => by
    have ih := countP_le_add_changes' p l l' (by simpa using h)
    simp only [List.zip_cons_cons, List.countP_cons]
    by_cases hab : a = b
    · subst hab
      have hd : decide (a ≠ a) = false := by simp
      simp only [hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
      split_ifs <;> omega
    · have hd : decide (a ≠ b) = true := by simpa using hab
      simp only [hd, Bool.true_and]
      split_ifs <;> omega

-- The changed votes of a list of roles come from at most as many roles as there are changes.
private theorem exists_owners {ι α : Type} [DecidableEq α] (f : ι → α) :
    ∀ (L : List ι) (l' : List α), l'.length = L.length →
      ∃ W : Finset ι, W.card ≤ ((L.map f).zip l').countP (fun q => decide (q.1 ≠ q.2)) ∧
        ∀ q ∈ (L.map f).zip l', q.1 ≠ q.2 → ∃ w ∈ W, q.1 = f w
  | [], [], _ => ⟨∅, by simp, by simp⟩
  | a :: L, b :: l', h => by
    classical
    obtain ⟨W, hW, hmem⟩ := exists_owners f L l' (by simpa using h)
    have hc : ((f a :: L.map f).zip (b :: l')).countP (fun q => decide (q.1 ≠ q.2)) =
        ((L.map f).zip l').countP (fun q => decide (q.1 ≠ q.2)) + if f a ≠ b then 1 else 0 := by
      simp only [List.zip_cons_cons, List.countP_cons, decide_eq_true_eq]
    rw [List.map_cons]
    by_cases hab : f a = b
    · refine ⟨W, ?_, ?_⟩
      · rw [hc, ite_eq_right (fun h => h hab), add_zero]
        exact hW
      · intro q hq hne
        simp only [List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact absurd hab hne
        · exact hmem q hq hne
    · refine ⟨insert a W, ?_, ?_⟩
      · rw [hc, ite_eq_left hab]
        exact (Finset.card_insert_le a W).trans (by omega)
      · intro q hq hne
        simp only [List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨a, Finset.mem_insert_self a W, rfl⟩
        · obtain ⟨w, hw, hq'⟩ := hmem q hq hne
          exact ⟨w, Finset.mem_insert_of_mem hw, hq'⟩

-- Two vertices below `n` with a property give two counted vertices.
private theorem two_le_countP_range {n a b : ℕ} (p : ℕ → Bool) (hab : a ≠ b) (ha : a < n)
    (hb : b < n) (hpa : p a = true) (hpb : p b = true) : 2 ≤ (List.range n).countP p := by
  rw [List.countP_eq_length_filter]
  have hsub : [a, b] ⊆ (List.range n).filter p := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [*]
  have := (List.nodup_cons.mpr ⟨by simpa using hab, List.nodup_singleton b⟩).length_le_of_subset
    hsub
  simpa using this

-- If a vertex set contains an endpoint of an edge, at most one vertex outside it is an endpoint.
private theorem countP_range_le_one {n a b : ℕ} (S : Finset ℕ) (h : a ∈ S ∨ b ∈ S) :
    (List.range n).countP (fun u => decide (u ∉ S) && (decide (a = u) || decide (b = u))) ≤ 1 := by
  rw [List.countP_eq_length_filter]
  rcases h with h | h
  · have hsub : (List.range n).filter
        (fun u => decide (u ∉ S) && (decide (a = u) || decide (b = u))) ⊆ [b] := by
      intro v hv
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true] at hv
      obtain ⟨-, hvS, hv⟩ := hv
      rcases hv with rfl | rfl
      · exact absurd h hvS
      · simp
    simpa using ((List.nodup_range.filter _).length_le_of_subset hsub)
  · have hsub : (List.range n).filter
        (fun u => decide (u ∉ S) && (decide (a = u) || decide (b = u))) ⊆ [a] := by
      intro v hv
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true] at hv
      obtain ⟨-, hvS, hv⟩ := hv
      rcases hv with rfl | rfl
      · simp
      · exact absurd h hvS
    simpa using ((List.nodup_range.filter _).length_le_of_subset hsub)

private theorem countP_range_mem {n : ℕ} (S : Finset ℕ) (hS : ∀ v ∈ S, v < n) :
    (List.range n).countP (fun u => decide (u ∈ S)) = S.card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hS v h, h⟩⟩

/-! ### The election and the vertex covers -/

private theorem wellFormed_election (n k : ℕ) (E : List (ℕ × ℕ)) :
    WellFormed (election n k E) := by
  refine ⟨fun v hv => ?_, Nat.lt_succ_self _⟩
  change v ∈ votes n k E at hv
  rw [votes_eq] at hv
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hv
  exact length_vote E r

-- Before any bribe, `p` has one approval.
private theorem approvals_votes_p (n k : ℕ) (E : List (ℕ × ℕ)) :
    approvals (votes n k E) E.length = 1 := by
  rw [votes_eq, approvals_map, roles, List.countP_append, List.countP_cons,
    countP_pads E k _ _ le_rfl, List.countP_map, List.countP_eq_zero.mpr]
  · rw [show (vote E .dummy).getD E.length false = true from (getD_dummyVote E _).mpr rfl]
    simp
  · intro u _ h
    obtain ⟨h', -⟩ := (getD_vertexVote E u _).mp h
    exact lt_irrefl _ h'

-- Before any bribe, every edge has `k + 2` approvals.
private theorem le_approvals_votes_edge {n k : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) {t : ℕ} (ht : t < E.length) :
    k + 2 ≤ approvals (votes n k E) t := by
  rw [votes_eq, approvals_map, roles, List.countP_append, List.countP_cons,
    countP_pads E k _ _ le_rfl, ite_eq_left ht, List.countP_map]
  have he := hE E[t] (List.getElem_mem ht)
  have h2 := two_le_countP_range ((fun r => (vote E r).getD t false) ∘ Role.vertex) he.1.ne
    (he.1.trans he.2) he.2
    (by simp only [Function.comp_apply, vote]; exact (getD_vertexVote E _ t).mpr ⟨ht, Or.inl rfl⟩)
    (by simp only [Function.comp_apply, vote]; exact (getD_vertexVote E _ t).mpr ⟨ht, Or.inr rfl⟩)
  omega

-- The bribe of a vertex set: its vertex voters approve `p` alone.
private def bribe (S : Finset ℕ) : Role → Role
  | .vertex u => if u ∈ S then .dummy else .vertex u
  | r => r

private theorem countP_pads_bribe (E : List (ℕ × ℕ)) (S : Finset ℕ) (k m x : ℕ) :
    (pads k m).countP (fun r => (vote E (bribe S r)).getD x false) =
      (pads k m).countP (fun r => (vote E r).getD x false) := by
  refine List.countP_congr fun r hr => ?_
  simp only [pads, List.mem_flatMap, List.mem_replicate] at hr
  obtain ⟨t, -, -, rfl⟩ := hr
  rfl

-- After the bribe of a cover of size `k`, `p` has `k + 1` approvals and every edge at most that.
private theorem feasible_of_cover {n k : ℕ} {E : List (ℕ × ℕ)} (S : Finset ℕ)
    (hSn : ∀ v ∈ S, v < n) (hSk : S.card = k) (hS : ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S) :
    ApprovalBriberyFeasible (election n k E) := by
  have hp : approvals ((roles n k E.length).map fun r => vote E (bribe S r)) E.length = k + 1 := by
    rw [approvals_map, roles, List.countP_append, List.countP_cons, countP_pads_bribe,
      countP_pads E k _ _ le_rfl, List.countP_map]
    have hv : ∀ u, (vote E (bribe S (.vertex u))).getD E.length false = decide (u ∈ S) := by
      intro u
      by_cases hu : u ∈ S
      · simp only [bribe, hu, ↓reduceIte, vote, decide_true]
        exact (getD_dummyVote E _).mpr rfl
      · rw [Bool.eq_iff_iff]
        simp only [bribe, hu, ↓reduceIte, vote, getD_vertexVote, decide_false,
          Bool.false_eq_true, iff_false]
        exact fun ⟨h, _⟩ => lt_irrefl _ h
    have hd : (vote E (bribe S .dummy)).getD E.length false = true := (getD_dummyVote E _).mpr rfl
    simp only [Function.comp_def, hv, countP_range_mem S hSn, hSk, hd, lt_irrefl, ↓reduceIte]
  refine ⟨(roles n k E.length).map fun r => vote E (bribe S r), ?_, ?_, ?_, ?_⟩
  · simp [election, votes_eq]
  · intro v hv
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hv
    exact length_vote E _
  · change ((votes n k E).zip _).countP _ ≤ k
    rw [votes_eq, List.zip_map', List.countP_map]
    calc _ ≤ (roles n k E.length).countP (fun r => decide (bribe S r ≠ r)) := by
          refine List.countP_mono_left fun r _ h => ?_
          simp only [Function.comp_apply, decide_eq_true_eq] at h ⊢
          exact fun h' => h (by rw [h'])
      _ = (List.range n).countP (fun u => decide (u ∈ S)) := by
          have h0 : (pads k E.length).countP (fun r => decide (bribe S r ≠ r)) = 0 := by
            refine List.countP_eq_zero.mpr fun r hr => ?_
            simp only [pads, List.mem_flatMap, List.mem_replicate] at hr
            obtain ⟨t, -, -, rfl⟩ := hr
            simp [bribe]
          rw [roles, List.countP_append, List.countP_cons, List.countP_map, h0]
          simp only [bribe, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, add_zero]
          refine List.countP_congr fun u _ => ?_
          by_cases hu : u ∈ S <;> simp [hu]
      _ = k := by rw [countP_range_mem S hSn, hSk]
  · intro x hx
    change approvals _ x ≤ approvals _ E.length
    rw [hp]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · rw [approvals_map, roles, List.countP_append, List.countP_cons, countP_pads_bribe,
        countP_pads E k _ _ le_rfl, ite_eq_left hx, List.countP_map]
      have hv : ∀ u, (vote E (bribe S (.vertex u))).getD x false =
          (decide (u ∉ S) && (decide (E[x].1 = u) || decide (E[x].2 = u))) := by
        intro u
        by_cases hu : u ∈ S
        · rw [Bool.eq_iff_iff]
          simp only [bribe, hu, ↓reduceIte, vote, getD_dummyVote, not_true_eq_false,
            decide_false, Bool.false_and, Bool.false_eq_true, iff_false]
          omega
        · rw [Bool.eq_iff_iff]
          simp only [bribe, hu, ↓reduceIte, vote, Bool.and_eq_true, decide_eq_true_eq,
            Bool.or_eq_true]
          rw [getD_vertexVote]
          exact ⟨fun ⟨_, h⟩ => ⟨not_false, h⟩, fun h => ⟨hx, h.2⟩⟩
      have h1 := countP_range_le_one (n := n) S (hS E[x] (List.getElem_mem hx))
      have hd : (vote E (bribe S .dummy)).getD x false = false := by
        rw [Bool.eq_false_iff]
        simp only [bribe, vote, ne_eq, getD_dummyVote]
        omega
      simp only [Function.comp_def, hv, hd, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    · rw [hp]

-- After at most `k` bribes some bribed voter approved each edge, and these voters name a cover.
private def owner (E : List (ℕ × ℕ)) : Role → ℕ
  | .vertex u => u
  | .dummy => 0
  | .pad t => (E.getD t (0, 0)).1

private theorem cover_of_feasible {n k : ℕ} {E : List (ℕ × ℕ)} (hk : k ≤ n)
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) (h : ApprovalBriberyFeasible (election n k E)) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S := by
  obtain ⟨V', hlen, -, hc, hwin⟩ := h
  change V'.length = (votes n k E).length at hlen
  change ((votes n k E).zip V').countP _ ≤ k at hc
  change ∀ x < E.length + 1, approvals V' x ≤ approvals V' E.length at hwin
  obtain ⟨W, hW, hown⟩ := exists_owners (vote E) (roles n k E.length) V'
    (by rw [hlen, votes_eq, List.length_map])
  rw [← votes_eq] at hW hown
  let S := (W.image (owner E)).filter (· < n)
  have hmem : ∀ w ∈ W, owner E w < n → owner E w ∈ S := fun w hw h =>
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, h⟩
  have hcov : ∀ t (ht : t < E.length), E[t].1 ∈ S ∨ E[t].2 ∈ S := by
    intro t ht
    have he := hE E[t] (List.getElem_mem ht)
    have h1 := countP_le_add_changes (fun v : List Bool => v.getD E.length false) _ _ hlen.symm
    have h2 := countP_le_add_changes' (fun v : List Bool => v.getD t false) _ _ hlen.symm
    have h3 := hwin t (by omega)
    have h4 := le_approvals_votes_edge (k := k) hE ht
    have h5 := approvals_votes_p n k E
    unfold approvals at h3 h4 h5
    obtain ⟨q, hq, hq'⟩ := List.countP_pos_iff.mp (show 0 < ((votes n k E).zip V').countP
      (fun q => decide (q.1 ≠ q.2) && q.1.getD t false) by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
    obtain ⟨w, hw, hqw⟩ := hown q hq hq'.1
    rw [hqw] at hq'
    cases w with
    | vertex u =>
      obtain ⟨_, hu⟩ := (getD_vertexVote E u t).mp hq'.2
      have hu' : E[t].1 = u ∨ E[t].2 = u := hu
      rcases hu' with hu | hu
      · exact Or.inl (hu ▸ hmem _ hw (by simp only [owner]; omega))
      · exact Or.inr (hu ▸ hmem _ hw (by simp only [owner]; omega))
    | dummy =>
      have := (getD_dummyVote E t).mp hq'.2
      omega
    | pad s =>
      obtain ⟨rfl, -⟩ := (getD_padVote E s t).mp hq'.2
      have ho : owner E (.pad t) = E[t].1 := by simp [owner, ht]
      exact Or.inl (ho ▸ hmem _ hw (by omega))
  have hS : S.card ≤ k :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (hW.trans hc))
  obtain ⟨U, hSU, hUn, hUk⟩ := Finset.exists_subsuperset_card_eq (s := S) (t := Finset.range n)
    (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2) hS (by simpa using hk)
  refine ⟨U, fun v hv => Finset.mem_range.mp (hUn hv), hUk, fun e he => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
  rcases hcov t ht with h | h
  exacts [Or.inl (hSU h), Or.inr (hSU h)]

private theorem feasible_election_iff {n k : ℕ} {E : List (ℕ × ℕ)} (hk : k ≤ n)
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    ApprovalBriberyFeasible (election n k E) ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S :=
  ⟨cover_of_feasible hk hE, fun ⟨S, hSn, hSk, hS⟩ => feasible_of_cover S hSn hSk hS⟩

-- A vertex cover of exactly `k` vertices of the graph given by the pair bits is a set of `k`
-- vertices meeting every edge read from the pair bits.
private theorem cover_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧
        ∀ e ∈ edgesOfBits n bits, e.1 ∈ S ∨ e.2 ∈ S := by
  constructor
  · rintro ⟨s, hs, hcov⟩
    refine ⟨s.map Fin.valEmbedding, fun v hv => ?_, by simpa using hs, fun e he => ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
      exact u.isLt
    · obtain ⟨h12, h2⟩ := edge_increasing he
      have hadj : (toGraph n bits).Adj ⟨e.1, h12.trans h2⟩ ⟨e.2, h2⟩ :=
        ⟨fun h => h12.ne (congrArg Fin.val h), (mem_edges hb h12 h2).mp he⟩
      rcases hcov hadj with h | h
      · exact Or.inl (Finset.mem_map.mpr ⟨_, h, rfl⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨_, h, rfl⟩)
  · rintro ⟨S, hSn, hSk, hS⟩
    refine ⟨Finset.univ.filter fun v : Fin n => v.val ∈ S, ?_, fun u v huv => ?_⟩
    · rw [← hSk, ← Finset.card_map Fin.valEmbedding]
      congr 1
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      exact ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v, hSn v hv⟩, hv, rfl⟩⟩
    · obtain ⟨hne, hb'⟩ := huv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact hS _ ((mem_edges hb h v.isLt).mpr hb')
      · rw [adjBits_comm] at hb'
        exact (hS _ ((mem_edges hb h u.isLt).mpr hb')).symm

/-! ### The reduction -/

private abbrev Graph := ℕ × List (ℕ × ℕ) × ℕ × ℕ

-- The instance without candidates, which is not well formed.
private def noInstance : ApprovalBriberyInstance := (0, [], 0, 0)

-- The library's polynomial-time map `cliqueToDensest` reads a VERTEX COVER string with a full
-- adjacency table as the vertex count, the edge list and the cover size.
private def instOf (x : List Bool) : ApprovalBriberyInstance :=
  match bitDecode (α := Graph) (cliqueToDensest x) with
  | some (n, E, k, _) => if k ≤ n then election n k E else noInstance
  | none => noInstance

private def reduce (x : List Bool) : List Bool := bitEncode (instOf x)

private theorem approvalBriberyDec_noInstance :
    approvalBriberyDec (bitEncode noInstance) = false := by
  simp [approvalBriberyDec, bitDecode_bitEncode, noInstance, WellFormed]

private theorem bitDecode_graph_nil : bitDecode (α := Graph) [] = none := rfl

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = approvalBriberyDec (reduce x) := by
  unfold reduce instOf vertexCoverDec
  cases hx : decodeKG x with
  | none =>
    rw [kgDec_of_decodeKG_eq_none hx]
    simp only [cliqueToDensest, hx, bitDecode_graph_nil]
    exact approvalBriberyDec_noInstance.symm
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, kgDec_encodeKG_eq_true]
    simp only [cliqueToDensest, decodeKG_encodeKG]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, ↓reduceIte, bitDecode_bitEncode, true_and]
      by_cases hk : k ≤ n
      · simp only [hk, ↓reduceIte, approvalBriberyDec, bitDecode_bitEncode, decide_eq_true_eq]
        rw [cover_iff hb, feasible_election_iff hk (fun e he => edge_increasing he)]
        exact ⟨fun h => ⟨wellFormed_election n k _, h⟩, fun h => h.2⟩
      · simp only [hk, ↓reduceIte, approvalBriberyDec_noInstance, Bool.false_eq_true, iff_false]
        rintro ⟨s, rfl, -⟩
        exact hk (by simpa using s.card_le_univ)
    · simp [hb, bitDecode_graph_nil, approvalBriberyDec_noInstance]

/-! ### Polynomial time -/

-- A field of the graph tuple read from the input, with a default for other inputs.
private def field {β : Type} (d : β) (g : Graph → β) (x : List Bool) : β :=
  (bitDecode (α := Graph) (cliqueToDensest x)).elim d g

private theorem polyField {β : Type} [BitstringEncoding β] (d : β) {g : Graph → β}
    (hg : PolyRaw g) : PolyRaw (field d g) := by
  have hc : PolyCanonical Graph :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable Graph :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_nat))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
  exact PolyRaw.of_bits (IsPolyTime.comp
    Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
    (PolyRaw.decodeElim hc hd hg d))

-- The vertex count and the cover size are written in unary in the input.
private theorem field_le (x : List Bool) :
    field 0 (fun t : Graph => t.1) x ≤ x.length ∧
      field 0 (fun t : Graph => t.2.2.1) x ≤ x.length := by
  unfold field
  cases hx : decodeKG x with
  | none => simp [cliqueToDensest, hx, bitDecode_graph_nil]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain rfl := decodeKG_eq_some_iff.mp hx
    simp only [cliqueToDensest, decodeKG_encodeKG]
    split_ifs
    · simp only [bitDecode_bitEncode, Option.elim_some, encodeKG, List.length_append,
        List.length_replicate, List.length_cons]
      omega
    · simp [bitDecode_graph_nil]

private theorem instOf_eq (x : List Bool) : instOf x =
    if field false (fun _ => true) x &&
        decide (field 0 (fun t : Graph => t.2.2.1) x < field 0 (fun t : Graph => t.1) x + 1) then
      election (field 0 (fun t : Graph => t.1) x) (field 0 (fun t : Graph => t.2.2.1) x)
        (field [] (fun t : Graph => t.2.1) x)
    else noInstance := by
  unfold instOf field
  cases bitDecode (α := Graph) (cliqueToDensest x) with
  | none => rfl
  | some t =>
    obtain ⟨n, E, k, c⟩ := t
    simp

private theorem polyInst : PolyRaw instOf := by
  have hN := polyField 0 (g := fun t : Graph => t.1) PolyRaw.fst
  have hE := polyField [] (g := fun t : Graph => t.2.1)
    (PolyRaw.comp (f := fun t : Graph => t.2) (g := fun q => q.1) PolyRaw.snd PolyRaw.fst)
  have hK := polyField 0 (g := fun t : Graph => t.2.2.1)
    (PolyRaw.comp (f := fun t : Graph => t.2) (g := fun q => q.2.1) PolyRaw.snd
      (PolyRaw.comp (f := fun q : List (ℕ × ℕ) × ℕ × ℕ => q.2) (g := fun q => q.1) PolyRaw.snd
        PolyRaw.fst))
  have hOk := polyField false (g := fun _ : Graph => true) (PolyRaw.const true)
  have hx (x : List Bool) : x.length ≤ (bitEncode x).length := PolyRaw.length_le_encode_list x
  have hp (p : List Bool × ℕ) : (bitEncode p.1).length ≤ (bitEncode p).length := by
    rw [PolyRaw.encode_pair, List.length_append, length_delimit]
    omega
  -- the voter of a vertex, the dummy voter and the pad voters
  have hvv : PolyRaw (fun p : List Bool × ℕ =>
      vertexVote (field [] (fun t : Graph => t.2.1) p.1) p.2) := by
    have hf : PolyRaw (fun r : (List Bool × ℕ) × (ℕ × ℕ) =>
        decide (r.2.1 = r.1.2) || decide (r.2.2 = r.1.2)) :=
      PolyRaw.boolOp (· || ·)
        (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
          (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
          (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) PolyRaw.natEq)
    exact (PolyRaw.append (PolyRaw.listMap (PolyRaw.comp PolyRaw.fst hE) hf)
      (PolyRaw.const [false])).congr fun p => rfl
  have hdv : PolyRaw (fun x => dummyVote (field [] (fun t : Graph => t.2.1) x)) :=
    (PolyRaw.append (PolyRaw.listMap (f := fun _ _ => false) hE (PolyRaw.const false))
      (PolyRaw.const [true])).congr fun x => rfl
  have hpv : PolyRaw (fun p : List Bool × ℕ =>
      padVote (field [] (fun t : Graph => t.2.1) p.1) p.2) := by
    have hf : PolyRaw (fun r : (List Bool × ℕ) × ((ℕ × ℕ) × ℕ) => decide (r.2.2 = r.1.2)) :=
      PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
        (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) PolyRaw.natEq
    exact (PolyRaw.append (PolyRaw.listMap
      (PolyRaw.comp (PolyRaw.comp PolyRaw.fst hE) PolyRaw.zipIdx) hf)
      (PolyRaw.const [false])).congr fun p => rfl
  have hverts : PolyRaw (fun x => (List.range (field 0 (fun t : Graph => t.1) x)).map
      (vertexVote (field [] (fun t : Graph => t.2.1) x))) :=
    PolyRaw.listMap (PolyRaw.range hN Polynomial.X
      (fun x => by simpa using (field_le x).1.trans (hx x))) hvv
  have hrep : PolyRaw (fun p : List Bool × ℕ =>
      List.replicate (field 0 (fun t : Graph => t.2.2.1) p.1)
        (padVote (field [] (fun t : Graph => t.2.1) p.1) p.2)) := by
    refine (PolyRaw.listMap (f := fun p _ => padVote (field [] (fun t : Graph => t.2.1) p.1) p.2)
      (PolyRaw.range (PolyRaw.comp PolyRaw.fst hK) Polynomial.X
        (fun p => by simpa using ((field_le p.1).2.trans (hx p.1)).trans (hp p)))
      (PolyRaw.comp PolyRaw.fst hpv)).congr fun p => ?_
    simp [List.map_const']
  have hpads : PolyRaw (fun x => (List.range (field [] (fun t : Graph => t.2.1) x).length).flatMap
      fun t => List.replicate (field 0 (fun t : Graph => t.2.2.1) x)
        (padVote (field [] (fun t : Graph => t.2.1) x) t)) :=
    PolyRaw.listFlatMap (PolyRaw.comp (f := field [] (fun t : Graph => t.2.1))
      (g := fun l : List (ℕ × ℕ) => List.range l.length) hE PolyRaw.rangeLength) hrep
  have hvotes : PolyRaw (fun x => votes (field 0 (fun t : Graph => t.1) x)
      (field 0 (fun t : Graph => t.2.2.1) x) (field [] (fun t : Graph => t.2.1) x)) :=
    (PolyRaw.append hverts (PolyRaw.cons hdv hpads)).congr fun x => rfl
  have hm := PolyRaw.comp hE PolyRaw.length
  refine (PolyRaw.ite
    (PolyRaw.boolOp (· && ·) hOk (PolyRaw.comp (PolyRaw.pair hK (PolyRaw.comp hN PolyRaw.succ))
      PolyRaw.natLt))
    (PolyRaw.pair (PolyRaw.comp hm PolyRaw.succ) (PolyRaw.pair hvotes (PolyRaw.pair hm hK)))
    (PolyRaw.const noInstance)).congr fun x => ?_
  rw [instOf_eq]
  rfl

private theorem polyReduce : IsPolyTime reduce :=
  IsPolyTime.comp (PolyRaw.isPolyTime polyInst) polyEncode

/-! ### SAT reduces to APPROVAL BRIBERY -/

/-- **SAT reduces to APPROVAL BRIBERY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Faliszewski, Hemaspaandra and Hemaspaandra (2009), Theorem
4.2. -/
public theorem satDec_polyManyOneRed_approvalBribery :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec approvalBriberyDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ApprovalBribery
