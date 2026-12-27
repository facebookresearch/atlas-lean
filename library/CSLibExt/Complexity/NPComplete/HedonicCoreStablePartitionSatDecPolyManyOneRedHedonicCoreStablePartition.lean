/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HedonicCoreStablePartitionDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to core stable partition existence in hedonic games

The reduction assigns a cycle of three players to each graph vertex. Core stability forces
one player in each cycle to join a color coalition. Adjacent vertices share an edge player
for each color, so their chosen colors must differ. Conversely, a proper 3-coloring gives
a stable partition. Composing this construction with the SAT reduction to 3-colorability
gives a polynomial-time many-one reduction on bitstrings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HedonicCoreStablePartition

open Cslib.Complexity.Karp

variable {α : Type*}

private def slot (v k : ℕ) : ℕ := 3 * v + k

private def endpoint (es : List (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := es.getD j (0, 0)

private def Incident (es : List (ℕ × ℕ)) (v j : ℕ) : Prop :=
  v = (endpoint es j).1 ∨ v = (endpoint es j).2

private instance instDecidableIncident (es : List (ℕ × ℕ)) (v j : ℕ) :
    Decidable (Incident es v j) := inferInstanceAs (Decidable (_ ∨ _))

-- The marker identifies the vertex and color even when the vertex is isolated.
private def colorPart (n : ℕ) (es : List (ℕ × ℕ)) (v k : ℕ) : List ℕ :=
  slot v 0 :: slot (n + v) k :: ((List.range es.length).filter (fun j =>
    decide (Incident es v j))).map (fun j => slot (n + n + j) k)

private def colors (f : ℕ → α) : List α := [f 0, f 1, f 2]

private theorem mem_colors {f : ℕ → α} {a : α} :
    a ∈ colors f ↔ ∃ k < 3, a = f k := by
  simp only [colors, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    interval_cases k <;> simp

private def centerRow (n : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) : List (List ℕ × ℕ) :=
  colors (fun k => (colorPart n es v k, 0)) ++
    [([slot v 0, slot v 1], 1), ([slot v 0, slot v 2], 2), ([slot v 0], 3)]

private def firstGuard (v : ℕ) : List (List ℕ × ℕ) :=
  [([slot v 1, slot v 2], 1), ([slot v 1, slot v 0], 2), ([slot v 1], 3)]

private def secondGuard (v : ℕ) : List (List ℕ × ℕ) :=
  [([slot v 2, slot v 0], 1), ([slot v 2, slot v 1], 2), ([slot v 2], 3)]

private def markerRow (n : ℕ) (es : List (ℕ × ℕ)) (v k : ℕ) : List (List ℕ × ℕ) :=
  [([slot (n + v) k], 0), (colorPart n es v k, 0)]

private def edgeRow (n : ℕ) (es : List (ℕ × ℕ)) (j k : ℕ) : List (List ℕ × ℕ) :=
  [([slot (n + n + j) k], 0), (colorPart n es (endpoint es j).1 k, 0),
    (colorPart n es (endpoint es j).2 k, 0)]

private def triples (n : ℕ) (f : ℕ → ℕ → α) : List α :=
  (List.range n).flatMap fun j => colors (f j)

private theorem triples_length (n : ℕ) (f : ℕ → ℕ → α) :
    (triples n f).length = 3 * n := by
  simp [triples, colors, List.length_flatMap, List.map_const', Nat.mul_comm]

private theorem triples_get (n : ℕ) (f : ℕ → ℕ → α) (d : α) {j k : ℕ}
    (hj : j < n) (hk : k < 3) : (triples n f).getD (slot j k) d = f j k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have eq : triples (n + 1) f = triples n f ++ colors (f n) := by
      simp [triples, List.range_succ]
    rw [eq]
    by_cases h : j < n
    · rw [List.getD_append _ _ _ _ (by rw [triples_length]; unfold slot; omega), ih h]
    · have : j = n := by omega
      subst j
      rw [List.getD_append_right _ _ _ _ (by rw [triples_length]; simp [slot]),
        triples_length, slot, Nat.add_sub_cancel_left]
      interval_cases k <;> rfl

private def coreRow (n : ℕ) (es : List (ℕ × ℕ)) (v k : ℕ) : List (List ℕ × ℕ) :=
  if k = 0 then centerRow n es v else if k = 1 then firstGuard v else secondGuard v

private def game (n : ℕ) (es : List (ℕ × ℕ)) : HedonicCoreStablePartitionInstance :=
  (slot (n + n + es.length) 0,
    (triples n (coreRow n es) ++ triples n (markerRow n es)) ++
      triples es.length (edgeRow n es))

private theorem listing_core {n : ℕ} {es : List (ℕ × ℕ)} {v k : ℕ}
    (hv : v < n) (hk : k < 3) : listing (game n es) (slot v k) = coreRow n es v k := by
  unfold listing game
  rw [List.getD_append _ _ _ _ (by simp [triples_length, slot]; omega),
    List.getD_append _ _ _ _ (by simp [triples_length, slot]; omega),
    triples_get _ _ _ hv hk]

private theorem listing_marker {n : ℕ} {es : List (ℕ × ℕ)} {v k : ℕ}
    (hv : v < n) (hk : k < 3) : listing (game n es) (slot (n + v) k) = markerRow n es v k := by
  unfold listing game
  rw [List.getD_append _ _ _ _ (by simp [triples_length, slot]; omega),
    List.getD_append_right _ _ _ _ (by simp [triples_length, slot]; omega), triples_length]
  have eq : slot (n + v) k - 3 * n = slot v k := by simp [slot]; omega
  rw [eq, triples_get _ _ _ hv hk]

private theorem listing_edge {n : ℕ} {es : List (ℕ × ℕ)} {j k : ℕ}
    (hj : j < es.length) (hk : k < 3) :
    listing (game n es) (slot (n + n + j) k) = edgeRow n es j k := by
  unfold listing game
  rw [List.getD_append_right _ _ _ _ (by simp [triples_length, slot]; omega)]
  have eq : slot (n + n + j) k -
      (triples n (coreRow n es) ++ triples n (markerRow n es)).length = slot j k := by
    simp [triples_length, slot]
    omega
  rw [eq, triples_get _ _ _ hj hk]

private theorem slot_inj {v w k l : ℕ} (hk : k < 3) (hl : l < 3)
    (h : slot v k = slot w l) : v = w ∧ k = l := by
  unfold slot at h
  omega

private theorem index_cases {n m p : ℕ} (hp : p < slot (n + n + m) 0) :
    (∃ v < n, ∃ k < 3, p = slot v k) ∨
    (∃ v < n, ∃ k < 3, p = slot (n + v) k) ∨
    (∃ j < m, ∃ k < 3, p = slot (n + n + j) k) := by
  have hk := Nat.mod_lt p (by decide : 0 < 3)
  have hp' : p = slot (p / 3) (p % 3) := by unfold slot; omega
  unfold slot at hp
  by_cases h : p / 3 < n
  · exact .inl ⟨_, h, _, hk, hp'⟩
  by_cases h' : p / 3 < n + n
  · have hq : n + (p / 3 - n) = p / 3 := by omega
    exact .inr (.inl ⟨p / 3 - n, by omega, p % 3, hk, hq.symm ▸ hp'⟩)
  · have hq : n + n + (p / 3 - (n + n)) = p / 3 := by omega
    exact .inr (.inr ⟨p / 3 - (n + n), by omega, p % 3, hk, hq.symm ▸ hp'⟩)

private theorem mem_colorPart {n : ℕ} {es : List (ℕ × ℕ)} {p v k : ℕ} :
    p ∈ (colorPart n es v k).toFinset ↔
      p = slot v 0 ∨ p = slot (n + v) k ∨
        ∃ j < es.length, Incident es v j ∧ p = slot (n + n + j) k := by
  simp only [List.mem_toFinset, colorPart, List.mem_cons, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  grind

private theorem colorPart_bound {n : ℕ} {es : List (ℕ × ℕ)} {p v k : ℕ}
    (hv : v < n) (hk : k < 3) (hp : p ∈ (colorPart n es v k).toFinset) :
    p < (game n es).1 := by
  rcases mem_colorPart.mp hp with rfl | rfl | ⟨j, hj, _, rfl⟩ <;>
    change _ < slot (n + n + es.length) 0 <;> unfold slot <;> omega

private theorem center_mem_colorPart {n : ℕ} {es : List (ℕ × ℕ)} {u v k : ℕ}
    (hv : v < n) (hu : u < n) (hk : k < 3) :
    slot u 0 ∈ (colorPart n es v k).toFinset ↔ u = v := by
  rw [mem_colorPart]
  constructor
  · rintro (h | h | ⟨j, _, _, h⟩)
    · exact (slot_inj (by decide) (by decide) h).1
    · have := (slot_inj (by decide) hk h).1
      omega
    · have := (slot_inj (by decide) hk h).1
      omega
  · rintro rfl
    exact .inl rfl

private theorem marker_mem_colorPart {n : ℕ} {es : List (ℕ × ℕ)} {u v k l : ℕ}
    (hu : u < n) (hv : v < n) (hk : k < 3) (hl : l < 3) :
    slot (n + u) k ∈ (colorPart n es v l).toFinset ↔ u = v ∧ k = l := by
  rw [mem_colorPart]
  constructor
  · rintro (h | h | ⟨j, _, _, h⟩)
    · have := (slot_inj hk (by decide) h).1
      omega
    · obtain ⟨h₁, h₂⟩ := slot_inj hk hl h
      exact ⟨by omega, h₂⟩
    · have := (slot_inj hk hl h).1
      omega
  · rintro ⟨rfl, rfl⟩
    exact .inr (.inl rfl)

private theorem guard_not_mem_colorPart {n : ℕ} {es : List (ℕ × ℕ)} {u v k l : ℕ}
    (hu : u < n) (hk : k < 3) (hl : l < 3) (hl₀ : l ≠ 0) :
    slot u l ∉ (colorPart n es v k).toFinset := by
  rw [mem_colorPart]
  rintro (h | h | ⟨j, _, _, h⟩)
  · exact hl₀ (slot_inj hl (by decide) h).2
  · have := (slot_inj hl hk h).1
    omega
  · have := (slot_inj hl hk h).1
    omega

private theorem edge_mem_colorPart {n : ℕ} {es : List (ℕ × ℕ)} {j v k l : ℕ}
    (hv : v < n) (hk : k < 3) (hl : l < 3) :
    slot (n + n + j) k ∈ (colorPart n es v l).toFinset ↔
      j < es.length ∧ Incident es v j ∧ k = l := by
  rw [mem_colorPart]
  constructor
  · rintro (h | h | ⟨i, hi, hv, h⟩)
    · have := (slot_inj hk (by decide) h).1
      omega
    · have := (slot_inj hk hl h).1
      omega
    · obtain ⟨h₁, h₂⟩ := slot_inj hk hl h
      obtain rfl : j = i := by omega
      exact ⟨hi, hv, h₂⟩
  · rintro ⟨hj, hv, rfl⟩
    exact .inr (.inr ⟨j, hj, hv, rfl⟩)

private theorem endpoint_mem {es : List (ℕ × ℕ)} {j : ℕ} (hj : j < es.length) :
    endpoint es j ∈ es := by
  rw [endpoint, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

private theorem colorPart_inj {n : ℕ} {es : List (ℕ × ℕ)} {u v k l : ℕ}
    (hu : u < n) (hv : v < n) (hk : k < 3) (hl : l < 3)
    (h : (colorPart n es u k).toFinset = (colorPart n es v l).toFinset) :
    u = v ∧ k = l := by
  apply (marker_mem_colorPart hu hv hk hl).1
  rw [← h]
  exact mem_colorPart.mpr (.inr (.inl rfl))

private theorem colorPart_ne_singleton {n : ℕ} {es : List (ℕ × ℕ)} {v k p : ℕ}
    (hv : v < n) (hk : k < 3) : (colorPart n es v k).toFinset ≠ {p} := by
  intro h
  have h₀ : slot v 0 ∈ ({p} : Finset ℕ) := h ▸ mem_colorPart.mpr (.inl rfl)
  have h₁ : slot (n + v) k ∈ ({p} : Finset ℕ) := h ▸ mem_colorPart.mpr (.inr (.inl rfl))
  have := (slot_inj (by decide) hk ((Finset.mem_singleton.mp h₀).trans
    (Finset.mem_singleton.mp h₁).symm)).1
  omega

private theorem colorPart_ne_local {n : ℕ} {es : List (ℕ × ℕ)} {v k : ℕ}
    (S : Finset ℕ) (hS : ∀ p ∈ S, p < 3 * n) :
    (colorPart n es v k).toFinset ≠ S := by
  intro h
  have hm : slot (n + v) k ∈ S := h ▸ mem_colorPart.mpr (.inr (.inl rfl))
  have := hS _ hm
  unfold slot at this
  omega

private theorem pair_ne_pair {a b c : ℕ} (hba : b ≠ a) (hbc : b ≠ c) :
    ({a, b} : Finset ℕ) ≠ {a, c} := by
  intro h
  have : b ∈ ({a, c} : Finset ℕ) := h ▸ (by simp : b ∈ ({a, b} : Finset ℕ))
  exact (Finset.mem_insert.mp this).elim hba (fun h => hbc (Finset.mem_singleton.mp h))

private theorem pair_ne_single {a b : ℕ} (hab : a ≠ b) :
    ({a, b} : Finset ℕ) ≠ {a} := by
  intro h
  have : b ∈ ({a} : Finset ℕ) := h ▸ (by simp : b ∈ ({a, b} : Finset ℕ))
  exact hab (Finset.mem_singleton.mp this).symm

private def GoodRow (N p : ℕ) (row : List (List ℕ × ℕ)) : Prop :=
  (∀ c ∈ row, p ∈ c.1 ∧ ∀ q ∈ c.1, q < N) ∧
    (row.map fun c => c.1.toFinset).Nodup ∧
    ∃ c ∈ row, c.1.toFinset = {p} ∧ ∀ c' ∈ row, c'.2 ≤ c.2

private theorem goodGuardRow {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    GoodRow N a [([a, b], 1), ([a, c], 2), ([a], 3)] := by
  refine ⟨?_, ?_, ([a], 3), by simp, by simp, ?_⟩
  · simp [ha, hb, hc]
  · simp [pair_ne_pair hab.symm hbc, pair_ne_single hab, pair_ne_single hac]
  · simp

private theorem goodCenterRow {n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ} (hv : v < n) :
    GoodRow (game n es).1 (slot v 0) (centerRow n es v) := by
  have hb (k : ℕ) (hk : k < 3) : slot v k < 3 * n := by
    unfold slot
    omega
  have localGood := goodGuardRow (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide))
    (by simp [slot]) (by simp [slot]) (by simp [slot])
  have hn (k : ℕ) (c : List ℕ × ℕ) (hc : c ∈ [([slot v 0, slot v 1], 1), ([slot v 0, slot v 2], 2),
        ([slot v 0], 3)]) : (colorPart n es v k).toFinset ≠ c.1.toFinset :=
    colorPart_ne_local _ fun q hq => (localGood.1 c hc).2 q (by simpa using hq)
  refine ⟨?_, ?_, ([slot v 0], 3), by simp [centerRow], by simp, ?_⟩
  · intro c hc
    rw [centerRow, List.mem_append, mem_colors] at hc
    rcases hc with ⟨k, hk, rfl⟩ | hc
    · refine ⟨by simp [colorPart], fun q hq => colorPart_bound hv hk (by simpa using hq)⟩
    · obtain ⟨hp, h⟩ := localGood.1 _ hc
      refine ⟨hp, fun q hq => ?_⟩
      have := h q hq
      change q < slot (n + n + es.length) 0
      unfold slot
      omega
  · rw [centerRow, List.map_append, List.nodup_append]
    refine ⟨?_, localGood.2.1, ?_⟩
    · have neq (k l : ℕ) (hk : k < 3) (hl : l < 3) (hkl : k ≠ l) :
          (colorPart n es v k).toFinset ≠ (colorPart n es v l).toFinset :=
        fun h => hkl (colorPart_inj hv hv hk hl h).2
      simp [colors, neq 0 1 (by decide) (by decide) (by decide),
        neq 0 2 (by decide) (by decide) (by decide),
        neq 1 2 (by decide) (by decide) (by decide)]
    · intro a ha b hb' hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb'
      obtain ⟨k, hk, rfl⟩ := mem_colors.mp hx
      exact hn k y hy hab
  · intro c hc
    rw [centerRow, List.mem_append, mem_colors] at hc
    rcases hc with ⟨_, _, rfl⟩ | hc
    · exact Nat.zero_le 3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> omega

private theorem game_wellFormed {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : WellFormed (game n es) := by
  refine ⟨by simp [game, triples_length, slot]; omega, ?_⟩
  intro p hp
  rcases index_cases hp with ⟨v, hv, k, hk, rfl⟩ |
    ⟨v, hv, k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩
  · change GoodRow _ _ _
    rw [listing_core hv hk]
    have hb (k : ℕ) (hk : k < 3) : slot v k < (game n es).1 := by
      change _ < slot (n + n + es.length) 0
      unfold slot
      omega
    have h01 : slot v 0 ≠ slot v 1 := by simp [slot]
    have h02 : slot v 0 ≠ slot v 2 := by simp [slot]
    have h12 : slot v 1 ≠ slot v 2 := by simp [slot]
    interval_cases k
    · exact goodCenterRow hv
    · simpa [coreRow, firstGuard] using
        goodGuardRow (hb 1 (by decide)) (hb 2 (by decide)) (hb 0 (by decide))
          h12 h01.symm h02.symm
    · simpa [coreRow, secondGuard] using
        goodGuardRow (hb 2 (by decide)) (hb 0 (by decide)) (hb 1 (by decide))
          h02.symm h12.symm h01
  · change GoodRow _ _ _
    rw [listing_marker hv hk]
    have hm : slot (n + v) k ∈ (colorPart n es v k).toFinset :=
      mem_colorPart.mpr (.inr (.inl rfl))
    have hbound := colorPart_bound hv hk hm
    refine ⟨?_, ?_, ([slot (n + v) k], 0), by simp [markerRow], by simp, ?_⟩
    · simp only [markerRow, List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl)
      · simp [hbound]
      · exact ⟨by simpa using hm, fun q hq => colorPart_bound hv hk (by simpa using hq)⟩
    · simp [markerRow, (colorPart_ne_singleton hv hk).symm]
    · simp [markerRow]
  · change GoodRow _ _ _
    rw [listing_edge hj hk]
    let e := endpoint es j
    obtain ⟨hu, hv, hne⟩ := he e (endpoint_mem hj)
    have hm (v : ℕ) (hv : Incident es v j) :
        slot (n + n + j) k ∈ (colorPart n es v k).toFinset :=
      mem_colorPart.mpr (.inr (.inr ⟨j, hj, hv, rfl⟩))
    have hbound := colorPart_bound hu hk (hm e.1 (.inl rfl))
    have hdiff : (colorPart n es e.1 k).toFinset ≠ (colorPart n es e.2 k).toFinset :=
      fun h => hne (colorPart_inj hu hv hk hk h).1
    change GoodRow _ _ [_, (colorPart n es e.1 k, 0), (colorPart n es e.2 k, 0)]
    refine ⟨?_, ?_, ([slot (n + n + j) k], 0), by simp, by simp, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl | rfl)
      · simp [hbound]
      · exact ⟨by simpa using hm e.1 (.inl rfl),
          fun q hq => colorPart_bound hu hk (by simpa using hq)⟩
      · exact ⟨by simpa using hm e.2 (.inr rfl),
          fun q hq => colorPart_bound hv hk (by simpa using hq)⟩
    · simp [hdiff, (colorPart_ne_singleton hu hk).symm, (colorPart_ne_singleton hv hk).symm]
    · simp

private abbrev Partition (i : HedonicCoreStablePartitionInstance) :=
  Finpartition (Finset.univ : Finset (Fin i.1))

private def ranked (i : HedonicCoreStablePartitionInstance) (p : ℕ) (S : Finset ℕ) (r : ℕ) :
    Prop :=
  (S, r) ∈ (listing i p).map fun c => (c.1.toFinset, c.2)

private theorem ranked_iff {i : HedonicCoreStablePartitionInstance} {p r : ℕ} {S : Finset ℕ} :
    ranked i p S r ↔ ∃ c ∈ listing i p, c.1.toFinset = S ∧ c.2 = r := by
  simp [ranked, List.mem_map]

private theorem rank_unique {i : HedonicCoreStablePartitionInstance}
    {p a b : ℕ} {S : Finset ℕ} (hw : WellFormed i) (hp : p < i.1)
    (ha : ranked i p S a) (hb : ranked i p S b) : a = b := by
  obtain ⟨x, hx, hsx, rfl⟩ := ranked_iff.mp ha
  obtain ⟨y, hy, hsy, rfl⟩ := ranked_iff.mp hb
  have hd := (hw.2 p hp).2.1
  have hi := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hd)).mp hd
  exact congrArg Prod.snd (hi x hx y hy (hsx.trans hsy.symm))

private def assigned {i : HedonicCoreStablePartitionInstance} (P : Partition i) (p : Fin i.1) :
    Finset ℕ := (P.part p).image Fin.val

private theorem mem_image_val {N : ℕ} {p : Fin N} {S : Finset (Fin N)} :
    p.val ∈ S.image Fin.val ↔ p ∈ S := by
  constructor
  · intro h
    obtain ⟨q, hq, hval⟩ := Finset.mem_image.mp h
    exact Fin.ext hval ▸ hq
  · intro h
    exact Finset.mem_image.mpr ⟨p, h, rfl⟩

private theorem mem_assigned {i : HedonicCoreStablePartitionInstance} (P : Partition i)
    (p : Fin i.1) : p.val ∈ assigned P p :=
  mem_image_val.mpr (P.mem_part (Finset.mem_univ p))

private theorem assigned_eq {i : HedonicCoreStablePartitionInstance} (P : Partition i)
    {p q : Fin i.1} (h : q.val ∈ assigned P p) : assigned P q = assigned P p := by
  unfold assigned at *
  rw [(P.mem_part_iff_part_eq_part (Finset.mem_univ q) (Finset.mem_univ p)).mp
    (mem_image_val.mp h)]

private def liftSet (N : ℕ) (S : Finset ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun p => p.val ∈ S

private theorem image_liftSet {N : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p < N) :
    (liftSet N S).image Fin.val = S := by
  ext q
  simp only [liftSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun h => ⟨⟨q, hS q h⟩, h, rfl⟩⟩

private theorem prefers_iff_ranked {i : HedonicCoreStablePartitionInstance} {p : Fin i.1}
    {S T : Finset (Fin i.1)} :
    Prefers i p S T ↔ ∃ r, ranked i p.val (S.image Fin.val) r ∧
      ∀ t, ranked i p.val (T.image Fin.val) t → r < t := by
  constructor
  · rintro ⟨c, hc, he, h⟩
    refine ⟨c.2, ranked_iff.mpr ⟨c, hc, he, rfl⟩, ?_⟩
    rintro t ht
    obtain ⟨d, hd, het, rfl⟩ := ranked_iff.mp ht
    exact h d hd het
  · rintro ⟨r, hr, h⟩
    obtain ⟨c, hc, he, rfl⟩ := ranked_iff.mp hr
    exact ⟨c, hc, he, fun d hd het => h _ (ranked_iff.mpr ⟨d, hd, het, rfl⟩)⟩

private theorem assigned_ranked {i : HedonicCoreStablePartitionInstance} {P : Partition i}
    (hw : WellFormed i) (hs : IsCoreStable i P) (p : Fin i.1) :
    ∃ r, ranked i p.val (assigned P p) r := by
  by_contra! h
  obtain ⟨c, hc, he, _⟩ := (hw.2 p.val p.isLt).2.2
  obtain ⟨q, hq, hn⟩ := hs {p} (Finset.singleton_nonempty p)
  obtain rfl := Finset.mem_singleton.mp hq
  apply hn
  rw [prefers_iff_ranked, Finset.image_singleton]
  exact ⟨c.2, ranked_iff.mpr ⟨c, hc, he, rfl⟩, fun t ht => (h t ht).elim⟩

private theorem blocks {i : HedonicCoreStablePartitionInstance} {P : Partition i}
    (hw : WellFormed i) (hs : IsCoreStable i P) {S : Finset ℕ} (hne : S.Nonempty)
    (hb : ∀ p ∈ S, p < i.1)
    (h : ∀ p : Fin i.1, p.val ∈ S → ∃ r t, r < t ∧
      ranked i p.val S r ∧ ranked i p.val (assigned P p) t) : False := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hp, hnot⟩ := hs (liftSet i.1 S) ⟨⟨x, hb x hx⟩, by simpa [liftSet]⟩
  obtain ⟨r, t, hlt, hr, ht⟩ := h p (by simpa [liftSet] using hp)
  apply hnot
  rw [prefers_iff_ranked, image_liftSet hb]
  exact ⟨r, hr, fun t' ht' => (rank_unique hw p.isLt ht ht') ▸ hlt⟩

-- Without a color coalition the three local players have a cyclic preference over pairs.
private theorem center_has_color {n : ℕ} {es : List (ℕ × ℕ)} {P : Partition (game n es)}
    (hw : WellFormed (game n es)) (hs : IsCoreStable (game n es) P)
    {v : ℕ} (hv : v < n) :
    ∃ k < 3, ∃ h : slot v 0 < (game n es).1,
      assigned P ⟨slot v 0, h⟩ = (colorPart n es v k).toFinset := by
  let N := (game n es).1
  have bd (k : ℕ) (hk : k < 3) : slot v k < N := by
    change _ < slot (n + n + es.length) 0
    unfold slot
    omega
  let a : Fin N := ⟨slot v 0, bd 0 (by decide)⟩
  let b : Fin N := ⟨slot v 1, bd 1 (by decide)⟩
  let c : Fin N := ⟨slot v 2, bd 2 (by decide)⟩
  have hab : a.val ≠ b.val := by simp [a, b, slot]
  have hac : a.val ≠ c.val := by simp [a, c, slot]
  have hbc : b.val ≠ c.val := by simp [b, c, slot]
  have ra (S : Finset ℕ) (r : ℕ) : ranked (game n es) a.val S r ↔
      (∃ k < 3, S = (colorPart n es v k).toFinset ∧ r = 0) ∨
      (S = {a.val, b.val} ∧ r = 1) ∨ (S = {a.val, c.val} ∧ r = 2) ∨
      (S = {a.val} ∧ r = 3) := by
    change ranked (game n es) (slot v 0) S r ↔ _
    unfold ranked
    rw [listing_core hv (by decide : 0 < 3)]
    have hcol : (S, r) ∈ (colors fun k => ((colorPart n es v k).toFinset, 0)) ↔
        ∃ k < 3, S = (colorPart n es v k).toFinset ∧ r = 0 := by
      simp only [mem_colors, Prod.mk.injEq]
    have hmap : (colors fun k => (colorPart n es v k, 0)).map
        (fun (e : List ℕ × ℕ) => (e.1.toFinset, e.2)) =
          colors fun k => ((colorPart n es v k).toFinset, 0) := rfl
    simp [coreRow, centerRow, hmap, hcol, a, b, c, List.toFinset_cons]
  have rb (S : Finset ℕ) (r : ℕ) : ranked (game n es) b.val S r ↔
      (S = {b.val, c.val} ∧ r = 1) ∨ (S = {a.val, b.val} ∧ r = 2) ∨
      (S = {b.val} ∧ r = 3) := by
    unfold ranked
    rw [listing_core hv (by decide : 1 < 3)]
    simp [coreRow, firstGuard, a, b, c, List.toFinset_cons,
      Finset.pair_comm (slot v 1) (slot v 0)]
  have rc (S : Finset ℕ) (r : ℕ) : ranked (game n es) c.val S r ↔
      (S = {a.val, c.val} ∧ r = 1) ∨ (S = {b.val, c.val} ∧ r = 2) ∨
      (S = {c.val} ∧ r = 3) := by
    unfold ranked
    rw [listing_core hv (by decide : 2 < 3)]
    simp [coreRow, secondGuard, a, b, c, List.toFinset_cons,
      Finset.pair_comm (slot v 2) (slot v 0), Finset.pair_comm (slot v 2) (slot v 1)]
  have obstruct (p q : Fin N) {r₁ r₂ t₁ t₂ : ℕ}
      (h₁ : r₁ < t₁) (h₂ : r₂ < t₂)
      (hp : ranked (game n es) p.val {p.val, q.val} r₁)
      (hq : ranked (game n es) q.val {p.val, q.val} r₂)
      (htp : ranked (game n es) p.val (assigned P p) t₁)
      (htq : ranked (game n es) q.val (assigned P q) t₂) : False := by
    apply blocks hw hs (S := {p.val, q.val}) (by simp) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact p.isLt
      · obtain rfl := Finset.mem_singleton.mp hz
        exact q.isLt)
    intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · obtain rfl : z = p := Fin.ext hz
      exact ⟨_, _, h₁, hp, htp⟩
    · obtain rfl : z = q := Fin.ext (Finset.mem_singleton.mp hz)
      exact ⟨_, _, h₂, hq, htq⟩
  have rank_ab := (ra {a.val, b.val} 1).mpr (.inr (.inl ⟨rfl, rfl⟩))
  have rank_ba := (rb {a.val, b.val} 2).mpr (.inr (.inl ⟨rfl, rfl⟩))
  have rank_ac := (ra {a.val, c.val} 2).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have rank_ca := (rc {a.val, c.val} 1).mpr (.inl ⟨rfl, rfl⟩)
  have rank_bc := (rb {b.val, c.val} 1).mpr (.inl ⟨rfl, rfl⟩)
  have rank_cb := (rc {b.val, c.val} 2).mpr (.inr (.inl ⟨rfl, rfl⟩))
  obtain ⟨r, hr⟩ := assigned_ranked hw hs a
  obtain ⟨t, ht⟩ := assigned_ranked hw hs b
  obtain ⟨u, hu⟩ := assigned_ranked hw hs c
  rcases (ra _ _).mp hr with ⟨k, hk, h, _⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · exact ⟨k, hk, a.isLt, h⟩
  · exfalso
    have hb : assigned P b = {a.val, b.val} := (assigned_eq P (by simp [ha])).trans ha
    have htb : t = 2 := rank_unique hw b.isLt ht (hb ▸ rank_ba)
    have hca : a.val ∉ assigned P c := fun hm => by
      have hh := (assigned_eq P hm).symm
      rw [ha] at hh
      simpa [hh, hac.symm, hbc.symm] using mem_assigned P c
    have hcb : b.val ∉ assigned P c := fun hm => by
      have hh := (assigned_eq P hm).symm
      rw [hb] at hh
      simpa [hh, hac.symm, hbc.symm] using mem_assigned P c
    have huc : u = 3 := by
      rcases (rc _ _).mp hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact (hca (by simp [h])).elim
      · exact (hcb (by simp [h])).elim
      · exact h
    exact obstruct b c (by omega) (by omega) rank_bc rank_cb ht hu
  · exfalso
    have hc : assigned P c = {a.val, c.val} := (assigned_eq P (by simp [ha])).trans ha
    have hba : a.val ∉ assigned P b := fun hm => by
      have hh := (assigned_eq P hm).symm
      rw [ha] at hh
      simpa [hh, hab.symm, hbc] using mem_assigned P b
    have hbc' : c.val ∉ assigned P b := fun hm => by
      have hh := (assigned_eq P hm).symm
      rw [hc] at hh
      simpa [hh, hab.symm, hbc] using mem_assigned P b
    have htb : t = 3 := by
      rcases (rb _ _).mp ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact (hbc' (by simp [h])).elim
      · exact (hba (by simp [h])).elim
      · exact h
    exact obstruct a b (by decide) (by omega) rank_ab rank_ba hr ht
  · exfalso
    have no_a {p : Fin N} (hp : p.val ≠ a.val) :
        a.val ∉ assigned P p := fun hm => by
      have hh := (assigned_eq P hm).symm
      rw [ha] at hh
      simpa [hh, hp] using mem_assigned P p
    rcases (rb _ _).mp ht with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨_, rfl⟩
    · have hc : assigned P c = {b.val, c.val} := (assigned_eq P (by simp [hb])).trans hb
      have huc : u = 2 := rank_unique hw c.isLt hu (hc ▸ rank_cb)
      exact obstruct a c (by decide) (by omega) rank_ac rank_ca hr hu
    · exact no_a hab.symm (by simp [hb])
    · exact obstruct a b (by decide) (by decide) rank_ab rank_ba hr ht

private theorem proper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (heBound : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hw : WellFormed (game n es)) (h : HedonicCoreStablePartitionFeasible (game n es)) :
    ∃ f, ColProper f es := by
  classical
  obtain ⟨P, hP⟩ := h
  have chooseColor (v : ℕ) : ∃ k : Fin 3, v < n → ∃ h : slot v 0 < (game n es).1,
      assigned P ⟨slot v 0, h⟩ = (colorPart n es v k.val).toFinset := by
    by_cases hv : v < n
    · obtain ⟨k, hk, h, he⟩ := center_has_color hw hP hv
      exact ⟨⟨k, hk⟩, fun _ => ⟨h, he⟩⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose f hf using chooseColor
  refine ⟨f, ?_⟩
  intro e he heq
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp he
  have hje : endpoint es j = e := by rw [endpoint, List.getD_eq_getElem _ _ hj, hget]
  have hn (k : ℕ) (hk : k < 3) : slot (n + n + j) k < (game n es).1 := by
    change _ < slot (n + n + es.length) 0
    unfold slot
    omega
  obtain ⟨hu, hv, hne⟩ := heBound e he
  obtain ⟨ha, hA⟩ := hf e.1 hu
  obtain ⟨hc, hC⟩ := hf e.2 hv
  let a : Fin (game n es).1 := ⟨slot e.1 0, ha⟩
  let c : Fin (game n es).1 := ⟨slot e.2 0, hc⟩
  let t : Fin (game n es).1 := ⟨slot (n + n + j) (f e.1).val, hn _ (f e.1).isLt⟩
  have hta : t.val ∈ assigned P a := by
    rw [hA]
    exact mem_colorPart.mpr (.inr (.inr ⟨j, hj, by simp [Incident, hje], rfl⟩))
  have htc : t.val ∈ assigned P c := by
    rw [hC, ← heq]
    exact mem_colorPart.mpr (.inr (.inr ⟨j, hj, by simp [Incident, hje], rfl⟩))
  have same := (assigned_eq P hta).symm.trans (assigned_eq P htc)
  rw [hA, hC, ← heq] at same
  exact hne (colorPart_inj hu hv (f e.1).isLt (f e.1).isLt same).1

-- A proper coloring gives disjoint color coalitions. Pair the two guards at each vertex
-- and put every unused marker and edge player in its singleton.
private theorem feasible_of_proper {n : ℕ} {es : List (ℕ × ℕ)}
    {f : ℕ → Fin 3} (hf : ColProper f es) : HedonicCoreStablePartitionFeasible (game n es) := by
  classical
  let i := game n es
  let main (v : ℕ) : Finset ℕ := (colorPart n es v (f v).val).toFinset
  let guards (v : ℕ) : Finset ℕ := {slot v 1, slot v 2}
  let Active (S : Finset ℕ) : Prop := ∃ v < n, S = main v ∨ S = guards v
  let Chosen (S : Finset ℕ) : Prop :=
    Active S ∨ ∃ p, S = {p} ∧ ∀ T, Active T → p ∉ T
  have mainUnique {u v p : ℕ} (hu : u < n) (hv : v < n)
      (hpu : p ∈ main u) (hpv : p ∈ main v) : u = v := by
    have b := colorPart_bound hu (f u).isLt hpu
    rcases index_cases b with ⟨w, hw, l, hl, rfl⟩ |
      ⟨w, hw, l, hl, rfl⟩ | ⟨j, hj, l, hl, rfl⟩
    · by_cases hl₀ : l = 0
      · subst l
        exact ((center_mem_colorPart hu hw (f u).isLt).mp hpu).symm.trans
          ((center_mem_colorPart hv hw (f v).isLt).mp hpv)
      · exact (guard_not_mem_colorPart hw (f u).isLt hl hl₀ hpu).elim
    · exact ((marker_mem_colorPart hw hu hl (f u).isLt).mp hpu).1.symm.trans
        ((marker_mem_colorPart hw hv hl (f v).isLt).mp hpv).1
    · obtain ⟨_, hju, hlu⟩ := (edge_mem_colorPart hu hl (f u).isLt).mp hpu
      obtain ⟨_, hjv, hlv⟩ := (edge_mem_colorPart hv hl (f v).isLt).mp hpv
      have hsame : f u = f v := Fin.ext (hlu.symm.trans hlv)
      unfold Incident at hju hjv
      have hproper := hf _ (endpoint_mem hj)
      rcases hju with rfl | rfl <;> rcases hjv with h | h <;>
        first | exact h.symm | exact (hproper (by simpa [h] using hsame)).elim |
          exact (hproper (by simpa [h] using hsame.symm)).elim
  have guardIndex {v p : ℕ} (hp : p ∈ guards v) :
      ∃ k < 3, k ≠ 0 ∧ p = slot v k := by
    simp only [guards, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨2, by decide, by decide, rfl⟩
  have mainGuard {u v p : ℕ} (hv : v < n) (hp : p ∈ guards v) : p ∉ main u := by
    obtain ⟨k, hk, hne, rfl⟩ := guardIndex hp
    exact guard_not_mem_colorPart hv (f u).isLt hk hne
  have activeUnique {S T : Finset ℕ} {p : ℕ} (hS : Active S) (hT : Active T)
      (hpS : p ∈ S) (hpT : p ∈ T) : S = T := by
    obtain ⟨u, hu, rfl | rfl⟩ := hS
    all_goals obtain ⟨v, hv, rfl | rfl⟩ := hT
    · rw [mainUnique hu hv hpS hpT]
    · exact (mainGuard hv hpT hpS).elim
    · exact (mainGuard hu hpS hpT).elim
    · obtain ⟨k, hk, _, h₁⟩ := guardIndex hpS
      obtain ⟨l, hl, _, h₂⟩ := guardIndex hpT
      rw [(slot_inj hk hl (h₁.symm.trans h₂)).1]
  have chosenUnique {S T : Finset ℕ} {p : ℕ} (hS : Chosen S) (hT : Chosen T)
      (hpS : p ∈ S) (hpT : p ∈ T) : S = T := by
    rcases hS with hS | ⟨q, rfl, hq⟩
    · rcases hT with hT | ⟨q, rfl, hq⟩
      · exact activeUnique hS hT hpS hpT
      · obtain rfl := Finset.mem_singleton.mp hpT
        exact (hq S hS hpS).elim
    · obtain rfl := Finset.mem_singleton.mp hpS
      rcases hT with hT | ⟨q, rfl, _⟩
      · exact (hq T hT hpT).elim
      · obtain rfl := Finset.mem_singleton.mp hpT
        rfl
  have chosenCover (p : Fin i.1) : ∃ S, Chosen S ∧ p.val ∈ S ∧ ∀ q ∈ S, q < i.1 := by
    by_cases h : ∃ S, Active S ∧ p.val ∈ S
    · obtain ⟨S, ⟨v, hv, rfl | rfl⟩, hp⟩ := h
      · exact ⟨_, .inl ⟨v, hv, .inl rfl⟩, hp, fun q hq =>
          colorPart_bound hv (f v).isLt hq⟩
      · refine ⟨_, .inl ⟨v, hv, .inr rfl⟩, hp, ?_⟩
        intro q hq
        obtain ⟨k, hk, _, rfl⟩ := guardIndex hq
        change _ < slot (n + n + es.length) 0
        unfold slot
        omega
    · exact ⟨{p.val}, .inr ⟨_, rfl, fun S hS hp => h ⟨S, hS, hp⟩⟩, by simp,
        fun q hq => (Finset.mem_singleton.mp hq).symm ▸ p.isLt⟩
  let ps : Finset (Finset (Fin i.1)) := (Finset.powerset Finset.univ).filter fun S =>
    Chosen (S.image Fin.val)
  have mem_ps {S : Finset (Fin i.1)} : S ∈ ps ↔ Chosen (S.image Fin.val) := by
    simp [ps]
  have cov (p : Fin i.1) : ∃! S, S ∈ ps ∧ p ∈ S := by
    obtain ⟨S, hS, hp, hb⟩ := chosenCover p
    refine ⟨liftSet i.1 S, ⟨mem_ps.mpr (by rwa [image_liftSet hb]), by simpa [liftSet]⟩, ?_⟩
    rintro T ⟨hT, hpT⟩
    have h := chosenUnique (mem_ps.mp hT) hS (mem_image_val.mpr hpT) hp
    ext q
    rw [← mem_image_val, h]
    simp [liftSet]
  have noEmpty : ∅ ∉ ps := by
    simp only [mem_ps, Finset.image_empty]
    rintro (⟨v, hv, h | h⟩ | ⟨x, h, _⟩)
    · have hm : slot v 0 ∈ main v := mem_colorPart.mpr (.inl rfl)
      exact Finset.notMem_empty _ (h.symm ▸ hm)
    · have hm : slot v 1 ∈ guards v := by simp [guards]
      exact Finset.notMem_empty _ (h.symm ▸ hm)
    · exact Finset.empty_ne_singleton x h
  let P : Partition i :=
    Finpartition.ofExistsUnique ps (fun _ _ => Finset.subset_univ _) (fun p _ => cov p) noEmpty
  have chosenAt (p : Fin i.1) : Chosen (assigned P p) := by
    obtain ⟨S, ⟨hS, hp⟩, _⟩ := cov p
    have hpart : P.part p = S := Finpartition.part_eq_of_mem P (by exact hS) hp
    simpa only [assigned, hpart] using mem_ps.mp hS
  have centerTop (v : ℕ) (hv : v < n) (p : Fin i.1) (hp : p.val = slot v 0) :
      ranked i p.val (assigned P p) 0 := by
    have heq : assigned P p = main v := chosenUnique (chosenAt p)
      (.inl ⟨v, hv, .inl rfl⟩) (mem_assigned P p)
      (by rw [hp]; exact mem_colorPart.mpr (.inl rfl))
    rw [hp, heq, ranked_iff, listing_core hv (by decide : 0 < 3)]
    exact ⟨(colorPart n es v (f v).val, 0),
      List.mem_append_left _ (mem_colors.mpr ⟨_, (f v).isLt, rfl⟩), rfl, rfl⟩
  have guardPart (v : ℕ) (hv : v < n) (p : Fin i.1) (hp : p.val ∈ guards v) :
      assigned P p = guards v :=
    chosenUnique (chosenAt p) (.inl ⟨v, hv, .inr rfl⟩) (mem_assigned P p) hp
  refine ⟨P, ?_⟩
  intro S hS
  by_contra! h
  have noTop (p : Fin i.1) (hp : p.val ∈ S.image Fin.val)
      (hrt : ranked i p.val (assigned P p) 0) : False := by
    obtain ⟨r, _, hr⟩ := prefers_iff_ranked.mp (h p (mem_image_val.mp hp))
    exact Nat.not_lt_zero _ (hr _ hrt)
  obtain ⟨p, hp⟩ := hS
  have hmem := mem_assigned P p
  rcases index_cases p.isLt with ⟨v, hv, k, hk, hpk⟩ |
    ⟨v, hv, k, hk, hpk⟩ | ⟨j, hj, k, hk, hpk⟩
  · interval_cases k
    · exact noTop p (mem_image_val.mpr hp) (centerTop v hv p hpk)
    · have heq := guardPart v hv p (by simp [guards, hpk])
      obtain ⟨r, hr, hlt⟩ := prefers_iff_ranked.mp (h p hp)
      have ht : ranked i p.val (assigned P p) 1 := by
        rw [hpk, heq, ranked_iff, listing_core hv (by decide : 1 < 3)]
        exact ⟨([slot v 1, slot v 2], 1), by simp [coreRow, firstGuard],
          by simp [guards, List.toFinset_cons], rfl⟩
      have hlt' := hlt 1 ht
      rw [hpk, ranked_iff, listing_core hv (by decide : 1 < 3)] at hr
      simp [coreRow, firstGuard] at hr
      grind
    · have heq := guardPart v hv p (by simp [guards, hpk])
      obtain ⟨r, hr, hlt⟩ := prefers_iff_ranked.mp (h p hp)
      have ht : ranked i p.val (assigned P p) 2 := by
        rw [hpk, heq, ranked_iff, listing_core hv (by decide : 2 < 3)]
        exact ⟨([slot v 2, slot v 1], 2), by simp [coreRow, secondGuard], by
          simp [guards, List.toFinset_cons, Finset.pair_comm (slot v 2) (slot v 1)], rfl⟩
      have hlt' := hlt 2 ht
      rw [hpk, ranked_iff, listing_core hv (by decide : 2 < 3)] at hr
      obtain ⟨e, he, heS, her⟩ := hr
      have alternatives : e = ([slot v 2, slot v 0], 1) ∨ e = ([slot v 2, slot v 1], 2) ∨
          e = ([slot v 2], 3) := by simpa [coreRow, secondGuard] using he
      rcases alternatives with rfl | rfl | rfl
      · have ha : slot v 0 < i.1 := by
          change _ < slot (n + n + es.length) 0
          unfold slot
          omega
        let a : Fin i.1 := ⟨slot v 0, ha⟩
        exact noTop a (by rw [← heS]; simp [a, List.toFinset_cons]) (centerTop v hv a rfl)
      · simp at her
        omega
      · simp at her
        omega
  · apply noTop p (mem_image_val.mpr hp)
    rw [hpk, ranked_iff, listing_marker hv hk]
    rcases chosenAt p with ⟨u, hu, hE | hE⟩ | ⟨x, hE, _⟩
    · have hm : slot (n + v) k ∈ main u := by simpa [hE, hpk] using hmem
      obtain ⟨rfl, hcolor⟩ := (marker_mem_colorPart hv hu hk (f u).isLt).mp hm
      exact ⟨(colorPart n es v k, 0), by simp [markerRow], by simp [hE, main, hcolor], rfl⟩
    · have hm : slot (n + v) k ∈ guards u := by simpa [hE, hpk] using hmem
      obtain ⟨l, hl, _, heq⟩ := guardIndex hm
      have := (slot_inj hk hl heq).1
      omega
    · have hx : p.val = x := by simpa [hE] using hmem
      exact ⟨([slot (n + v) k], 0), by simp [markerRow], by simp [hE, ← hx, hpk], rfl⟩
  · apply noTop p (mem_image_val.mpr hp)
    rw [hpk, ranked_iff, listing_edge hj hk]
    rcases chosenAt p with ⟨u, hu, hE | hE⟩ | ⟨x, hE, _⟩
    · have hm : slot (n + n + j) k ∈ main u := by simpa [hE, hpk] using hmem
      obtain ⟨_, hi, hcolor⟩ := (edge_mem_colorPart hu hk (f u).isLt).mp hm
      rcases hi with h₁ | h₂
      · exact ⟨(colorPart n es (endpoint es j).1 k, 0), by simp [edgeRow],
          by simp [hE, main, ← h₁, hcolor], rfl⟩
      · exact ⟨(colorPart n es (endpoint es j).2 k, 0), by simp [edgeRow],
          by simp [hE, main, ← h₂, hcolor], rfl⟩
    · have hm : slot (n + n + j) k ∈ guards u := by simpa [hE, hpk] using hmem
      obtain ⟨l, hl, _, heq⟩ := guardIndex hm
      have := (slot_inj hk hl heq).1
      omega
    · have hx : p.val = x := by simpa [hE] using hmem
      exact ⟨([slot (n + n + j) k], 0), by simp [edgeRow], by simp [hE, ← hx, hpk], rfl⟩

open BitstringEncoding ComplexityTheory
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Computability (encodeNat decodeNat)
open Polynomial (X eval)

-- If the cursor decreases by one, the reservation decreases by at least the length
-- of the next record. Checking the resulting size also bounds the step on arbitrary words.
private def reserve (q : Polynomial ℕ) (g t : Bits) : Bits :=
  let m := (delimit g ++ t).length
  List.replicate (m * q.eval (m + 1)) false

private theorem polyReserve (q : Polynomial ℕ) {g t : Bits → Bits}
    (hg : IsPolyTime g) (ht : IsPolyTime t) :
    IsPolyTime (fun x => reserve q (g x) (t x)) := by
  convert (polyPack hg ht).comp (polySize (X * q.comp (X + 1))) using 2 with x
  unfold reserve
  change List.replicate (_ * q.eval (_ + 1)) false =
    List.replicate ((X * q.comp (X + 1)).eval (delimit (g x) ++ t x).length) false
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]

private def buffer (q : Polynomial ℕ) (g t out : Bits) : Bits :=
  delimit g ++ (delimit t ++ (delimit (reserve q g t) ++ out))

private def cursor (s : Bits) : Bits := firstFrame (afterFrame s)
private def output (s : Bits) : Bits := afterFrame (afterFrame (afterFrame s))

private theorem polyCursor : IsPolyTime cursor := polyAfterFrame.comp polyFirstFrame

private def candidate (q : Polynomial ℕ) (emit : Bits → ℕ → Bits) (s : Bits) : Bits :=
  buffer q (firstFrame s) (cursor s).tail
    (emit (firstFrame s) (cursor s).tail.length ++ output s)

private def recordStep (q : Polynomial ℕ) (emit : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if (cursor s).isEmpty then s
  else if (candidate q emit s).length ≤ s.length then candidate q emit s else s

private theorem polyRecordStep (q : Polynomial ℕ) {emit : Bits → ℕ → Bits}
    (hf : IsPolyTime (fun x => emit (firstFrame x) (afterFrame x).length)) :
    IsPolyTime (recordStep q emit) := by
  have hid : IsPolyTime (id : Bits → Bits) :=
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  have ht := polyCursor.comp polyTail
  have he : IsPolyTime (fun s => emit (firstFrame s) (cursor s).tail.length) := by
    simpa [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame ht).comp hf
  have hc : IsPolyTime (candidate q emit) :=
    polyPack polyFirstFrame (polyPack ht (polyPack (polyReserve q polyFirstFrame ht)
      (polyAppend he ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))))
  have htest : IsPolyTime (fun s => decide ((candidate q emit s).length ≤ s.length)) :=
    (polyPair hid hc).comp polyLengthLe
  change IsPolyTime (fun s => if (cursor s).isEmpty then s else
    if (candidate q emit s).length ≤ s.length then candidate q emit s else s)
  simpa only [decide_eq_true_eq, id_eq, Function.comp_apply] using
    polyIte (polyCursor.comp polyIsEmpty) hid (polyIte htest hc hid)

private theorem buffer_step (q : Polynomial ℕ) (emit : Bits → ℕ → Bits)
    (hb : ∀ x, (emit (firstFrame x) (afterFrame x).length).length ≤ q.eval x.length)
    (g t out : Bits) (b : Bool) :
    recordStep q emit (buffer q g (b :: t) out) =
      buffer q g t (emit g t.length ++ out) := by
  have he := hb (delimit g ++ t)
  let m := (delimit g ++ t).length
  change _ ≤ q.eval m at he
  have hm : (delimit g ++ b :: t).length = m + 1 := by
    simp only [m, List.length_append, List.length_cons]
    omega
  have hmono : q.eval (m + 1) ≤ q.eval (m + 2) := TM2Composition.eval_mono q (by omega)
  have hpay : m * q.eval (m + 1) + (emit g t.length).length ≤ (m + 1) * q.eval (m + 2) := by
    rw [Nat.add_mul, Nat.one_mul]
    simp only [firstFrame_delimit, afterFrame_delimit] at he
    have hmono' : q.eval m ≤ q.eval (m + 2) := TM2Composition.eval_mono q (by omega)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hmono) (he.trans hmono')
  have hlen : (buffer q g t (emit g t.length ++ out)).length ≤
      (buffer q g (b :: t) out).length := by
    have h₁ : (reserve q g t).length = m * q.eval (m + 1) := by simp [reserve, m]
    have h₂ : (reserve q g (b :: t)).length = (m + 1) * q.eval (m + 2) := by
      unfold reserve
      rw [List.length_replicate, hm]
    simp only [buffer, List.length_append, length_delimit, h₁, h₂, List.length_cons]
    omega
  have hcur : cursor (buffer q g (b :: t) out) = b :: t := by simp [cursor, buffer]
  have hnext : candidate q emit (buffer q g (b :: t) out) =
      buffer q g t (emit g t.length ++ out) := by
    unfold candidate
    rw [hcur]
    simp [buffer, output]
  simp only [recordStep, hcur, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hnext, hlen]

private theorem record_run (q : Polynomial ℕ) (emit : Bits → ℕ → Bits)
    (hb : ∀ x, (emit (firstFrame x) (afterFrame x).length).length ≤ q.eval x.length)
    (g t out : Bits) (k : ℕ) (hk : t.length ≤ k) :
    output ((recordStep q emit)^[k] (buffer q g t out)) =
      (List.range t.length).flatMap (emit g) ++ out := by
  induction t generalizing k out with
  | nil =>
    rw [Function.iterate_fixed (f := recordStep q emit) (by simp [recordStep, cursor, buffer])]
    simp [buffer, output]
  | cons b t ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, buffer_step q emit hb, ih _ _ (by simpa using hk)]
      simp [List.range_succ, List.append_assoc]

private theorem polyEnumerate {bound : Bits → Bits} {emit : Bits → ℕ → Bits}
    (ht : IsPolyTime bound)
    (he : IsPolyTime (fun x => emit (firstFrame x) (afterFrame x).length)) :
    IsPolyTime (fun x => (List.range (bound x).length).flatMap (emit x)) := by
  obtain ⟨q, hq⟩ := he.length_bound
  have hid : IsPolyTime (id : Bits → Bits) :=
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hi : IsPolyTime (fun x => buffer q x (bound x) []) :=
    polyPack hid (polyPack ht (polyPack (polyReserve q hid ht) (polyConst [])))
  have hstep := (polyRecordStep q he).iterate 0 fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero]
    apply Nat.mul_le_mul_left
    unfold recordStep
    split_ifs <;> simp_all
  convert (((hi.comp hstep).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
    using 2 with x
  have hlen : (bound x).length ≤ (bitEncode (buffer q x (bound x) [])).length + 1 := by
    simp [length_bitEncode_bits, buffer, length_delimit]
    omega
  simpa [Function.comp_def, output] using
    (record_run q emit hq x (bound x) [] _ hlen).symm

open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (convF_encodeE gad gad_good reduceCol_range colorable_target_iff)

private def unaryHeader (x : Bits) : Bits :=
  scan (fun (_ : Unit) _ => ((), [true])) (fun _ => [false]) () x

private theorem unaryHeader_spec (x : Bits) : unaryHeader x = encodeE x.length [] := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change true :: unaryHeader x = _
    rw [ih]
    rfl

private theorem polyLengthNat {g : Bits → Bits} (hg : IsPolyTime g) :
    IsPolyTime (fun x => encodeNat (g x).length) := by
  suffices h : IsPolyTime (fun x : Bits => encodeNat x.length) from hg.comp h
  have h : IsPolyTime unaryHeader := polyScan _ _ _
  convert (h.comp isPolyTime_convF).comp polyFirstFrame using 2 with x
  rw [Function.comp_apply, Function.comp_apply, unaryHeader_spec, convF_encodeE]
  change encodeNat x.length = firstFrame (delimit (encodeNat (x.length + 3 * 0)) ++ _)
  rw [firstFrame_delimit, Nat.mul_zero, Nat.add_zero]

private def edgesCode (x : Bits) : Bits := firstFrame (afterFrame (convF x))

private def graphBound (x : Bits) : Bits := (x ++ x) ++ x

private def edgesBound (x : Bits) : Bits := frameMarks (edgesCode x)

private def edgesList (x : Bits) : List (ℕ × ℕ) :=
  ((List.range (edgesBound x).length).map fun j =>
    let p := frameAt (encodeNat j) (edgesCode x)
    (decodeNat (firstFrame p), decodeNat (afterFrame p)))

private theorem polyEdgesCode : IsPolyTime edgesCode :=
  (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame

private theorem polyGraphBound : IsPolyTime graphBound := by
  have h : IsPolyTime (id : Bits → Bits) :=
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyAppend (polyAppend h h) h

private theorem polyEdgesBound : IsPolyTime edgesBound :=
  polyEdgesCode.comp (polyScan _ _ _)

private theorem endpoint_edgesList {x : Bits} {j : ℕ} (hj : j < (edgesBound x).length) :
    endpoint (edgesList x) j =
      let p := frameAt (encodeNat j) (edgesCode x)
      (decodeNat (firstFrame p), decodeNat (afterFrame p)) := by
  rw [endpoint, List.getD_eq_getElem _ _ (by simpa [edgesList] using hj)]
  simp [edgesList]

private theorem edgesList_length (x : Bits) : (edgesList x).length = (edgesBound x).length := by
  simp [edgesList]

private theorem edgesList_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    edgesList (encodeE n es) = gad n es := by
  have hf : edgesCode (encodeE n es) = bitEncode (gad n es) := by
    rw [edgesCode, convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  have hlen : (edgesBound (encodeE n es)).length = (gad n es).length := by
    rw [edgesBound, hf]
    change (frameMarks (((gad n es).map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames]
    simp
  apply List.ext_getElem
  · simpa [edgesList_length] using hlen
  · intro j h₁ h₂
    have h := endpoint_edgesList (x := encodeE n es) (j := j) (by simpa [edgesList] using h₁)
    rw [endpoint, List.getD_eq_getElem _ _ h₁, hf] at h
    have hh : decodeNat (encodeNat j) < (gad n es).length := by simpa using h₂
    have hv := frameAt_decode (α := ℕ × ℕ) (bitDecode_bitEncode (gad n es)) hh
    simp only [Computability.decode_encodeNat] at hv
    have hp := decode_pair_fields hv
    rw [h]
    exact Prod.ext (Option.some.inj hp.1) (Option.some.inj hp.2)

private abbrev PolyNat (f : Bits → ℕ) : Prop := IsPolyTime (fun x => encodeNat (f x))

private theorem polyNatConst (n : ℕ) : PolyNat (fun _ => n) := polyConst _

private theorem polyNatAdd {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat (fun x => f x + g x) := by
  simpa only [Computability.decode_encodeNat] using polyEncodeAdd hf hg

private theorem polySlot {f : Bits → ℕ} (hf : PolyNat f) (k : ℕ) :
    PolyNat (fun x => slot (f x) k) := by
  have h : PolyNat (fun x => 3 * f x) := by
    simpa only [Computability.decode_encodeNat] using polyEncodeMul (polyNatConst 3) hf
  exact polyNatAdd h (polyNatConst k)

private theorem polyNatEquals {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    IsPolyTime (fun x => decide (f x = g x)) := by
  simpa only [Computability.decode_encodeNat] using polyNatEq hf hg

private theorem polyEndpoints {g : Bits → Bits} {j : Bits → ℕ}
    (hg : IsPolyTime g) (hj : PolyNat j) :
    PolyNat (fun x => (endpoint (edgesList (g x)) (j x)).1) ∧
      PolyNat (fun x => (endpoint (edgesList (g x)) (j x)).2) := by
  have hb : PolyNat (fun x => (edgesBound (g x)).length) :=
    polyLengthNat (hg.comp polyEdgesBound)
  have hc : IsPolyTime (fun x => decide (j x < (edgesBound (g x)).length)) := by
    simpa only [Computability.decode_encodeNat] using polyNatLt hj hb
  have hp := polyFrameAt hj (hg.comp polyEdgesCode)
  have h₁ := hp.comp (polyFirstFrame.comp FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
  have h₂ := hp.comp (polyAfterFrame.comp FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
  constructor
  · convert polyIte hc h₁ (polyConst (encodeNat 0)) using 2 with x
    by_cases h : j x < (edgesBound (g x)).length
    · simp [Function.comp_def, FramedCNF.normalizeNat_eq_encode_decode, h, endpoint_edgesList h]
    · have hn : (edgesList (g x))[j x]? = none := List.getElem?_eq_none (by
        simpa [edgesList_length] using Nat.le_of_not_gt h)
      simp [endpoint, List.getD_eq_getElem?_getD, hn, h]
  · convert polyIte hc h₂ (polyConst (encodeNat 0)) using 2 with x
    by_cases h : j x < (edgesBound (g x)).length
    · simp [Function.comp_def, FramedCNF.normalizeNat_eq_encode_decode, h, endpoint_edgesList h]
    · have hn : (edgesList (g x))[j x]? = none := List.getElem?_eq_none (by
        simpa [edgesList_length] using Nat.le_of_not_gt h)
      simp [endpoint, List.getD_eq_getElem?_getD, hn, h]

private theorem polyPlayer {p : Bits → ℕ} (hp : PolyNat p) :
    IsPolyTime (fun x => delimit (bitEncode (p x))) :=
  hp.comp polyDelimit

private theorem polyColorPart {g : Bits → Bits} {v : Bits → ℕ}
    (hg : IsPolyTime g) (hv : PolyNat v) (k : ℕ) :
    IsPolyTime (fun x => bitEncode
      (colorPart (graphBound (g x)).length (edgesList (g x)) (v x) k)) := by
  have hn : PolyNat (fun x => (graphBound (g x)).length) :=
    polyLengthNat (hg.comp polyGraphBound)
  have hg' := polyFirstFrame.comp hg
  have hv' := polyFirstFrame.comp hv
  have hj := polyLengthNat polyAfterFrame
  obtain ⟨h₁, h₂⟩ := polyEndpoints hg' hj
  have hinc : IsPolyTime (fun x => decide
      (Incident (edgesList (g (firstFrame x))) (v (firstFrame x)) (afterFrame x).length)) := by
    convert IsPolyTime.combine Bool.or (polyNatEquals hv' h₁) (polyNatEquals hv' h₂) using 2 with x
    change decide (_ ∨ _) = (_ || _)
    by_cases h₁ : v (firstFrame x) = (endpoint (edgesList (g (firstFrame x)))
        (afterFrame x).length).1 <;>
      by_cases h₂ : v (firstFrame x) = (endpoint (edgesList (g (firstFrame x)))
        (afterFrame x).length).2 <;> simp [h₁, h₂]
  have hn' := polyFirstFrame.comp hn
  have he := polyPlayer (polySlot (polyNatAdd (polyNatAdd hn' hn') hj) k)
  let piece (x : Bits) (j : ℕ) : Bits :=
    if Incident (edgesList (g x)) (v x) j then
      delimit (bitEncode (slot ((graphBound (g x)).length + (graphBound (g x)).length + j) k))
    else []
  have hp : IsPolyTime (fun x => piece (firstFrame x) (afterFrame x).length) := by
    simpa [piece, decide_eq_true_eq] using polyIte hinc he (polyConst [])
  have htail := polyEnumerate (hg.comp polyEdgesBound) hp
  convert polyAppend (polyPlayer (polySlot hv 0))
      (polyAppend (polyPlayer (polySlot (polyNatAdd hn hv) k)) htail) using 2 with x
  simp only [colorPart, bitEncode_eq_flatMap, List.flatMap_cons, piece, edgesList_length,
    Function.comp_apply]
  congr 2
  generalize List.range (edgesBound (g x)).length = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [BinaryNatEncoding.bitEncode_nat] at ih
    by_cases h : Incident (edgesList (g x)) (v x) j <;> simp [h, ih]

private theorem polyEntry {S : Bits → List ℕ}
    (h : IsPolyTime (fun x => bitEncode (S x))) (r : ℕ) :
    IsPolyTime (fun x => delimit (bitEncode (S x, r))) :=
  (polyPack h (polyConst (bitEncode r))).comp polyDelimit

private theorem polyListOne {a : Bits → ℕ} (ha : PolyNat a) :
    IsPolyTime (fun x => bitEncode [a x]) := by
  simpa [bitEncode_eq_flatMap] using polyPlayer ha

private theorem polyListTwo {a b : Bits → ℕ} (ha : PolyNat a) (hb : PolyNat b) :
    IsPolyTime (fun x => bitEncode [a x, b x]) := by
  simpa [bitEncode_eq_flatMap] using polyAppend (polyPlayer ha) (polyPlayer hb)

private theorem polyCenterRow {g : Bits → Bits} {v : Bits → ℕ}
    (hg : IsPolyTime g) (hv : PolyNat v) :
    IsPolyTime (fun x => bitEncode
      (centerRow (graphBound (g x)).length (edgesList (g x)) (v x))) := by
  have h (k : ℕ) := polyEntry (polyColorPart hg hv k) 0
  have a := polySlot hv 0
  have b := polySlot hv 1
  have c := polySlot hv 2
  simpa [centerRow, colors, bitEncode_eq_flatMap, List.append_assoc] using
    polyAppend (h 0) (polyAppend (h 1) (polyAppend (h 2)
      (polyAppend (polyEntry (polyListTwo a b) 1)
        (polyAppend (polyEntry (polyListTwo a c) 2) (polyEntry (polyListOne a) 3)))))

private theorem polyGuardRow {v : Bits → ℕ} (hv : PolyNat v) (first : Bool) :
    IsPolyTime (fun x => bitEncode (if first then firstGuard (v x) else secondGuard (v x))) := by
  have a := polySlot hv 0
  have b := polySlot hv 1
  have c := polySlot hv 2
  cases first
  · simpa [secondGuard, bitEncode_eq_flatMap, List.append_assoc] using
      polyAppend (polyEntry (polyListTwo c a) 1)
        (polyAppend (polyEntry (polyListTwo c b) 2) (polyEntry (polyListOne c) 3))
  · simpa [firstGuard, bitEncode_eq_flatMap, List.append_assoc] using
      polyAppend (polyEntry (polyListTwo b c) 1)
        (polyAppend (polyEntry (polyListTwo b a) 2) (polyEntry (polyListOne b) 3))

private theorem polyMarkerRow {g : Bits → Bits} {v : Bits → ℕ}
    (hg : IsPolyTime g) (hv : PolyNat v) (k : ℕ) :
    IsPolyTime (fun x => bitEncode
      (markerRow (graphBound (g x)).length (edgesList (g x)) (v x) k)) := by
  have hn : PolyNat (fun x => (graphBound (g x)).length) :=
    polyLengthNat (hg.comp polyGraphBound)
  simpa [markerRow, bitEncode_eq_flatMap, List.append_assoc] using
    polyAppend (polyEntry (polyListOne (polySlot (polyNatAdd hn hv) k)) 0)
      (polyEntry (polyColorPart hg hv k) 0)

private theorem polyEdgeRow {g : Bits → Bits} {j : Bits → ℕ}
    (hg : IsPolyTime g) (hj : PolyNat j) (k : ℕ) :
    IsPolyTime (fun x => bitEncode
      (edgeRow (graphBound (g x)).length (edgesList (g x)) (j x) k)) := by
  have hn : PolyNat (fun x => (graphBound (g x)).length) :=
    polyLengthNat (hg.comp polyGraphBound)
  obtain ⟨h₁, h₂⟩ := polyEndpoints hg hj
  simpa [edgeRow, bitEncode_eq_flatMap, List.append_assoc] using
    polyAppend (polyEntry (polyListOne (polySlot (polyNatAdd (polyNatAdd hn hn) hj) k)) 0)
      (polyAppend (polyEntry (polyColorPart hg h₁ k) 0) (polyEntry (polyColorPart hg h₂ k) 0))

private theorem polySection {bound : Bits → Bits} {row : Bits → ℕ → ℕ → List (List ℕ × ℕ)}
    (ht : IsPolyTime bound)
    (hr : ∀ k < 3, IsPolyTime fun x => bitEncode (row (firstFrame x) (afterFrame x).length k)) :
    IsPolyTime (fun x => bitEncode (triples (bound x).length (row x))) := by
  have h := polyEnumerate (emit := fun x j => delimit (bitEncode (row x j 0)) ++
    (delimit (bitEncode (row x j 1)) ++ delimit (bitEncode (row x j 2)))) ht
    (polyAppend ((hr 0 (by decide)).comp polyDelimit)
      (polyAppend ((hr 1 (by decide)).comp polyDelimit) ((hr 2 (by decide)).comp polyDelimit)))
  simpa [triples, colors, bitEncode_eq_flatMap, List.flatMap_assoc] using h

private theorem isPolyTime_gameEncoding :
    IsPolyTime (fun x => bitEncode (game (graphBound x).length (edgesList x))) := by
  have index := polyLengthNat polyAfterFrame
  have vertices := polyLengthNat polyGraphBound
  have edges := polyLengthNat polyEdgesBound
  have count := polySlot (polyNatAdd (polyNatAdd vertices vertices) edges) 0
  have centers := polySection (row := fun x => coreRow (graphBound x).length (edgesList x))
    polyGraphBound (by
      intro k hk
      interval_cases k
      · simpa [coreRow] using polyCenterRow polyFirstFrame index
      · simpa [coreRow] using polyGuardRow index true
      · simpa [coreRow] using polyGuardRow index false)
  have markers := polySection (row := fun x => markerRow (graphBound x).length (edgesList x))
    polyGraphBound (fun k _ => polyMarkerRow polyFirstFrame index k)
  have conflicts := polySection (row := fun x => edgeRow (graphBound x).length (edgesList x))
    polyEdgesBound (fun k _ => polyEdgeRow polyFirstFrame index k)
  convert polyPack count (polyAppend (polyAppend centers markers) conflicts) using 2 with x
  change delimit (encodeNat (slot (_ + _ + (edgesList x).length) 0)) ++ bitEncode (_ ++ _) = _
  simp [edgesList_length, bitEncode_eq_flatMap, List.flatMap_append]

private theorem graphBound_ge (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 3 * es.length ≤ (graphBound (encodeE n es)).length := by
  have hlen : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  rw [graphBound, List.length_append, List.length_append, encodeE_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

/-- **SAT reduces to CORE STABLE PARTITION EXISTENCE in hedonic games (individually rational
encoding).** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Ballester (2004); Woeginger (2013), Theorem 3.2. -/
public theorem satDec_polyManyOneRed_hedonicCoreStablePartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hedonicCoreStablePartitionDec := by
  refine ⟨_, isPolyTime_reduceCol.comp isPolyTime_gameEncoding, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, edgesList_spec]
  have good := (gad_good n es n le_rfl fun e he => ⟨(hb e he).1, (hb e he).2.1⟩).2
  have hd (e : ℕ × ℕ) (he : e ∈ gad n es) :
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    ⟨(good e he).2.1, (good e he).2.2.1, (good e he).2.2.2.1⟩
  have hd' (e : ℕ × ℕ) (he : e ∈ gad n es) :
      e.1 < (graphBound (encodeE n es)).length ∧
        e.2 < (graphBound (encodeE n es)).length ∧ e.1 ≠ e.2 :=
    ⟨(hd e he).1.trans_le (graphBound_ge n es), (hd e he).2.1.trans_le (graphBound_ge n es),
      (hd e he).2.2⟩
  have hw := game_wellFormed hd'
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [hedonicCoreStablePartitionDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  have hc := colorable_target_iff hb
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _ at hc
  rw [← hc, colorable_iff_exists_colProper hd]
  exact ⟨fun h => h.2.elim (fun _ hf => feasible_of_proper hf),
    fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, proper_of_feasible hd' hw h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.HedonicCoreStablePartition
