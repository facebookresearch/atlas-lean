/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Regular
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Network
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Interval

/-!
# Connectivity after deleting at most two numbered vertices

Project the deletions to sites. Every undamaged site has a common color in any
coloring constant on surviving edges, and these colors agree by connectivity of the
scaffold. A damaged white site still attaches to the undamaged black sites by the
interval lemma, counting a deleted exterior neighbor as one of the two losses.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open Selector Fragment

namespace Layout

variable {k : ℕ} {arc : ℕ → ℕ → Bool} {u : Site} {lost P : Vertex k → Prop}

private def respects (arc : ℕ → ℕ → Bool) (lost P : Vertex k → Prop) :=
  ∀ ⦃x y⦄, (output k arc).Adj x y → ¬ lost x → ¬ lost y → (P x ↔ P y)

private def damaged (lost : Vertex k → Prop) (u : Site) := ∃ x, lost x ∧ home x = u

private def point (hk : 0 < k) (arc : ℕ → ℕ → Bool) (u : Site) (i : ℕ) : Vertex k :=
  if i = 0 then opposite hk arc u 0 else if i = 66 then opposite hk arc u 1
  else if i = 67 then opposite hk arc u 2 else number hk u (atPos (locked arc u) i)

private theorem inner_spec (hk : 0 < k) (arc : ℕ → ℕ → Bool) (hu : belongs k u)
    (col : white u = true) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 65) :
    home (point hk arc u i) = u ∧ mark (point hk arc u i) = atPos (locked arc u) i := by
  have ins := (atPos_range (locked arc u) (atPos (locked arc u) i)).mpr ⟨_, hi, hi', rfl⟩
  have eq : point hk arc u i = number hk u (atPos (locked arc u) i) := by
    unfold point
    split_ifs <;> first | omega | rfl
  rw [eq]
  exact decode hk hu (by simpa only [proper, col, ↓reduceIte, inside] using ins)

private theorem point_inj (hk : 0 < k) (arc : ℕ → ℕ → Bool) (hu : belongs k u)
    (col : white u = true) {i j : ℕ} (hi : i ≤ 67) (hj : j ≤ 67)
    (eq : point hk arc u i = point hk arc u j) : i = j := by
  have cases' (n : ℕ) (hn : n ≤ 67) : (1 ≤ n ∧ n ≤ 65) ∨
      ∃ c < 3, n = (if c = 0 then 0 else if c = 1 then 66 else 67) ∧
        home (point hk arc u n) = link k u c := by
    by_cases h : 1 ≤ n ∧ n ≤ 65
    · exact .inl h
    right
    have : n = 0 ∨ n = 66 ∨ n = 67 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨0, by decide, rfl, (opposite_spec hk arc hu (c := 0) (by decide)).1⟩
    · exact ⟨1, by decide, rfl, (opposite_spec hk arc hu (c := 1) (by decide)).1⟩
    · exact ⟨2, by decide, rfl, (opposite_spec hk arc hu (c := 2) (by decide)).1⟩
  have eh := congrArg home eq
  rcases cases' i hi with ⟨hi, hi'⟩ | ⟨c, hc, ec, ec'⟩ <;>
    rcases cases' j hj with ⟨hj, hj'⟩ | ⟨d, hd, ed, ed'⟩
  · apply atPos_inj (locked arc u) hi hj
    rw [← (inner_spec hk arc hu col hi hi').2, eq, (inner_spec hk arc hu col hj hj').2]
  · rw [(inner_spec hk arc hu col hi hi').1, ed'] at eh
    exact (scaffold_color hk (slot_link hu hd).2.1 (congrArg white eh)).elim
  · rw [ec', (inner_spec hk arc hu col hj hj').1] at eh
    exact (scaffold_color hk (slot_link hu hc).2.1 (congrArg white eh.symm)).elim
  · rw [ec', ed'] at eh
    rw [ec, ed, link_inj hu hc hd eh]

private theorem point_edge (hk : 0 < k) (arc : ℕ → ℕ → Bool) (hu : belongs k u)
    (col : white u = true) {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 65) (hj : 1 ≤ j) (hj' : j ≤ 65)
    (h : internal (locked arc u) (atPos (locked arc u) i) (atPos (locked arc u) j)) :
    (output k arc).Adj (point hk arc u i) (point hk arc u j) := by
  obtain ⟨ei, mi⟩ := inner_spec hk arc hu col hi hi'
  obtain ⟨ej, mj⟩ := inner_spec hk arc hu col hj hj'
  apply inside_edge (ei.trans ej.symm) (by rwa [ei])
  rwa [ei, mi, mj]

private theorem point_link (hk : 0 < k) (arc : ℕ → ℕ → Bool) (hu : belongs k u)
    (col : white u = true) {i c : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 65) (hc : c < 3)
    (he : atPos (locked arc u) i = terminal (locked arc u) c) :
    (output k arc).Adj (point hk arc u i) (opposite hk arc u c) := by
  have h := link_edge hk arc hu hc
  have eq : port arc u (link k u c) = atPos (locked arc u) i := by
    rw [port, col, (slot_link hu hc).2.2, he]; rfl
  obtain ⟨e, m⟩ := inner_spec hk arc hu col hi hi'
  have back : number hk u (mark (point hk arc u i)) = point hk arc u i := by
    simpa only [e] using encode hk (point hk arc u i)
  rw [eq, ← m, back] at h
  exact h

private theorem point_step (hk : 0 < k) (arc : ℕ → ℕ → Bool) (hu : belongs k u)
    (col : white u = true) {i : ℕ} (hi : i < 66) :
    (output k arc).Adj (point hk arc u i) (point hk arc u (i + 1)) := by
  by_cases first : i = 0
  · subst i
    exact (point_link hk arc hu col (i := 1) (c := 0) (by decide) (by decide) (by decide)
      (by cases locked arc u <;> rfl)).symm
  by_cases last : i = 65
  · subst i
    exact point_link hk arc hu col (i := 65) (c := 1) (by decide) (by decide) (by decide)
      (by cases locked arc u <;> rfl)
  exact point_edge hk arc hu col (by omega) (by omega) (by omega) (by omega)
    (atPos_step _ (by omega) (by omega))

private theorem covers (hk : 0 < k) (arc : ℕ → ℕ → Bool) (col : white u = true)
    {x : Vertex k} (hx : home x = u) : ∃ i, 1 ≤ i ∧ i ≤ 65 ∧ point hk arc u i = x := by
  subst u
  have hp := (valid x).2
  simp only [proper, col, ↓reduceIte] at hp
  obtain ⟨i, hi, hi', he⟩ := (atPos_range (locked arc (home x)) (mark x)).mp hp
  obtain ⟨a, b⟩ := inner_spec hk arc (valid x).1 col hi hi'
  exact ⟨i, hi, hi', ext hk a (b.trans he)⟩

private theorem undamaged (hk : 0 < k) (h : respects arc lost P) (hu : belongs k u)
    (ok : ¬ damaged lost u) {x y} (hx : home x = u) (hy : home y = u) : P x ↔ P y := by
  cases col : white u with
  | false =>
    have px := (valid x).2
    have py := (valid y).2
    simp only [proper, hx, hy, col, Bool.false_eq_true, ↓reduceIte] at px py
    rw [ext hk (hx.trans hy.symm) (px.trans py.symm)]
  | true =>
    let v := point hk arc u
    have alive (n) (hn : 1 ≤ n) (hn' : n ≤ 65) : ¬ lost (v n) :=
      fun e => ok ⟨_, e, (inner_spec hk arc hu col hn hn').1⟩
    have eq (n) (hn : 1 ≤ n) (hn' : n ≤ 65) : P (v 1) ↔ P (v n) := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases e : n = 0
        · subst n; rfl
        exact (ih (by omega) (by omega)).trans (h (point_step hk arc hu col (by omega))
          (alive _ (by omega) (by omega)) (alive _ hn hn'))
    obtain ⟨i, hi, hi', rfl⟩ := covers hk arc col hx
    obtain ⟨j, hj, hj', rfl⟩ := covers hk arc col hy
    exact (eq _ hi hi').symm.trans (eq _ hj hj')

private theorem refill (hk : 0 < k) (loss : TwoLosses lost) (h : respects arc lost P)
    {Q : Prop} (safe : ∀ x, ¬ damaged lost (home x) → (P x ↔ Q))
    (hu : belongs k u) (col : white u = true) {x} (hx : home x = u) (ok : ¬ lost x) :
    P x ↔ Q := by
  let v := point hk arc u
  let missing (i : ℕ) := i ≤ 67 ∧ lost (v i)
  have pull : TwoLosses missing := by
    rintro i j n ⟨hi, di⟩ ⟨hj, dj⟩ ne ⟨hn, dn⟩
    have neq : v i ≠ v j := fun e => ne (point_inj hk arc hu col hi hj e)
    exact (loss di dj neq dn).imp (point_inj hk arc hu col hn hi) (point_inj hk arc hu col hn hj)
  have atOuter {c} (hc : c < 3) (ok : ¬ lost (opposite hk arc u c)) :
      P (opposite hk arc u c) ↔ Q := by
    have h₁ := (opposite_spec hk arc hu hc).1
    have b := scaffold_color hk (slot_link hu hc).2.1
    rw [col] at b
    apply safe
    rintro ⟨y, dy, hy⟩
    have hcol : white (home (opposite hk arc u c)) = false := by rw [h₁]; simpa using b
    have a := (valid y).2
    have a' := (valid (opposite hk arc u c)).2
    simp only [proper, hy, hcol, Bool.false_eq_true, ↓reduceIte] at a a'
    exact ok (ext hk hy (a.trans a'.symm) ▸ dy)
  have live {i} (hi : i ≤ 67) (h : ¬ missing i) : ¬ lost (v i) := fun d => h ⟨hi, d⟩
  let m := middlePos (locked arc u)
  have hm : 1 ≤ m ∧ m ≤ 65 := by unfold m middlePos; split <;> omega
  have third := point_link hk arc hu col hm.1 hm.2 (c := 2) (by decide)
    (by unfold m; cases locked arc u <;> rfl)
  obtain ⟨i, hi, hi', rfl⟩ := covers hk arc col hx
  refine anchored (locked arc u) (P := fun z => P (v z) ↔ Q) pull ?_ ?_
    (fun hn => atOuter (c := 0) (by decide) (live (i := 0) (by decide) hn))
    (fun hn => atOuter (c := 1) (by decide) (live (i := 66) (by decide) hn))
    (fun hn => atOuter (c := 2) (by decide) (live (i := 67) (by decide) hn)) ?_
    hi hi' (fun d => ok d.2)
  · intro j hj a b
    exact iff_congr (h (point_step hk arc hu col hj) (live (by omega) a)
      (live (by omega) b)) Iff.rfl
  · intro j n hj hj' hn hn' e a b
    exact iff_congr (h (point_edge hk arc hu col hj hj' hn hn' e)
      (live (by omega) a) (live (by omega) b)) Iff.rfl
  · intro a b
    exact iff_congr (h third (live (i := m) (by omega) a)
      (live (i := 67) (by decide) b)) Iff.rfl

private theorem constant (hk : 2 ≤ k) (loss : TwoLosses lost) (h : respects arc lost P) :
    ∃ Q : Prop, ∀ x, ¬ lost x → (P x ↔ Q) := by
  have hk' : 0 < k := by omega
  have sites : TwoLosses (damaged lost) := by
    rintro a b c ⟨x, dx, rfl⟩ ⟨y, dy, rfl⟩ ne ⟨z, dz, rfl⟩
    exact (loss dx dy (fun eq => ne (congrArg home eq)) dz).imp (congrArg home) (congrArg home)
  let T (a : Site) := ∀ x, home x = a → P x
  have eq {a} (ha : belongs k a) (ok : ¬ damaged lost a) {x} (hx : home x = a) :
      P x ↔ T a := by
    exact ⟨fun p y hy => (undamaged hk' h ha ok hx hy).mp p, fun t => t _ hx⟩
  have links {a b} (ha : belongs k a) (hb : belongs k b) (edge : scaffold k a b)
      (da : ¬ damaged lost a) (db : ¬ damaged lost b) : T a ↔ T b := by
    obtain ⟨xa, ma⟩ := decode hk' ha (port_proper arc a b)
    obtain ⟨xb, mb⟩ := decode hk' hb (port_proper arc b a)
    have ne : a ≠ b := fun e => scaffold_color hk' edge (congrArg white e)
    have adj : (output k arc).Adj (number hk' a (port arc a b)) (number hk' b (port arc b a)) := by
      apply (across hk' (by rwa [xa, xb])).mpr
      rw [xa, xb]
      exact ⟨edge, ma, mb⟩
    exact (eq ha da xa).symm.trans ((h adj (fun d => da ⟨_, d, xa⟩)
      (fun d => db ⟨_, d, xb⟩)).trans (eq hb db xb))
  obtain ⟨Q, common⟩ := scaffold_constant (P := T) hk sites (fun _ _ => links)
  have safe (x) (ok : ¬ damaged lost (home x)) : P x ↔ Q :=
    (eq (valid x).1 ok rfl).trans (common _ (valid x).1 ok)
  refine ⟨Q, fun x ok => ?_⟩
  cases col : white (home x) with
  | true => exact refill hk' loss h safe (valid x).1 col rfl ok
  | false =>
    apply safe
    rintro ⟨y, dy, hy⟩
    have a := (valid x).2
    have b := (valid y).2
    simp only [proper, hy, col, Bool.false_eq_true, ↓reduceIte] at a b
    exact ok (ext hk' hy (b.trans a.symm) ▸ dy)

/-- The graph rendered from any array of arc bits on at least two directed vertices
has more than three vertices and stays connected after fewer than three deletions. -/
public theorem connected (hk : 2 ≤ k) (arc : ℕ → ℕ → Bool) :
    (output k arc).IsVertexConnected 3 := by
  classical
  have card : 3 < Fintype.card (Vertex k) := by
    rw [Fintype.card_fin]
    exact large (by omega)
  refine SimpleGraph.isVertexConnected_iff.mpr ⟨card, ?_⟩
  intro s hs
  have loss : TwoLosses (· ∈ s) := by
    intro x y z hx hy ne hz
    by_contra hn
    have lt : ({x, y, z} : Finset (Vertex k)).card ≤ s.card := by
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have eq : ({x, y, z} : Finset (Vertex k)).card = 3 :=
      Finset.card_triple_eq_three_iff.mpr ⟨ne, Ne.symm (not_or.mp hn).1,
        Ne.symm (not_or.mp hn).2⟩
    omega
  let S := (↑s : Set (Vertex k))ᶜ
  let G := (output k arc).induce S
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (Vertex k)).card by rw [Finset.card_univ]; omega)
  let v : S := ⟨a, ha⟩
  let P (x : Vertex k) := ∃ h : x ∈ S, G.Reachable v ⟨x, h⟩
  have step : respects arc (· ∈ s) P := by
    intro x y e hx hy
    have adj : G.Adj ⟨x, hx⟩ ⟨y, hy⟩ := SimpleGraph.induce_adj.mpr e
    exact ⟨fun ⟨_, hp⟩ => ⟨hy, hp.trans adj.reachable⟩,
      fun ⟨_, hp⟩ => ⟨hx, hp.trans adj.symm.reachable⟩⟩
  obtain ⟨Q, eq⟩ := constant hk loss step
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨v, ?_⟩
  intro w
  have q := (eq a ha).mp ⟨ha, SimpleGraph.Reachable.refl v⟩
  obtain ⟨_, hw⟩ := (eq w.val w.property).mpr q
  exact hw

end Layout

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
