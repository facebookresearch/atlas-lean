/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedKDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MINIMUM BROADCAST TIME for fixed K ≥ 4

The reduction uses one switch per variable copy. The switch can call at most one of its two
literal vertices by round two. Clause tails force every clause to receive a call by round three.
Cyclic implications make all copies of each variable agree. The encoder generates the edges
and the base set by iterating over ranges bounded by the dense CNF encoding.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND49], p. 219.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK

open MinimumBroadcastTime

/-- A broadcast schedule records each vertex's reception time and, for non-originators,
the earlier neighbor that called it. A sender calls at most one vertex per round. -/
structure TimedCalls {α : Type} (adj : α → α → Prop) (base : Set α) (K : ℕ) where
  time : α → ℕ
  sender : α → α
  time_le : ∀ v, time v ≤ K
  time_zero : ∀ v, time v = 0 ↔ v ∈ base
  call : ∀ v, 0 < time v → adj (sender v) v ∧ time (sender v) < time v
  unique : ∀ v w, 0 < time v → time v = time w → sender v = sender w → v = w

/-- A broadcast is feasible exactly when it admits a schedule of first receptions. -/
theorem feasible_iff_timedCalls (i : MinimumBroadcastTimeInstance) :
    MinimumBroadcastTimeFeasible i ↔
      Nonempty (TimedCalls (Graph i).Adj (baseSet i) i.2.2.2) := by
  classical
  constructor
  · rintro ⟨V, F, hbase, hfull, hstep⟩
    have reach (v) : ∃ t, v ∈ V t := ⟨i.2.2.2, by simp [hfull]⟩
    let time (v) := Nat.find (reach v)
    have ht (v) : v ∈ V (time v) := Nat.find_spec (reach v)
    have hle (v) : time v ≤ i.2.2.2 := Nat.find_min' (reach v) (by simp [hfull])
    have min (v t) (hv : v ∈ V t) : time v ≤ t := Nat.find_min' (reach v) hv
    have recv (v) (hp : 0 < time v) :
        ∃ u, s(u, v) ∈ F (time v) ∧ u ∈ V (time v - 1) := by
      obtain ⟨_, horient, _, hupdate⟩ := hstep (time v) hp (hle v)
      have hnew : v ∉ V (time v - 1) := fun h => by have := min v _ h; omega
      have hv := ht v
      rw [hupdate] at hv
      rcases hv with hv | ⟨u, hu⟩
      · exact (hnew hv).elim
      · obtain ⟨a, b, hab, ha, hb⟩ := horient _ hu
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, hu, ha⟩
        · exact (hnew ha).elim
    let sender (v) := if h : 0 < time v then (recv v h).choose else v
    have hs (v) (hp : 0 < time v) :
        s(sender v, v) ∈ F (time v) ∧ sender v ∈ V (time v - 1) := by
      simpa only [sender, dite_eq_left hp] using (recv v hp).choose_spec
    refine ⟨⟨time, sender, hle, ?_, ?_, ?_⟩⟩
    · intro v
      rw [← hbase]
      exact ⟨fun h => h ▸ ht v, fun h => Nat.eq_zero_of_le_zero (min v 0 h)⟩
    · intro v hv
      have h := hstep (time v) hv (hle v)
      exact ⟨(SimpleGraph.mem_edgeSet _).mp (h.1 (hs v hv).1),
        by have := min _ _ (hs v hv).2; omega⟩
    · intro v w hv htime hsender
      have hw : 0 < time w := htime ▸ hv
      have he := (hs w hw).1
      rw [← htime, ← hsender] at he
      by_contra hne
      have hdiff : s(sender v, v) ≠ s(sender v, w) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h₁, h₂⟩
        · exact hne h
        · exact hne (h₂.trans h₁)
      exact (hstep (time v) hv (hle v)).2.2.1 _ (hs v hv).1 _ he hdiff _
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  · rintro ⟨t⟩
    let V (j : ℕ) : Set (Fin i.1) := {v | t.time v ≤ j}
    let F (j : ℕ) : Set (Sym2 (Fin i.1)) := {e | ∃ v, t.time v = j ∧ e = s(t.sender v, v)}
    refine ⟨V, F, ?_, ?_, fun j hj _ => ?_⟩
    · ext v
      exact Nat.le_zero.trans (t.time_zero v)
    · exact Set.eq_univ_of_forall t.time_le
    have prev {v} (h : t.time v = j) : t.time (t.sender v) ≤ j - 1 :=
      Nat.le_sub_one_of_lt ((t.call v (by omega)).2.trans_le h.le)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨v, ht, rfl⟩
      exact (SimpleGraph.mem_edgeSet _).mpr (t.call v (by omega)).1
    · rintro _ ⟨v, ht, rfl⟩
      exact ⟨t.sender v, v, rfl, prev ht, fun h => by change t.time v ≤ j - 1 at h; omega⟩
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne x hx hy
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with he | he
      · have := t.unique v w (by omega) (hv.trans hw.symm) he
        subst w
        exact hne rfl
      · have := prev hv
        rw [he] at this
        omega
      · have := prev hw
        rw [← he] at this
        omega
      · exact hne (he ▸ rfl)
    · ext v
      change t.time v ≤ j ↔ t.time v ≤ j - 1 ∨
        ∃ u w, t.time w = j ∧ s(u, v) = s(t.sender w, w)
      constructor
      · intro h
        by_cases hv : t.time v = j
        · exact Or.inr ⟨t.sender v, v, hv, rfl⟩
        · exact Or.inl (by omega)
      · rintro (h | ⟨u, w, hw, he⟩)
        · omega
        · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hw.le
          · have := prev hw
            omega

/-! ## A broadcast gadget for clauses with bounded literal occurrences -/

private inductive Vertex (X C : Type) (K : ℕ)
  | switch (x : X)
  | leaf (x : X) (j : Fin (K - 1))
  | literal (x : X) (b : Bool)
  | reserve (x : X) (b : Bool) (j : Fin K)
  | clause (c : C)
  | tail (c : C) (j : Fin (K - 3))
  deriving DecidableEq

private abbrev Incidence (X C : Type) := X → Bool → Fin 2 → Option C

private inductive Link {X C : Type} {K : ℕ} (occ : Incidence X C) :
    Vertex X C K → Vertex X C K → Prop
  | switchLeaf (x) (j) : Link occ (.switch x) (.leaf x j)
  | switchLiteral (x) (b) : Link occ (.switch x) (.literal x b)
  | reserveNext (x) (b) (j j' : Fin K) (h : j.val + 1 = j'.val) :
      Link occ (.reserve x b j) (.reserve x b j')
  | reserveEnd (x) (b) (j : Fin K) (h : j.val + 1 = K) :
      Link occ (.reserve x b j) (.literal x b)
  | occurrence (x) (b) (p : Fin 2) (c) (h : occ x b p = some c) :
      Link occ (.literal x b) (.clause c)
  | tailStart (c) (j : Fin (K - 3)) (h : j.val = 0) :
      Link occ (.clause c) (.tail c j)
  | tailNext (c) (j j' : Fin (K - 3)) (h : j.val + 1 = j'.val) :
      Link occ (.tail c j) (.tail c j')

private def adjacent {X C : Type} {K : ℕ} (occ : Incidence X C)
    (u v : Vertex X C K) : Prop :=
  Link occ u v ∨ Link occ v u

private def origins {X C : Type} {K : ℕ} : Set (Vertex X C K) := {v | match v with
  | .switch _ => True
  | .reserve _ _ j => j.val = 0
  | _ => False}

private def Satisfied {X C : Type} (occ : Incidence X C) : Prop :=
  ∃ choose : X → Bool, ∀ c, ∃ x p, occ x (choose x) p = some c

private theorem reserve_bound {X C : Type} {K : ℕ} {occ : Incidence X C}
    (s : TimedCalls (adjacent (K := K) occ) origins K) (x : X) (b : Bool) (j : Fin K)
    (h : s.time (.reserve x b j) < s.time (.literal x b)) :
    j.val ≤ s.time (.reserve x b j) := by
  generalize he : s.time (.reserve x b j) = t at h ⊢
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    by_cases ht : t = 0
    · have hj := (s.time_zero (.reserve x b j)).mp (he.trans ht)
      exact Nat.le_of_eq (hj.trans ht.symm)
    · obtain ⟨ha, hs⟩ := s.call (.reserve x b j) (by omega)
      generalize s.sender (.reserve x b j) = u at ha hs
      rw [he] at hs
      rcases ha with ha | ha
      · cases ha with
        | reserveNext _ _ i _ hij =>
          have hi := ih _ hs i rfl (hs.trans h)
          omega
      · cases ha with
        | reserveNext _ _ _ i hji =>
          have hi := ih _ hs i rfl (hs.trans h)
          omega
        | reserveEnd =>
          omega

private theorem tail_bound {X C : Type} {K : ℕ} {occ : Incidence X C}
    (s : TimedCalls (adjacent (K := K) occ) origins K) (c : C) (j : Fin (K - 3)) :
    s.time (.clause c) + j.val + 1 ≤ s.time (.tail c j) := by
  generalize he : s.time (.tail c j) = t
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    have hn : 0 < s.time (.tail c j) :=
      Nat.pos_of_ne_zero (fun h => by simpa [origins] using (s.time_zero (.tail c j)).mp h)
    obtain ⟨ha, hs⟩ := s.call (.tail c j) hn
    generalize s.sender (.tail c j) = u at ha hs
    rw [he] at hs
    rcases ha with ha | ha
    · cases ha with
      | tailStart _ _ hj => omega
      | tailNext _ i _ hij =>
        have hi := ih _ hs i rfl
        omega
    · cases ha with
      | tailNext _ _ i hji =>
        have hi := ih _ hs i rfl
        omega

private theorem switch_capacity {X C : Type} {K : ℕ} {occ : Incidence X C}
    (s : TimedCalls (adjacent (K := K) occ) origins K) (x : X) (hK : 1 ≤ K) :
    ¬ (s.sender (.literal x false) = .switch x ∧
       s.sender (.literal x true) = .switch x) := by
  intro h
  let v : Fin (K - 1) ⊕ Bool → Vertex X C K :=
    Sum.elim (.leaf x) (.literal x)
  have hv (a) : 0 < s.time (v a) := by
    apply Nat.pos_of_ne_zero
    rcases a with j | b
    · intro he
      simpa [v, origins] using (s.time_zero (v (.inl j))).mp he
    · intro he
      simpa [v, origins] using (s.time_zero (v (.inr b))).mp he
  have hs (a) : s.sender (v a) = .switch x := by
    rcases a with j | b
    · have he := (s.call (v (.inl j)) (hv _)).1
      change adjacent occ (s.sender (.leaf x j)) (.leaf x j) at he
      change s.sender (.leaf x j) = .switch x
      generalize s.sender (.leaf x j) = u at he ⊢
      rcases he with he | he <;> cases he
      rfl
    · cases b
      · exact h.1
      · exact h.2
  let round (a) : Fin K := ⟨s.time (v a) - 1, by have := s.time_le (v a); have := hv a; omega⟩
  have hinj : Function.Injective round := by
    intro a b he
    have ht : s.time (v a) = s.time (v b) := by
      have he' := congrArg Fin.val he
      change s.time (v a) - 1 = s.time (v b) - 1 at he'
      have := hv a
      have := hv b
      omega
    have hh := s.unique _ _ (hv a) ht ((hs a).trans (hs b).symm)
    rcases a with j | p <;> rcases b with k | q <;> cases hh <;> rfl
  have hc := Fintype.card_le_of_injective round hinj
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hc
  omega

private theorem satisfied_of_timedCalls {X C : Type} {K : ℕ} (hK : 4 ≤ K)
    {occ : Incidence X C} (s : TimedCalls (adjacent (K := K) occ) origins K) :
    Satisfied occ := by
  classical
  have time_pos (v : Vertex X C K) (h : v ∉ origins) : 0 < s.time v :=
    Nat.pos_of_ne_zero (fun hz => h ((s.time_zero v).mp hz))
  have lit_pos (x : X) (b : Bool) : 0 < s.time (.literal x b) := time_pos _ (by simp [origins])
  have clause_two (c : C) : 2 ≤ s.time (.clause c) := by
    obtain ⟨ha, hs⟩ := s.call (.clause c) (time_pos _ (by simp [origins]))
    generalize s.sender (.clause c) = u at ha hs
    rcases ha with ha | ha
    · cases ha with
      | occurrence x b =>
        have := lit_pos x b
        omega
    · cases ha with
      | tailStart _ j =>
        have := tail_bound s c j
        omega
  have early (x : X) (b : Bool) (h : s.time (.literal x b) ≤ 2) :
      s.sender (.literal x b) = .switch x := by
    obtain ⟨ha, hs⟩ := s.call (.literal x b) (lit_pos x b)
    generalize s.sender (.literal x b) = u at ha hs ⊢
    rcases ha with ha | ha
    · cases ha with
      | switchLiteral => rfl
      | reserveEnd _ _ j hj =>
        have := reserve_bound s x b j hs
        omega
    · cases ha with
      | occurrence _ _ _ c =>
        have := clause_two c
        omega
  let choose (x : X) := decide (s.sender (.literal x true) = .switch x)
  refine ⟨choose, fun c => ?_⟩
  have hc : s.time (.clause c) ≤ 3 := by
    let last : Fin (K - 3) := ⟨K - 4, by omega⟩
    have hl := tail_bound s c last
    have hr := s.time_le (.tail c last)
    change s.time (.clause c) + (K - 4) + 1 ≤ s.time (.tail c last) at hl
    omega
  obtain ⟨ha, hs⟩ := s.call (.clause c) (time_pos _ (by simp [origins]))
  generalize s.sender (.clause c) = u at ha hs
  rcases ha with ha | ha
  · cases ha with
    | occurrence x b p _ hp =>
      have he := early x b (by omega)
      refine ⟨x, p, ?_⟩
      cases b
      · have hn : s.sender (.literal x true) ≠ .switch x :=
          fun he' => switch_capacity s x (by omega) ⟨he, he'⟩
        simpa only [choose, decide_eq_false_iff_not.mpr hn] using hp
      · simpa only [choose, decide_eq_true he] using hp
  · cases ha with
    | tailStart _ j =>
      have := tail_bound s c j
      omega

private theorem timedCalls_of_satisfied {X C : Type} {K : ℕ} (hK : 4 ≤ K)
    {occ : Incidence X C} (h : Satisfied occ) :
    Nonempty (TimedCalls (adjacent (K := K) occ) origins K) := by
  classical
  obtain ⟨choose, hchoose⟩ := h
  choose var port hp using hchoose
  let time : Vertex X C K → ℕ
    | .switch _ => 0
    | .leaf _ j => j.val + 2
    | .literal x b => if b = choose x then 1 else K
    | .reserve _ _ j => j.val
    | .clause c => (port c).val + 2
    | .tail c j => (port c).val + 2 + (j.val + 1)
  let sender : Vertex X C K → Vertex X C K
    | .switch x => .switch x
    | .leaf x _ => .switch x
    | .literal x b => if b = choose x then .switch x else .reserve x b ⟨K - 1, by omega⟩
    | .reserve x b j => .reserve x b ⟨j.val - 1, by have := j.isLt; omega⟩
    | .clause c => .literal (var c) (choose (var c))
    | .tail c j => if j.val = 0 then .clause c else .tail c ⟨j.val - 1, by
        have := j.isLt
        omega⟩
  let receiver : Vertex X C K → ℕ → Option (Vertex X C K)
    | .switch x, t => if t = 1 then some (.literal x (choose x))
        else if h : t - 2 < K - 1 then some (.leaf x ⟨t - 2, h⟩) else none
    | .reserve x b j, _ => if h : j.val + 1 < K then some (.reserve x b ⟨j.val + 1, h⟩)
        else some (.literal x b)
    | .literal x b, t => if h : t - 2 < 2 then (occ x b ⟨t - 2, h⟩).map .clause else none
    | .clause c, _ => some (.tail c ⟨0, by omega⟩)
    | .tail c j, _ => if h : j.val + 1 < K - 3 then some (.tail c ⟨j.val + 1, h⟩)
        else none
    | .leaf _ _, _ => none
  refine ⟨⟨time, sender, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    cases v with
    | switch => simp [time]
    | leaf _ j => have := j.isLt; simp [time]; omega
    | literal => simp [time]; split <;> omega
    | reserve _ _ j => exact j.isLt.le
    | clause c => have := (port c).isLt; simp [time]; omega
    | tail c j => have := (port c).isLt; have := j.isLt; simp [time]; omega
  · intro v
    cases v <;> simp [time, origins]
    · split <;> omega
  · intro v hv
    cases v with
    | switch => simp [time] at hv
    | leaf x j => exact ⟨.inl (.switchLeaf x j), by simp [time, sender]⟩
    | literal x b =>
      by_cases hb : b = choose x
      · exact ⟨by simp only [sender, hb, ite_true]; exact .inl (.switchLiteral x (choose x)), by
          simp [sender, time, hb]⟩
      · have he : K - 1 + 1 = K := by omega
        exact ⟨by
          simp only [sender, hb, ite_false]
          exact .inl (.reserveEnd x b _ he), by simp [sender, time, hb]; omega⟩
    | reserve x b j =>
      change 0 < j.val at hv
      have he : j.val - 1 + 1 = j.val := by omega
      exact ⟨.inl (.reserveNext x b _ _ he), by simp [time, sender]; omega⟩
    | clause c =>
      exact ⟨.inl (.occurrence _ _ _ _ (hp c)), by simp [time, sender]⟩
    | tail c j =>
      by_cases hj : j.val = 0
      · exact ⟨by simp only [sender, hj, ite_true]; exact .inl (.tailStart c j hj), by
          simp [sender, time, hj]⟩
      · have he : j.val - 1 + 1 = j.val := by omega
        exact ⟨by
          simp only [sender, hj, ite_false]
          exact .inl (.tailNext c _ _ he), by simp [sender, time, hj]; omega⟩
  · have recover (v) (hv : 0 < time v) : receiver (sender v) (time v) = some v := by
      cases v with
      | switch => simp [time] at hv
      | leaf x j => simp [sender, receiver, time, j.isLt]
      | literal x b =>
        by_cases hb : b = choose x
        · subst b
          simp [sender, receiver, time]
        · simp [sender, receiver, time, hb, show ¬ K - 1 + 1 < K by omega]
      | reserve x b j =>
        change 0 < j.val at hv
        have he : j.val - 1 + 1 = j.val := by omega
        simp [sender, receiver, time, he, j.isLt]
      | clause c =>
        have hport : (port c).val ≤ 1 := by have := (port c).isLt; omega
        simp [sender, receiver, time, hport, hp]
      | tail c j =>
        by_cases hj : j.val = 0
        · have he : j = ⟨0, by omega⟩ := Fin.ext hj
          simp [sender, receiver, he]
        · have he : j.val - 1 + 1 = j.val := by omega
          simp [sender, receiver, hj, he, j.isLt]
    intro v w hv ht hs
    have hw : 0 < time w := ht ▸ hv
    rw [← Option.some.injEq, ← recover v hv, ← recover w hw, ht, hs]

/-! ## Linking the copies of a variable -/

private def nextRow {m : ℕ} (r : Fin m) : Fin m :=
  if h : r.val + 1 < m then ⟨r.val + 1, h⟩ else ⟨0, by have := r.isLt; omega⟩

private def prevRow {m : ℕ} (r : Fin m) : Fin m :=
  if r.val = 0 then ⟨m - 1, by have := r.isLt; omega⟩ else ⟨r.val - 1, by
    have := r.isLt
    omega⟩

private theorem nextRow_prevRow {m : ℕ} (r : Fin m) : nextRow (prevRow r) = r := by
  apply Fin.ext
  have := r.isLt
  unfold nextRow prevRow
  split <;> dsimp only <;> split <;> simp only <;> omega

private theorem prevRow_nextRow {m : ℕ} (r : Fin m) : prevRow (nextRow r) = r := by
  apply Fin.ext
  have := r.isLt
  unfold prevRow nextRow
  split <;> dsimp only <;> split <;> simp only <;> omega

private abbrev Copy (n m : ℕ) := Fin n × Fin m

private abbrev Clause (n m : ℕ) := Copy n m ⊕ Fin m

/-- Slot zero belongs to a cyclic implication, and slot one belongs to an input clause. -/
private def incidence {m n : ℕ} (a : Fin m → Fin n → Option Bool) :
    Incidence (Copy n m) (Clause n m) := fun (j, r) b p =>
  if p = 0 then some (.inl (j, if b then prevRow r else r))
  else if a r j = some b then some (.inr r) else none

private theorem all_rows_eq {m : ℕ} (f : Fin m → Bool)
    (h : ∀ r, f r = true → f (nextRow r) = true) (i j : Fin m) : f i = f j := by
  have propagate (r : Fin m) (hr : f r = true) (t : ℕ) (hlo : r.val ≤ t)
      (hti : t < m) : f ⟨t, hti⟩ = true := by
    induction t with
    | zero =>
      have he : r = ⟨0, hti⟩ := Fin.ext (by change r.val = 0; omega)
      simpa only [← he] using hr
    | succ t ih =>
      by_cases he : r.val = t + 1
      · have he' : r = ⟨t + 1, hti⟩ := Fin.ext he
        simpa only [← he'] using hr
      · have ht : t < m := by omega
        have h' := h ⟨t, ht⟩ (ih (by omega) ht)
        simpa only [nextRow, dite_eq_left hti] using h'
  have to_any (r s : Fin m) (hr : f r = true) : f s = true := by
    have hm : 0 < m := by have := r.isLt; omega
    let last : Fin m := ⟨m - 1, by omega⟩
    let zero : Fin m := ⟨0, hm⟩
    have hr' : f last = true := propagate r hr _ (by have := r.isLt; omega) _
    have hz : nextRow last = zero := by
      apply Fin.ext
      simp [nextRow, last, zero, show ¬ m - 1 + 1 < m by omega]
    exact propagate zero (hz ▸ h last hr') s.val (Nat.zero_le _) s.isLt
  exact Bool.eq_iff_iff.mpr ⟨to_any i j, to_any j i⟩

private theorem satisfied_incidence_iff {m n : ℕ} (a : Fin m → Fin n → Option Bool) :
    Satisfied (incidence a) ↔ ∃ f : Fin n → Bool, ∀ r, ∃ j, a r j = some (f j) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    have hstep (j : Fin n) (r : Fin m) (h₀ : f (j, r) = true) :
        f (j, nextRow r) = true := by
      obtain ⟨⟨k, s⟩, p, hp⟩ := hf (.inl (j, r))
      have hport : p = 0 := by
        by_contra hne
        simp only [incidence, hne, ite_false] at hp
        split at hp <;> cases hp
      cases hb : f (k, s) with
      | false =>
        have he : k = j ∧ s = r := by simpa [incidence, hport, hb] using hp
        rcases he with ⟨rfl, rfl⟩
        simp [h₀] at hb
      | true =>
        have he : k = j ∧ prevRow s = r := by simpa [incidence, hport, hb] using hp
        rcases he with ⟨rfl, rfl⟩
        rwa [nextRow_prevRow]
    by_cases hm : 0 < m
    · refine ⟨fun j => f (j, ⟨0, hm⟩), fun r => ?_⟩
      obtain ⟨⟨j, s⟩, p, hp⟩ := hf (.inr r)
      have hport : p ≠ 0 := by
        intro he
        simp [incidence, he] at hp
      simp only [incidence, hport, ite_false] at hp
      split at hp
      · rename_i ha
        have he : s = r := by simpa using hp
        subst s
        refine ⟨j, ha.trans (congrArg some ?_)⟩
        exact all_rows_eq (fun t => f (j, t)) (hstep j) r ⟨0, hm⟩
      · cases hp
    · exact ⟨fun _ => false, fun r => (hm (Nat.zero_lt_of_lt r.isLt)).elim⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun j => f j.1, ?_⟩
    rintro (⟨j, r⟩ | r)
    · cases hb : f j with
      | false => exact ⟨(j, r), 0, by simp [incidence, hb]⟩
      | true => exact ⟨(j, nextRow r), 0, by simp [incidence, hb, prevRow_nextRow]⟩
    · obtain ⟨j, hj⟩ := hf r
      exact ⟨(j, r), 1, by simp [incidence, hj]⟩

/-! ## Numbering the vertices -/

private abbrev SwitchSlot (K : ℕ) := Fin 1 ⊕ (Fin (K - 1) ⊕ (Bool ⊕ (Bool × Fin K)))

private abbrev switchWidth (K : ℕ) := 1 + ((K - 1) + (2 + 2 * K))

private abbrev clauseWidth (K : ℕ) := 1 + (K - 3)

private abbrev vertexCount (K n m : ℕ) :=
  n * m * switchWidth K + (n * m + m) * clauseWidth K

private def boolIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv := by decide
  right_inv := by decide
private def switchSlotEquiv (K : ℕ) : SwitchSlot K ≃ Fin (switchWidth K) :=
  (Equiv.refl _).sumCongr
    (((Equiv.refl _).sumCongr
      ((boolIndex.sumCongr
        ((boolIndex.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv) |>.trans finSumFinEquiv

private def shape {X C : Type} (K : ℕ) :
    Vertex X C K ≃ (X × SwitchSlot K) ⊕ (C × (Fin 1 ⊕ Fin (K - 3))) where
  toFun
    | .switch x => .inl (x, .inl 0)
    | .leaf x j => .inl (x, .inr (.inl j))
    | .literal x b => .inl (x, .inr (.inr (.inl b)))
    | .reserve x b j => .inl (x, .inr (.inr (.inr (b, j))))
    | .clause c => .inr (c, .inl 0)
    | .tail c j => .inr (c, .inr j)
  invFun
    | .inl (x, .inl _) => .switch x
    | .inl (x, .inr (.inl j)) => .leaf x j
    | .inl (x, .inr (.inr (.inl b))) => .literal x b
    | .inl (x, .inr (.inr (.inr (b, j)))) => .reserve x b j
    | .inr (c, .inl _) => .clause c
    | .inr (c, .inr j) => .tail c j
  left_inv := by rintro ⟨⟩ <;> rfl
  right_inv := by
    rintro (⟨x, r | j | b | ⟨b, j⟩⟩ | ⟨c, r | j⟩)
    all_goals first | rfl | obtain rfl : r = 0 := Subsingleton.elim _ _; rfl

private abbrev clauseEquiv (n m : ℕ) : Clause n m ≃ Fin (n * m + m) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

private def number (K n m : ℕ) : Vertex (Copy n m) (Clause n m) K ≃ Fin (vertexCount K n m) :=
  (shape K).trans (((finProdFinEquiv.prodCongr (switchSlotEquiv K)).trans finProdFinEquiv).sumCongr
      (((clauseEquiv n m).prodCongr finSumFinEquiv).trans finProdFinEquiv)) |>.trans finSumFinEquiv

private def clauseVertices {n m K : ℕ} (c : Clause n m) : List (Vertex (Copy n m) (Clause n m) K) :=
  .clause c :: (List.finRange (K - 3)).map (.tail c)

private def switchVertices {n m K : ℕ} (x : Copy n m) : List (Vertex (Copy n m) (Clause n m) K) :=
  [.switch x] ++ (List.finRange (K - 1)).map (.leaf x) ++ [.literal x false, .literal x true] ++
    ((List.finRange K).map (.reserve x false) ++ (List.finRange K).map (.reserve x true))

private def copies (n m : ℕ) : List (Copy n m) := (List.finRange n).product (List.finRange m)

private def vertices (K n m : ℕ) : List (Vertex (Copy n m) (Clause n m) K) :=
  (copies n m).flatMap switchVertices ++
    ((copies n m).map Sum.inl ++ (List.finRange m).map Sum.inr).flatMap clauseVertices

private theorem mem_vertices {K n m : ℕ} (v : Vertex (Copy n m) (Clause n m) K) :
    v ∈ vertices K n m := by
  have memCopy (x : Copy n m) : x ∈ copies n m := by
    rcases x with ⟨j, r⟩
    exact List.mem_product.mpr ⟨List.mem_finRange j, List.mem_finRange r⟩
  have mx (x : Copy n m) (h : v ∈ switchVertices x) : v ∈ vertices K n m :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, memCopy x, h⟩)
  have mc (c : Clause n m) (h : v ∈ clauseVertices c) : v ∈ vertices K n m :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, by
      cases c <;> simp [List.mem_map, memCopy], h⟩)
  cases v with
  | switch x => exact mx x (by simp [switchVertices])
  | leaf x j => exact mx x (by simp [switchVertices, List.mem_map])
  | literal x b => exact mx x (by cases b <;> simp [switchVertices])
  | reserve x b j => exact mx x (by cases b <;> simp [switchVertices, List.mem_map])
  | clause c => exact mc c (by simp [clauseVertices])
  | tail c j => exact mc c (by simp [clauseVertices, List.mem_map])

private theorem nodup_vertices (K n m : ℕ) : (vertices K n m).Nodup := by
  have ns (x : Copy n m) : (switchVertices (K := K) x).Nodup := by
    have l : ((List.finRange (K - 1)).map
        (Vertex.leaf x : Fin (K - 1) → Vertex (Copy n m) (Clause n m) K)).Nodup :=
      (List.nodup_finRange (K - 1)).map fun _ _ h => (Vertex.leaf.inj h).2
    have r (b : Bool) : ((List.finRange K).map
        (Vertex.reserve x b : Fin K → Vertex (Copy n m) (Clause n m) K)).Nodup :=
      (List.nodup_finRange K).map fun _ _ h => (Vertex.reserve.inj h).2.2
    suffices ∀ (j : Fin (K - 1)) (v : Vertex (Copy n m) (Clause n m) K),
        ((∃ i, Vertex.reserve x false i = v) ∨ (∃ i, Vertex.reserve x true i = v)) →
          Vertex.leaf x j ≠ v by
      simpa [switchVertices, List.nodup_append, l, r, List.mem_map] using this
    rintro j _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp
  have nc (c : Clause n m) : (clauseVertices (K := K) c).Nodup := by
    have h : ((List.finRange (K - 3)).map
        (Vertex.tail c : Fin (K - 3) → Vertex (Copy n m) (Clause n m) K)).Nodup :=
      (List.nodup_finRange (K - 3)).map fun _ _ h => (Vertex.tail.inj h).2
    simp [clauseVertices, h]
  have mx {v : Vertex (Copy n m) (Clause n m) K} {x} (hv : v ∈ switchVertices x) :
      ∃ s, shape K v = .inl (x, s) := by
    cases v <;> simp_all [switchVertices, shape, List.mem_map] <;> tauto
  have mc {v : Vertex (Copy n m) (Clause n m) K} {c} (hv : v ∈ clauseVertices c) :
      ∃ s, shape K v = .inr (c, s) := by
    cases v <;> simp_all [clauseVertices, shape, List.mem_map]
  have hx : (copies n m).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  have hc : ((copies n m).map Sum.inl ++ (List.finRange m).map Sum.inr).Nodup := by
    refine List.nodup_append.mpr ⟨hx.map Sum.inl_injective,
      (List.nodup_finRange _).map Sum.inr_injective, ?_⟩
    simp [List.mem_map]
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨fun x _ => ns x, ?_⟩,
    List.nodup_flatMap.mpr ⟨fun c _ => nc c, ?_⟩, ?_⟩
  · apply hx.imp
    intro x y hxy v hv hw
    obtain ⟨s, hs⟩ := mx hv
    obtain ⟨t, ht⟩ := mx hw
    exact hxy (Prod.mk.inj (Sum.inl.inj (hs.symm.trans ht))).1
  · apply hc.imp
    intro c d hcd v hv hw
    obtain ⟨s, hs⟩ := mc hv
    obtain ⟨t, ht⟩ := mc hw
    exact hcd (Prod.mk.inj (Sum.inr.inj (hs.symm.trans ht))).1
  · intro v hv w hw he
    subst w
    obtain ⟨x, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨c, _, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨s, hs⟩ := mx hv
    obtain ⟨t, ht⟩ := mc hw
    cases hs.symm.trans ht

private def outgoing {n m K : ℕ} (a : Fin m → Fin n → Option Bool) :
    Vertex (Copy n m) (Clause n m) K → List (Vertex (Copy n m) (Clause n m) K)
  | .switch x => (List.finRange (K - 1)).map (.leaf x) ++ [.literal x false, .literal x true]
  | .leaf _ _ => []
  | .literal x b => ([0, 1].filterMap (incidence a x b)).map .clause
  | .reserve x b j => if h : j.val + 1 < K then [.reserve x b ⟨j.val + 1, h⟩] else [.literal x b]
  | .clause c => if h : 0 < K - 3 then [.tail c ⟨0, h⟩] else []
  | .tail c j => if h : j.val + 1 < K - 3 then [.tail c ⟨j.val + 1, h⟩] else []

private theorem mem_outgoing {n m K : ℕ} (a : Fin m → Fin n → Option Bool)
    (u v : Vertex (Copy n m) (Clause n m) K) : v ∈ outgoing a u ↔ Link (incidence a) u v := by
  constructor
  · intro h
    cases u with
    | switch x =>
      rcases List.mem_append.mp h with h | h
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
        exact .switchLeaf x j
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact .switchLiteral _ _
    | leaf => cases h
    | literal x b =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hc
      exact .occurrence x b p c hp
    | reserve x b j =>
      simp only [outgoing] at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact .reserveNext _ _ _ _ rfl
      · obtain rfl := List.mem_singleton.mp h
        exact .reserveEnd _ _ _ (by have := j.isLt; omega)
    | clause c =>
      simp only [outgoing] at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact .tailStart _ _ rfl
      · cases h
    | tail c j =>
      simp only [outgoing] at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact .tailNext _ _ _ rfl
      · cases h
  · intro h
    cases h with
    | switchLeaf x j => simp [outgoing]
    | switchLiteral x b => cases b <;> simp [outgoing]
    | reserveNext x b j j' h =>
      have hj : j.val + 1 < K := h ▸ j'.isLt
      have eq : (⟨j.val + 1, hj⟩ : Fin K) = j' := Fin.ext h
      simp [outgoing, hj, eq]
    | reserveEnd _ _ _ h => simp [outgoing, h]
    | occurrence x b p c h =>
      have hp : p ∈ ([0, 1] : List (Fin 2)) := by
        have hl := p.isLt
        rcases (show p.val = 0 ∨ p.val = 1 by omega) with h₀ | h₁
        · have : p = 0 := Fin.ext h₀
          simp [this]
        · have : p = 1 := Fin.ext h₁
          simp [this]
      exact List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨p, hp, h⟩, rfl⟩
    | tailStart c j h =>
      have hj : 0 < K - 3 := h ▸ j.isLt
      have eq : (⟨0, hj⟩ : Fin (K - 3)) = j := Fin.ext h.symm
      simp [outgoing, hj, eq]
    | tailNext c j j' h =>
      have hj : j.val + 1 < K - 3 := h ▸ j'.isLt
      have eq : (⟨j.val + 1, hj⟩ : Fin (K - 3)) = j' := Fin.ext h
      simp [outgoing, hj, eq]

private theorem link_asymm {X C : Type} {K : ℕ} {occ : Incidence X C}
    {u v : Vertex X C K} (h : Link occ u v) : ¬ Link occ v u := by
  cases h <;> intro hr <;> cases hr <;> omega

private theorem nodup_outgoing {n m K : ℕ} (a : Fin m → Fin n → Option Bool)
    (u : Vertex (Copy n m) (Clause n m) K) : (outgoing a u).Nodup := by
  cases u with
  | switch x =>
    have h : ((List.finRange (K - 1)).map
        (Vertex.leaf x : Fin (K - 1) → Vertex (Copy n m) (Clause n m) K)).Nodup :=
      (List.nodup_finRange _).map fun _ _ h => (Vertex.leaf.inj h).2
    simp [outgoing, List.nodup_append, h, List.mem_map]
  | leaf => simp [outgoing]
  | literal x b =>
    obtain ⟨j, r⟩ := x
    by_cases h : a r j = some b <;> cases b <;> simp [outgoing, incidence, h]
  | reserve => simp only [outgoing]; split <;> simp
  | clause => simp only [outgoing]; split <;> simp
  | tail => simp only [outgoing]; split <;> simp

private def begins {X C : Type} {K : ℕ} : Vertex X C K → Bool
  | .switch _ => true
  | .reserve _ _ j => decide (j.val = 0)
  | _ => false

private theorem begins_true {X C : Type} {K : ℕ} (v : Vertex X C K) :
    begins v = true ↔ v ∈ origins := by cases v <;> simp [begins, origins]

private def edgeList {n m : ℕ} (K : ℕ) (a : Fin m → Fin n → Option Bool) :
    List (ℕ × ℕ) :=
  (vertices K n m).flatMap fun u =>
    (outgoing a u).map fun v => ((number K n m u).val, (number K n m v).val)

private def baseList (K n m : ℕ) : List ℕ :=
  ((vertices K n m).filter begins).map fun u => (number K n m u).val

private abbrev gadget {n m : ℕ} (K : ℕ) (a : Fin m → Fin n → Option Bool) :
    MinimumBroadcastTimeFixedKInstance :=
  (vertexCount K n m, edgeList K a, baseList K n m)

private theorem mem_edges {n m K : ℕ} (a : Fin m → Fin n → Option Bool)
    (u v : Vertex (Copy n m) (Clause n m) K) :
    ((number K n m u).val, (number K n m v).val) ∈ edgeList K a ↔
      Link (incidence a) u v := by
  simp only [edgeList, List.mem_flatMap, mem_vertices, true_and, List.mem_map, Prod.mk.injEq,
    Fin.val_inj, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨u', v', h, rfl, rfl⟩
    exact (mem_outgoing a u' v').mp h
  · intro h
    exact ⟨u, v, (mem_outgoing a u v).mpr h, rfl, rfl⟩

private theorem gadget_wellFormed {n m K : ℕ} (hK : 4 ≤ K) (a : Fin m → Fin n → Option Bool) :
    WellFormed (withBound K (gadget K a)) := by
  have number_inj : Function.Injective (fun u => (number K n m u).val) :=
    fun _ _ h => (number K n m).injective (Fin.ext h)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, by change 0 < K; omega⟩
  · apply List.nodup_flatMap.mpr
    constructor
    · intro u _
      exact (nodup_outgoing a u).map (fun v w h => number_inj (Prod.mk.inj h).2)
    · apply (nodup_vertices K n m).imp
      intro u v hne e hu hv
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨t', _, he⟩ := List.mem_map.mp hv
      exact hne (number_inj (Prod.mk.inj he).1.symm)
  · intro e he
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hl := (mem_outgoing a u v).mp hv
    refine ⟨(number K n m u).isLt, (number K n m v).isLt, ?_, ?_⟩
    · intro he
      have := number_inj he
      subst v
      exact link_asymm hl hl
    · exact fun h => link_asymm hl ((mem_edges a v u).mp h)
  · exact ((nodup_vertices K n m).filter _).map number_inj
  · intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact (number K n m u).isLt

private def timedCalls_transfer {α β : Type} {adj₁ : α → α → Prop} {adj₂ : β → β → Prop}
    {base₁ : Set α} {base₂ : Set β} {K : ℕ} (e : α ≃ β)
    (ha : ∀ u v, adj₂ (e u) (e v) ↔ adj₁ u v) (hb : ∀ u, e u ∈ base₂ ↔ u ∈ base₁)
    (s : TimedCalls adj₁ base₁ K) : TimedCalls adj₂ base₂ K where
  time v := s.time (e.symm v)
  sender v := e (s.sender (e.symm v))
  time_le v := s.time_le (e.symm v)
  time_zero v := by simpa using (s.time_zero (e.symm v)).trans (hb (e.symm v)).symm
  call := by
    intro v hv
    obtain ⟨u, rfl⟩ := e.surjective v
    simpa only [Equiv.symm_apply_apply, ha] using s.call u (by simpa using hv)
  unique := by
    intro v w hv ht hs
    exact e.symm.injective (s.unique _ _ hv ht (e.injective hs))

/-- Relabeling vertices while preserving adjacency and originators preserves the existence
of a broadcast schedule with the given deadline. -/
theorem timedCalls_equiv {α β : Type} {adj₁ : α → α → Prop} {adj₂ : β → β → Prop}
    {base₁ : Set α} {base₂ : Set β} {K : ℕ} (e : α ≃ β)
    (ha : ∀ u v, adj₂ (e u) (e v) ↔ adj₁ u v) (hb : ∀ u, e u ∈ base₂ ↔ u ∈ base₁) :
    Nonempty (TimedCalls adj₂ base₂ K) ↔ Nonempty (TimedCalls adj₁ base₁ K) := by
  constructor
  · rintro ⟨s⟩
    refine ⟨timedCalls_transfer e.symm ?_ ?_ s⟩
    · intro u v
      simpa only [Equiv.apply_symm_apply] using (ha (e.symm u) (e.symm v)).symm
    · intro u
      simpa only [Equiv.apply_symm_apply] using (hb (e.symm u)).symm
  · exact Nonempty.map (timedCalls_transfer e ha hb)
private theorem gadget_correct {n m K : ℕ} (hK : 4 ≤ K) (a : Fin m → Fin n → Option Bool) :
    MinimumBroadcastTimeFeasible (withBound K (gadget K a)) ↔ Satisfied (incidence a) := by
  let e := number K n m
  have ha (u v) : (Graph (withBound K (gadget K a))).Adj (e u) (e v) ↔
      adjacent (incidence a) u v := by
    change (e u ≠ e v ∧ (((e u).val, (e v).val) ∈ edgeList K a ∨
      ((e v).val, (e u).val) ∈ edgeList K a)) ↔ adjacent (incidence a) u v
    dsimp only [e]
    rw [mem_edges, mem_edges]
    constructor
    · exact And.right
    · intro h
      refine ⟨fun he => ?_, h⟩
      have huv := (number K n m).injective he
      subst v
      exact h.elim (fun h => link_asymm h h) (fun h => link_asymm h h)
  have hb (u) : e u ∈ baseSet (withBound K (gadget K a)) ↔ u ∈ origins := by
    change (e u).val ∈ baseList K n m ↔ _
    simp only [baseList, List.mem_map, List.mem_filter, mem_vertices, true_and, Fin.val_inj]
    exact ⟨fun ⟨v, h, he⟩ => e.injective he ▸ (begins_true v).mp h,
      fun h => ⟨u, (begins_true u).mpr h, rfl⟩⟩
  exact (feasible_iff_timedCalls _).trans <| (timedCalls_equiv (K := K) e ha hb).trans
    ⟨fun ⟨s⟩ => satisfied_of_timedCalls hK s, timedCalls_of_satisfied hK⟩

/-! ## Emitting a list over an input-bounded range -/

open Cslib.Complexity (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt MetaMathlibExt.BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

private abbrev Bits := List Bool

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

private def cursor (context : Bits) (i : ℕ) : Bits :=
  delimit (List.replicate i false) ++ context

private noncomputable def spool (p : Polynomial ℕ) (arg out : Bits) : Bits :=
  delimit arg ++ (delimit (List.replicate ((Polynomial.X * p).eval arg.length) false) ++ out)

private noncomputable def advance (p : Polynomial ℕ) (body : Bits → Bits) (s : Bits) : Bits :=
  let arg := firstFrame s
  let arg' := delimit (firstFrame arg).tail ++ afterFrame arg
  spool p arg' (body arg' ++ afterFrame (afterFrame s))

private noncomputable def writeNext (p : Polynomial ℕ) (body : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame (firstFrame s)).isEmpty || !decide ((advance p body s).length ≤ s.length)
  then s else advance p body s

private theorem polyWriteNext (p : Polynomial ℕ) {body : Bits → Bits} (hf : IsPolyTime body) :
    IsPolyTime (writeNext p body) := by
  have harg := polyPack ((polyFirstFrame.comp polyFirstFrame).comp polyTail)
    (polyFirstFrame.comp polyAfterFrame)
  have hstep : IsPolyTime (advance p body) := polyPack harg
    (polyPack (harg.comp (polySize (Polynomial.X * p)))
      (polyAppend (harg.comp hf) (polyAfterFrame.comp polyAfterFrame)))
  have hguard := polyNotB ((polyPair polyIdentity hstep).comp polyLengthLe)
  exact polyIte (.combine Bool.or
    ((polyFirstFrame.comp polyFirstFrame).comp polyIsEmpty) hguard) polyIdentity hstep

private theorem length_spool (p : Polynomial ℕ) (a z : Bits) :
    (spool p a z).length = 2 * a.length + 2 * (a.length * p.eval a.length) + 2 + z.length := by
  simp [spool]
  omega

private theorem writeNext_succ {p : Polynomial ℕ} {body : Bits → Bits}
    (h : ∀ x, (body x).length ≤ p.eval x.length) (c out : Bits) (i : ℕ) :
    writeNext p body (spool p (cursor c (i + 1)) out) =
      spool p (cursor c i) (body (cursor c i) ++ out) := by
  have ha : advance p body (spool p (cursor c (i + 1)) out) =
      spool p (cursor c i) (body (cursor c i) ++ out) := by
    simp [advance, spool, cursor, List.replicate_succ]
  have hl : (cursor c (i + 1)).length = (cursor c i).length + 2 := by
    simp [cursor]
    omega
  have hm := TM2Composition.eval_mono p (show (cursor c i).length ≤
    (cursor c (i + 1)).length by omega)
  have hmul := Nat.mul_le_mul_left ((cursor c i).length + 2) hm
  have hg : (spool p (cursor c i) (body (cursor c i) ++ out)).length ≤
      (spool p (cursor c (i + 1)) out).length := by
    rw [length_spool, length_spool, List.length_append, hl]
    rw [hl, Nat.add_mul] at hmul
    have hb := h (cursor c i)
    omega
  have hn : (firstFrame (firstFrame (spool p (cursor c (i + 1)) out))).isEmpty = false := by
    simp [spool, cursor, List.replicate_succ]
  rw [writeNext, hn, ha]
  simp [hg]

private theorem writeNext_iterate {p : Polynomial ℕ} {body : Bits → Bits}
    (h : ∀ x, (body x).length ≤ p.eval x.length) (c : Bits) (i k : ℕ)
    (hk : i ≤ k) (out : Bits) :
    (writeNext p body)^[k] (spool p (cursor c i) out) =
      spool p (cursor c 0) ((List.range i).flatMap (fun j => body (cursor c j)) ++ out) := by
  induction i generalizing k out with
  | zero =>
    have hfix : writeNext p body (spool p (cursor c 0) out) = spool p (cursor c 0) out := by
      simp [writeNext, spool, cursor]
    simpa using Function.iterate_fixed hfix k
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, writeNext_succ h, ih k (by omega)]
      simp [List.range_succ, List.flatMap_append, List.append_assoc]

private def tabulate (count context body : Bits → Bits) (x : Bits) : Bits :=
  (List.range (count x).length).flatMap fun j => body (cursor (context x) j)

private theorem polyTabulate {count context body : Bits → Bits} (hn : IsPolyTime count)
    (hc : IsPolyTime context) (hb : IsPolyTime body) :
    IsPolyTime (tabulate count context body) := by
  obtain ⟨p, hp⟩ := hb.length_bound
  let init x := spool p (cursor (context x) (count x).length) []
  have hy : IsPolyTime (fun x => cursor (context x) (count x).length) := by
    apply polyPack _ hc
    simpa [Function.comp_def] using hn.comp (polySize Polynomial.X)
  have hi : IsPolyTime init :=
    polyPack hy (polyPack (hy.comp (polySize (Polynomial.X * p))) (polyConst []))
  have hloop := (polyWriteNext p hb).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold writeNext
    split
    · omega
    · rename_i he
      have hle : (advance p body s).length ≤ s.length := by
        by_contra h
        simp [h] at he
      omega)
  convert (hi.comp hloop).comp (polyAfterFrame.comp polyAfterFrame) using 1
  funext x
  have hlen : (count x).length ≤ (bitEncode (init x)).length + 1 := by
    rw [length_bitEncode_bits]
    dsimp only [init]
    rw [length_spool]
    simp [cursor]
    omega
  simp only [Function.comp_apply, init]
  rw [writeNext_iterate hp _ _ _ hlen]
  simp [spool, tabulate]

/-! ## Dense CNF as nested frames -/

open Cslib.Complexity
open Cslib.Complexity.DenseSAT (encodeSlot)

private def framedSlots (c : DenseSAT.Clause) : Bits :=
  (c.map fun o => delimit (encodeSlot o)).flatten

private def wrap (s : Bits) : Bits := s.flatMap fun b => [true, b]

private def frameStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some p, b => (none, wrap (delimit [p, b]))

private def denseFrames : Bits → Bits := scan frameStep (fun _ => []) none

private theorem denseFrames_slots (c : DenseSAT.Clause) (tail : Bits) :
    denseFrames (c.flatMap encodeSlot ++ tail) =
      wrap (framedSlots c) ++ denseFrames tail := by
  have slot (o : Option Bool) (rest : Bits) :
      denseFrames (encodeSlot o ++ rest) = wrap (delimit (encodeSlot o)) ++ denseFrames rest := by
    rcases o with _ | b
    · rfl
    · cases b <;> rfl
  induction c with
  | nil => rfl
  | cons o c ih =>
    rw [List.flatMap_cons, List.append_assoc, slot, ih]
    simp only [framedSlots, List.map_cons, List.flatten_cons, wrap, List.flatMap_append,
      List.append_assoc]

private theorem denseFrames_encode (φ : DenseSAT.CNF) :
    denseFrames (DenseSAT.encodeCNF φ) = (φ.map fun c => delimit (framedSlots c)).flatten := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [DenseSAT.encodeCNF, List.flatMap_cons, DenseSAT.encodeClause, List.append_assoc,
      denseFrames_slots, List.map_cons, List.flatten_cons]
    change wrap (framedSlots c) ++ (false :: denseFrames (DenseSAT.encodeCNF φ)) = _
    rw [ih, Cslib.Complexity.DenseSAT.Converter.delimit_eq]
    simp [wrap, List.append_assoc]

private theorem bound_width (φ : DenseSAT.CNF) (c : DenseSAT.Clause) (hc : c ∈ φ) :
    c.length ≤ (DenseSAT.encodeCNF φ).length := by
  have slotLen (d : DenseSAT.Clause) : (d.flatMap encodeSlot).length = 2 * d.length := by
    induction d with
    | nil => rfl
    | cons o d ih =>
      cases o <;> simp [encodeSlot, ih, Nat.mul_succ]
  induction φ with
  | nil => cases hc
  | cons d φ ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [DenseSAT.encodeCNF, DenseSAT.encodeClause, slotLen]
      omega
    · have hle := ih hc
      simp only [DenseSAT.encodeCNF, List.flatMap_cons, List.length_append] at hle ⊢
      omega

private def matrix (φ : DenseSAT.CNF) (n : ℕ) (r : Fin φ.length) (j : Fin n) :
    Option Bool := (φ[r.val])[j.val]?.join

private theorem matrix_sat (φ : DenseSAT.CNF) (n : ℕ)
    (h : ∀ c ∈ φ, c.length ≤ n) :
    DenseSAT.SAT (DenseSAT.encodeCNF φ) ↔
      ∃ f : Fin n → Bool, ∀ r, ∃ j, matrix φ n r j = some (f j) := by
  unfold DenseSAT.SAT
  rw [DenseSAT.decodeCNF_encodeCNF]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun j => f.getD j.val false, fun r => ?_⟩
    obtain ⟨j, b, hj, hb⟩ := hf φ[r.val] (List.getElem_mem r.isLt)
    have hj' : j < (φ[r.val]).length := by
      by_contra hn
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hj
      cases hj
    have hlt : j < n := hj'.trans_le (h _ (List.getElem_mem r.isLt))
    refine ⟨⟨j, hlt⟩, ?_⟩
    change (φ[r.val][j]?).join = some (f.getD j false)
    simp [List.getD, hj, hb]
  · rintro ⟨f, hf⟩
    refine ⟨List.ofFn f, fun c hc => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj⟩ := hf ⟨r, hr⟩
    refine ⟨j.val, f j, ?_, ?_⟩
    · unfold matrix at hj
      cases he : φ[r][j.val]? with
      | none => simp [he] at hj
      | some o =>
        simp only [he, Option.join_some] at hj
        exact congrArg some hj
    · simp [j.isLt]

/-! ## Polynomial-time serialization -/

open Cslib.Complexity.Karp in
private theorem polyLengthCode : IsPolyTime (fun w : Bits => encodeNat w.length) := by
  refine Cslib.Complexity.Host.isPolyTime_reduction
    (c := UnaryNat.component false) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool) _
    (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl ?_
  intro w
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (w.map fun _ => EmitSS.U)
  have hA : S .A = MetaMathlibExt.TM2Program.cnt EmitSS.U w.length := by
    simp [S, MetaMathlibExt.TM2Program.cnt]
  obtain ⟨v, T, run, out, _⟩ := UnaryNat.run_raw w.length [] false S hA
    (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨v, T, by simpa [UnaryNat.component, S] using run, by simpa using out⟩

private structure WordWriter where
  word : Bits → Bits
  poly : IsPolyTime word

private def WordWriter.const (w : Bits) : WordWriter := ⟨fun _ => w, polyConst _⟩

private def WordWriter.first (w : WordWriter) : WordWriter :=
  ⟨fun s => firstFrame (w.word s), w.poly.comp polyFirstFrame⟩

private def WordWriter.after (w : WordWriter) : WordWriter :=
  ⟨fun s => afterFrame (w.word s), w.poly.comp polyAfterFrame⟩

private def WordWriter.tail (w : WordWriter) : WordWriter :=
  ⟨fun s => (w.word s).tail, w.poly.comp polyTail⟩

private def WordWriter.append (w v : WordWriter) : WordWriter :=
  ⟨fun s => w.word s ++ v.word s, polyAppend w.poly v.poly⟩

private def WordWriter.pack (w v : WordWriter) : WordWriter :=
  ⟨fun s => delimit (w.word s) ++ v.word s, polyPack w.poly v.poly⟩

private def WordWriter.branch {b : Bits → Bool} (hb : IsPolyTime b) (u v : WordWriter) :
    WordWriter :=
  ⟨fun s => if b s then u.word s else v.word s, polyIte hb u.poly v.poly⟩

private def WordWriter.bind (w v : WordWriter) : WordWriter :=
  ⟨fun s => v.word (w.word s), w.poly.comp v.poly⟩

private def WordWriter.each (count context body : WordWriter) : WordWriter :=
  ⟨tabulate count.word context.word body.word, polyTabulate count.poly context.poly body.poly⟩

private def WordWriter.input : WordWriter := ⟨id, polyIdentity⟩

private structure NumberWriter where
  value : Bits → ℕ
  poly : IsPolyTime (fun s => encodeNat (value s))

private def NumberWriter.const (n : ℕ) : NumberWriter := ⟨fun _ => n, polyConst _⟩

private def NumberWriter.ofLength (w : WordWriter) : NumberWriter :=
  ⟨fun s => (w.word s).length, w.poly.comp polyLengthCode⟩

private def NumberWriter.add (u v : NumberWriter) : NumberWriter :=
  ⟨fun s => u.value s + v.value s, by
    simpa only [decode_encodeNat] using polyEncodeAdd u.poly v.poly⟩

private def NumberWriter.mul (u v : NumberWriter) : NumberWriter :=
  ⟨fun s => u.value s * v.value s, by
    simpa only [decode_encodeNat] using polyEncodeMul u.poly v.poly⟩

private def NumberWriter.code (u : NumberWriter) : WordWriter :=
  ⟨fun s => encodeNat (u.value s), u.poly⟩

private def NumberWriter.item (u : NumberWriter) : WordWriter :=
  u.code.pack (.const [])

private def edgeItem (u v : NumberWriter) : WordWriter :=
  (u.code.pack v.code).pack (.const [])

private theorem edgeItem_word (u v : NumberWriter) (s : Bits) :
    (edgeItem u v).word s = delimit (bitEncode (u.value s, v.value s)) := by
  change delimit _ ++ [] = _
  exact List.append_nil _
private def WordWriter.concat : List WordWriter → WordWriter
  | [] => .const []
  | u :: us => u.append (WordWriter.concat us)

private theorem WordWriter.concat_apply (us : List WordWriter) (w : Bits) :
    (WordWriter.concat us).word w = us.flatMap (fun u => u.word w) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [WordWriter.concat, WordWriter.append, ih]

private def framesWriter : WordWriter := ⟨denseFrames, polyScan frameStep _ none⟩

private def WordWriter.marks (w : WordWriter) : WordWriter :=
  ⟨fun s => FrameMap.frameMarks (w.word s), by
    apply w.poly.comp
    exact polyScan _ _ _⟩

private def rowCount (w : WordWriter) : WordWriter := w.after.marks

private def grid (body : WordWriter) : WordWriter :=
  let w := WordWriter.input
  w.first.each w ((rowCount w.after).each w body)

private def rows (body : WordWriter) : WordWriter :=
  let w := WordWriter.input
  (rowCount w).each w body

private def copyIndex (cols rows row : NumberWriter) : NumberWriter :=
  (cols.mul rows).add row

private def switchNumber (K : ℕ) (x : NumberWriter) (slot : ℕ) : NumberWriter :=
  (x.mul (.const (switchWidth K))).add (.const slot)

private def clauseNumber (K : ℕ) (n m c : NumberWriter) (slot : ℕ) : NumberWriter :=
  (((n.mul m).mul (.const (switchWidth K))).add (c.mul (.const (clauseWidth K)))).add (.const slot)

private def literalSlot (K : ℕ) (b : Bool) : ℕ := 1 + (K - 1) + (if b then 1 else 0)

private def reserveSlot (K : ℕ) (b : Bool) (j : ℕ) : ℕ :=
  1 + (K - 1) + 2 + (if b then K else 0) + j

private def copyClause (K : ℕ) (n m c : NumberWriter) : WordWriter :=
  WordWriter.concat ((List.range (clauseWidth K)).map fun j =>
    if j + 1 < clauseWidth K then
      edgeItem (clauseNumber K n m c j) (clauseNumber K n m c (j + 1))
    else .const [])

private def previous (r marks : WordWriter) : NumberWriter :=
  .ofLength (WordWriter.branch (r.poly.comp polyIsEmpty) marks.tail r.tail)

private def hit (p : WordWriter) (b : Bool) : Bits → Bool :=
  fun s => (p.word s).headD false &&
    (if b then !(p.word s).tail.headD false else (p.word s).tail.headD false)

private theorem polyHit (p : WordWriter) (b : Bool) : IsPolyTime (hit p b) := by
  cases b
  · exact IsPolyTime.combine Bool.and (polyHead p.poly) (polyHead p.tail.poly)
  · exact IsPolyTime.combine Bool.and (polyHead p.poly) (polyNotB (polyHead p.tail.poly))

private def slotWriter (j r payload : WordWriter) : WordWriter :=
  ⟨fun x => frameAt (encodeNat (j.word x).length)
    (frameAt (encodeNat (r.word x).length) (payload.word x)),
    polyFrameAt (j.poly.comp polyLengthCode)
      (polyFrameAt (r.poly.comp polyLengthCode) payload.poly)⟩
private def copyEdges (K : ℕ) : WordWriter :=
  let w := WordWriter.input
  let r := w.first
  let j := w.after.first
  let ctx := w.after.after
  let marks := rowCount ctx
  let n := NumberWriter.ofLength ctx.first
  let m := NumberWriter.ofLength marks
  let x := copyIndex (.ofLength j) m (.ofLength r)
  let prev := copyIndex (.ofLength j) m (previous r marks)
  let c := (n.mul m).add (.ofLength r)
  let u := switchNumber K x
  let lit := fun b => u (literalSlot K b)
  let s := u 0
  let clause := clauseNumber K n m
  let slot := slotWriter j r ctx.after
  let leafEdges := (List.finRange (K - 1)).map fun t => edgeItem s (u (t.val + 1))
  let chooseEdges := [edgeItem s (lit false), edgeItem s (lit true)]
  let literalEdges := [edgeItem (lit false) (clause x 0),
    WordWriter.branch (polyHit slot false) (edgeItem (lit false) (clause c 0)) (.const []),
    edgeItem (lit true) (clause prev 0),
    WordWriter.branch (polyHit slot true) (edgeItem (lit true) (clause c 0)) (.const [])]
  let reserveEdges b := (List.finRange K).map fun t =>
    edgeItem (u (reserveSlot K b t.val))
      (u (if t.val + 1 < K then reserveSlot K b (t.val + 1) else literalSlot K b))
  WordWriter.concat (leafEdges ++ chooseEdges ++ literalEdges ++
    reserveEdges false ++ reserveEdges true)

private def copyOrigins (K : ℕ) : WordWriter :=
  let w := WordWriter.input
  let x := copyIndex (.ofLength w.after.first) (.ofLength (rowCount w.after.after))
    (.ofLength w.first)
  WordWriter.concat ([0, reserveSlot K false 0, reserveSlot K true 0].map fun t =>
    (switchNumber K x t).item)

private def implicationTails (K : ℕ) : WordWriter :=
  let w := WordWriter.input
  let ctx := w.after.after
  let m := NumberWriter.ofLength (rowCount ctx)
  let x := copyIndex (.ofLength w.after.first) m (.ofLength w.first)
  copyClause K (.ofLength ctx.first) m x

private def inputTails (K : ℕ) : WordWriter :=
  let w := WordWriter.input
  let ctx := w.after
  let n := NumberWriter.ofLength ctx.first
  let m := NumberWriter.ofLength (rowCount ctx)
  copyClause K n m ((n.mul m).add (.ofLength w.first))

private def serialize (K : ℕ) : WordWriter :=
  let w := WordWriter.input
  let n := NumberWriter.ofLength w.first
  let m := NumberWriter.ofLength (rowCount w)
  let x := n.mul m
  let total := (x.mul (.const (switchWidth K))).add
    ((x.add m).mul (.const (clauseWidth K)))
  let es := (grid (copyEdges K)).append ((grid (implicationTails K)).append (rows (inputTails K)))
  (w.pack framesWriter).bind (total.code.pack (es.pack (grid (copyOrigins K))))

/-! ## Comparing the emitted bits with the numbered graph -/

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev copyCode {n m : ℕ} (x : Copy n m) : ℕ := x.1.val * m + x.2.val

private def clauseCode {n m : ℕ} : Clause n m → ℕ
  | .inl x => copyCode x
  | .inr r => n * m + r.val

private theorem number_of_switchSlot {n m K : ℕ} (x : Copy n m) (t : SwitchSlot K) :
    (number K n m ((shape K).symm (.inl (x, t)))).val =
      copyCode x * switchWidth K + (switchSlotEquiv K t).val := by
  simp [number, Equiv.sumCongr_apply, Equiv.prodCongr_apply, finProdFinEquiv_apply_val,
    finSumFinEquiv_apply_left, Nat.mul_comm, Nat.add_comm]

private theorem number_of_clauseSlot {n m K : ℕ} (c : Clause n m)
    (t : Fin 1 ⊕ Fin (K - 3)) :
    (number K n m ((shape K).symm (.inr (c, t)))).val =
      n * m * switchWidth K + clauseCode c * clauseWidth K +
        (finSumFinEquiv t).val := by
  rcases c with x | r <;>
    simp [number, clauseEquiv, clauseCode, Equiv.sumCongr_apply, Equiv.prodCongr_apply,
      finProdFinEquiv_apply_val, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Nat.add_assoc, Nat.add_comm, Nat.mul_comm]

private theorem number_switch {n m K : ℕ} (x : Copy n m) :
    (number K n m (.switch x)).val = copyCode x * switchWidth K := by
  simpa [shape, switchSlotEquiv, Equiv.sumCongr_apply, finSumFinEquiv_apply_left] using
    (number_of_switchSlot (K := K) x (.inl 0))

private theorem number_leaf {n m K : ℕ} (x : Copy n m) (j : Fin (K - 1)) :
    (number K n m (.leaf x j)).val = copyCode x * switchWidth K + (j.val + 1) := by
  simpa [shape, switchSlotEquiv, Equiv.sumCongr_apply, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Nat.add_comm] using
    (number_of_switchSlot (K := K) x (.inr (.inl j)))

private theorem number_literal {n m K : ℕ} (x : Copy n m) (b : Bool) :
    (number K n m (.literal x b)).val = copyCode x * switchWidth K + literalSlot K b := by
  have h := number_of_switchSlot (K := K) x (.inr (.inr (.inl b)))
  cases b <;> simpa [shape, switchSlotEquiv, literalSlot, Equiv.sumCongr_apply, boolIndex,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] using h

private theorem number_reserve {n m K : ℕ} (x : Copy n m) (b : Bool) (j : Fin K) :
    (number K n m (.reserve x b j)).val = copyCode x * switchWidth K + reserveSlot K b j.val := by
  have h := number_of_switchSlot (K := K) x (.inr (.inr (.inr (b, j))))
  cases b <;> simpa [shape, switchSlotEquiv, reserveSlot, Equiv.sumCongr_apply, boolIndex,
    Equiv.prodCongr_apply, finProdFinEquiv_apply_val, finSumFinEquiv_apply_right,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem number_clause {n m K : ℕ} (c : Clause n m) :
    (number K n m (.clause c)).val = n * m * switchWidth K + clauseCode c * clauseWidth K := by
  simpa [shape, finSumFinEquiv_apply_left] using (number_of_clauseSlot (K := K) c (.inl 0))

private theorem number_tail {n m K : ℕ} (c : Clause n m) (j : Fin (K - 3)) :
    (number K n m (.tail c j)).val =
      n * m * switchWidth K + clauseCode c * clauseWidth K + (j.val + 1) := by
  simpa [shape, finSumFinEquiv_apply_right, Nat.add_comm] using
    (number_of_clauseSlot (K := K) c (.inr j))

private def context (φ : DenseSAT.CNF) : Bits :=
  delimit (DenseSAT.encodeCNF φ) ++ denseFrames (DenseSAT.encodeCNF φ)

private theorem rowCount_context (φ : DenseSAT.CNF) :
    (rowCount WordWriter.input).word (context φ) = List.replicate φ.length true := by
  simp [context, rowCount, WordWriter.input, WordWriter.after, WordWriter.marks,
    denseFrames_encode]
  simpa [List.map_map, Function.comp_def] using FrameMap.frameMarks_frames (φ.map framedSlots)

private theorem frameAt_list (ps : List Bits) (j : ℕ) :
    frameAt (encodeNat j) (ps.map delimit).flatten = ps.getD j [] := by
  simp [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem frame_slot (φ : DenseSAT.CNF) (r : Fin φ.length) (j : ℕ) :
    frameAt (encodeNat j) (frameAt (encodeNat r.val) (denseFrames (DenseSAT.encodeCNF φ))) =
      (φ[r.val][j]?.map encodeSlot).getD [] := by
  rw [denseFrames_encode]
  rw [show (φ.map fun c => delimit (framedSlots c)) = (φ.map framedSlots).map delimit by
    simp [List.map_map, Function.comp_def]]
  rw [frameAt_list, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  unfold framedSlots
  rw [show (φ[r.val].map fun o => delimit (encodeSlot o)) = (φ[r.val].map encodeSlot).map delimit by
    simp [List.map_map, Function.comp_def]]
  rw [frameAt_list, List.getD_eq_getElem?_getD, List.getElem?_map]

private theorem hit_slot (φ : DenseSAT.CNF) (r : Fin φ.length) {n : ℕ} (j : Fin n) (b : Bool) :
    let p := frameAt (encodeNat j.val)
      (frameAt (encodeNat r.val) (denseFrames (DenseSAT.encodeCNF φ)))
    (p.headD false && (if b then !p.tail.headD false else p.tail.headD false)) = true ↔
      matrix φ n r j = some b := by
  dsimp only
  rw [frame_slot]
  unfold matrix
  cases φ[r.val][j.val]? with
  | none => simp
  | some o => cases o with
    | none => simp [encodeSlot]
    | some q => cases q <;> cases b <;> decide

private theorem grid_apply (body : WordWriter) (φ : DenseSAT.CNF) :
    (grid body).word (context φ) =
      (copies (DenseSAT.encodeCNF φ).length φ.length).flatMap fun (j, r) =>
        body.word (cursor (cursor (context φ) j.val) r.val) := by
  have h (j : ℕ) : ((rowCount WordWriter.input.after).word (cursor (context φ) j)).length =
      φ.length := by
    change (FrameMap.frameMarks (afterFrame (afterFrame (cursor (context φ) j)))).length = _
    rw [cursor, afterFrame_delimit]
    exact congrArg List.length (rowCount_context φ) |>.trans (List.length_replicate ..)
  have hf : firstFrame (context φ) = DenseSAT.encodeCNF φ := by simp [context]
  change (List.range (firstFrame (context φ)).length).flatMap
    (fun j => (List.range ((rowCount WordWriter.input.after).word
      (cursor (context φ) j)).length).flatMap fun r =>
        body.word (cursor (cursor (context φ) j) r)) = _
  simp only [hf, h, ← List.map_coe_finRange_eq_range, copies, List.product, List.flatMap_map,
    List.flatMap_assoc]

private theorem rows_apply (body : WordWriter) (φ : DenseSAT.CNF) :
    (rows body).word (context φ) = (List.finRange φ.length).flatMap fun r =>
      body.word (cursor (context φ) r.val) := by
  change (List.range ((rowCount WordWriter.input).word (context φ)).length).flatMap _ = _
  simp only [rowCount_context, List.length_replicate, ← List.map_coe_finRange_eq_range,
    List.flatMap_map]
  rfl

private def encodedEdgesFrom {n m K : ℕ} (a : Fin m → Fin n → Option Bool)
    (u : Vertex (Copy n m) (Clause n m) K) : Bits :=
  (outgoing a u).flatMap fun v =>
    delimit (bitEncode ((number K n m u).val, (number K n m v).val))

private theorem preceding {m : ℕ} {r : Fin m} (args : Bits) (rWord mWord : WordWriter)
    (hr : rWord.word args = List.replicate r.val false)
    (hm : (mWord.word args).length = m) :
    (previous rWord mWord).value args = (prevRow r).val := by
  by_cases hz : r.val = 0 <;>
    simp [previous, NumberWriter.ofLength, WordWriter.branch, WordWriter.tail,
      hr, prevRow, hz, hm]

private theorem copyEdges_apply (K : ℕ) (φ : DenseSAT.CNF)
    (x : Copy (DenseSAT.encodeCNF φ).length φ.length) :
    (copyEdges K).word (cursor (cursor (context φ) x.1.val) x.2.val) =
      (switchVertices (K := K) x).flatMap (encodedEdgesFrom (matrix φ _)) := by
  rcases x with ⟨j, r⟩
  let w := cursor (cursor (context φ) j.val) r.val
  have mark : (FrameMap.frameMarks (denseFrames (DenseSAT.encodeCNF φ))).length = φ.length := by
    have h := congrArg List.length (rowCount_context φ)
    simpa [context, rowCount, WordWriter.after, WordWriter.marks, WordWriter.input] using h
  have prev : (previous WordWriter.input.first (rowCount WordWriter.input.after.after)).value w =
      (prevRow r).val := by
    apply preceding w _ _ (by simp [w, cursor, WordWriter.first, WordWriter.input])
    simpa [w, cursor, context, rowCount, WordWriter.after, WordWriter.marks, WordWriter.input]
      using mark
  let input := WordWriter.input
  have col : (input.after.first.word w).length = j.val := by
    simp [input, w, WordWriter.after, WordWriter.first, WordWriter.input, cursor]
  have row : (input.first.word w).length = r.val := by
    simp [input, w, WordWriter.first, WordWriter.input, cursor]
  have cols : (input.after.after.first.word w).length = (DenseSAT.encodeCNF φ).length := by
    simp [input, w, WordWriter.after, WordWriter.first, WordWriter.input, cursor, context]
  have rows : ((rowCount input.after.after).word w).length = φ.length := by
    simpa [input, w, rowCount, WordWriter.after, WordWriter.marks, WordWriter.input, cursor,
      context] using mark
  have slots (b) :
      hit (slotWriter input.after.first input.first input.after.after.after) b w = true ↔
        matrix φ _ r j = some b := by
    simpa [slotWriter, hit, input, w, WordWriter.input, WordWriter.first, WordWriter.after,
      cursor, context] using hit_slot φ r j b
  dsimp only [input] at col row cols rows slots
  have reserve (b : Bool) (t : Fin K) :
      encodedEdgesFrom (matrix φ _) (.reserve (j, r) b t) =
        delimit (bitEncode (copyCode (j, r) * switchWidth K + reserveSlot K b t.val,
        copyCode (j, r) * switchWidth K + (if t.val + 1 < K then reserveSlot K b (t.val + 1)
          else literalSlot K b))) := by
    unfold encodedEdgesFrom
    simp only [outgoing]
    split <;> simp [number_reserve, number_literal, *]
  have lit (b : Bool) :
      encodedEdgesFrom (K := K) (matrix φ _) (.literal (j, r) b) =
        delimit (bitEncode
          (copyCode (j, r) * switchWidth K + literalSlot K b,
            ((DenseSAT.encodeCNF φ).length * φ.length * switchWidth K +
              copyCode (j, if b then prevRow r else r) * clauseWidth K))) ++
        (if matrix φ _ r j = some b then
          delimit (bitEncode (copyCode (j, r) * switchWidth K + literalSlot K b,
            (DenseSAT.encodeCNF φ).length * φ.length * switchWidth K +
              ((DenseSAT.encodeCNF φ).length * φ.length + r.val) * clauseWidth K))
          else []) := by
    by_cases ht : matrix φ _ r j = some b
    · simp [encodedEdgesFrom, outgoing, incidence, ht, number_literal, number_clause, clauseCode]
    · simp [encodedEdgesFrom, outgoing, incidence, ht, number_literal, number_clause, clauseCode]
  have leaves :
      encodedEdgesFrom (K := K) (matrix φ _) (.switch (j, r)) =
        ((List.finRange (K - 1)).flatMap fun t =>
          delimit (bitEncode (copyCode (j, r) * switchWidth K,
            copyCode (j, r) * switchWidth K + (t.val + 1)))) ++
        (delimit (bitEncode (copyCode (j, r) * switchWidth K,
          copyCode (j, r) * switchWidth K + literalSlot K false)) ++
        delimit (bitEncode (copyCode (j, r) * switchWidth K,
          copyCode (j, r) * switchWidth K + literalSlot K true))) := by
    simp [encodedEdgesFrom, outgoing, number_switch, number_leaf, number_literal, List.flatMap_map]
  change (copyEdges K).word w = _
  have leaf (t : Fin (K - 1)) :
      encodedEdgesFrom (K := K) (matrix φ _) (.leaf (j, r) t) = [] := rfl
  simp only [switchVertices, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_map, leaves, leaf, lit, reserve, List.append_nil]
  have emptyLeaves : (List.finRange (K - 1)).flatMap (fun _ => ([] : Bits)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  simp only [copyEdges, WordWriter.concat_apply, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, WordWriter.branch, WordWriter.const,
    edgeItem_word, switchNumber, clauseNumber, copyIndex, NumberWriter.add, NumberWriter.mul,
    NumberWriter.ofLength, NumberWriter.const, col, row, cols, rows, prev, slots, copyCode,
    emptyLeaves, List.append_nil, List.append_assoc, Nat.add_zero,
    Bool.false_eq_true, ite_false, ite_true]

private theorem copyClause_apply (K : ℕ) {n m : ℕ}
    (a : Fin m → Fin n → Option Bool) (c : Clause n m)
    (u v w : NumberWriter) (s : Bits) (hu : u.value s = n) (hv : v.value s = m)
    (hw : w.value s = clauseCode c) :
    (copyClause K u v w).word s = (clauseVertices (K := K) c).flatMap (encodedEdgesFrom a) := by
  have head : encodedEdgesFrom (K := K) a (.clause c) =
      if 0 < K - 3 then
        delimit (bitEncode (n * m * switchWidth K + clauseCode c * clauseWidth K,
          n * m * switchWidth K + clauseCode c * clauseWidth K + 1))
      else [] := by
    simp only [encodedEdgesFrom, outgoing]
    split <;> simp [number_clause, number_tail, *]
  have tail (j : Fin (K - 3)) : encodedEdgesFrom a (.tail c j) =
      if j.val + 1 < K - 3 then
        delimit (bitEncode (n * m * switchWidth K + clauseCode c * clauseWidth K + (j.val + 1),
          n * m * switchWidth K + clauseCode c * clauseWidth K + (j.val + 1 + 1)))
      else [] := by
    simp only [encodedEdgesFrom, outgoing]
    split <;> simp [number_tail, *]
  simp only [copyClause, WordWriter.concat_apply, clauseWidth, Nat.add_comm 1,
    List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    clauseVertices, head, tail, edgeItem, clauseNumber, WordWriter.pack, WordWriter.const,
    NumberWriter.code, NumberWriter.const, NumberWriter.add, NumberWriter.mul,
    Nat.add_zero, List.append_nil]
  simp only [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  · split <;> simp_all
    rfl
  · apply List.flatMap_congr
    intro j hj
    split <;> split <;> first | rfl | omega | (simp_all; rfl)

private theorem copyOrigins_apply {K : ℕ} (hK : 4 ≤ K) (φ : DenseSAT.CNF)
    (x : Copy (DenseSAT.encodeCNF φ).length φ.length) :
    (copyOrigins K).word (cursor (cursor (context φ) x.1.val) x.2.val) =
      ((switchVertices (K := K) x).filter begins).flatMap fun v =>
        delimit (bitEncode ((number K _ _ v).val)) := by
  have mark : (FrameMap.frameMarks (denseFrames (DenseSAT.encodeCNF φ))).length = φ.length := by
    have h := congrArg List.length (rowCount_context φ)
    simpa [context, rowCount, WordWriter.after, WordWriter.marks, WordWriter.input] using h
  have reserves (b : Bool) :
      ((List.finRange K).map
        (.reserve x b : Fin K → Vertex _ (Clause (DenseSAT.encodeCNF φ).length φ.length) K)).filter
        begins =
        [.reserve x b ⟨0, by omega⟩] := by
    cases K with
    | zero => omega
    | succ K =>
      simp [List.finRange_succ, List.filter_map, begins, Function.comp_def]
  have leaves : ((List.finRange (K - 1)).map
      (.leaf x : Fin (K - 1) → Vertex _ (Clause (DenseSAT.encodeCNF φ).length φ.length) K)).filter
        begins = [] := by
    simp [List.filter_map, Function.comp_def, begins]
  have orig : (switchVertices (K := K) x).filter begins =
      [.switch x, .reserve x false ⟨0, by omega⟩, .reserve x true ⟨0, by omega⟩] := by
    simp only [switchVertices, List.filter_append, reserves, leaves]
    rfl
  rw [orig]
  simp only [copyOrigins, WordWriter.concat_apply, List.flatMap_map,
    NumberWriter.item, NumberWriter.code, WordWriter.pack, WordWriter.const, switchNumber,
    copyIndex, NumberWriter.add, NumberWriter.mul, NumberWriter.ofLength, NumberWriter.const,
    rowCount, WordWriter.input, WordWriter.first, WordWriter.after, WordWriter.marks,
    cursor, context, firstFrame_delimit, afterFrame_delimit, id_eq, List.length_replicate, mark]
  simp [number_switch, number_reserve]

private theorem serialize_apply {K : ℕ} (hK : 4 ≤ K) (φ : DenseSAT.CNF) :
    (serialize K).word (DenseSAT.encodeCNF φ) =
      bitEncode (gadget K (matrix φ (DenseSAT.encodeCNF φ).length)) := by
  let n := (DenseSAT.encodeCNF φ).length
  let m := φ.length
  have mark : (FrameMap.frameMarks (denseFrames (DenseSAT.encodeCNF φ))).length = m := by
    have h := congrArg List.length (rowCount_context φ)
    simpa [m, context, rowCount, WordWriter.after, WordWriter.marks, WordWriter.input] using h
  have copyTail (x : Copy n m) :
      (implicationTails K).word (cursor (cursor (context φ) x.1.val) x.2.val) =
        (clauseVertices (K := K) (.inl x)).flatMap (encodedEdgesFrom (matrix φ n)) := by
    unfold implicationTails
    apply copyClause_apply
    · simp [NumberWriter.ofLength, WordWriter.first, WordWriter.input, WordWriter.after,
        cursor, context, n]
    · simpa [NumberWriter.ofLength, WordWriter.input, WordWriter.after, rowCount, WordWriter.marks,
        cursor, context] using mark
    · simp [copyIndex, NumberWriter.ofLength, NumberWriter.mul, NumberWriter.add, WordWriter.first,
        WordWriter.input, WordWriter.after, cursor, context, rowCount, WordWriter.marks, mark,
        clauseCode, m]
  have rowTail (r : Fin m) :
      (inputTails K).word (cursor (context φ) r.val) =
        (clauseVertices (K := K) (.inr r)).flatMap (encodedEdgesFrom (matrix φ n)) := by
    unfold inputTails
    apply copyClause_apply
    · simp [NumberWriter.ofLength, WordWriter.first, WordWriter.input, WordWriter.after,
        cursor, context, n]
    · simpa [NumberWriter.ofLength, WordWriter.input, WordWriter.after, rowCount, WordWriter.marks,
        cursor, context] using mark
    · simp [NumberWriter.ofLength, NumberWriter.mul, NumberWriter.add, WordWriter.first,
        WordWriter.input, WordWriter.after, cursor, context, rowCount, WordWriter.marks, mark,
        clauseCode, n, m]
  have hEdges :
      (grid (copyEdges K)).word (context φ) ++ ((grid (implicationTails K)).word (context φ) ++
        (rows (inputTails K)).word (context φ)) =
          bitEncode (edgeList K (matrix φ n)) := by
    rw [grid_apply, grid_apply, rows_apply, bitEncode_eq_flatMap]
    simp only [copyEdges_apply, copyTail, rowTail, edgeList, vertices, List.flatMap_append,
      List.flatMap_assoc, List.flatMap_map]
    rfl
  have hBase :
      (grid (copyOrigins K)).word (context φ) = bitEncode (baseList K n m) := by
    rw [grid_apply, bitEncode_eq_flatMap]
    simp only [copyOrigins_apply hK, baseList, vertices, List.filter_append, List.filter_flatMap,
      List.flatMap_append, List.flatMap_assoc, List.flatMap_map]
    have hz (c : Clause n m) : (clauseVertices (K := K) c).filter begins = [] := by
      simp [clauseVertices, List.filter_map, Function.comp_def, begins]
    have empty {α : Type} (xs : List α) : xs.flatMap (fun _ => ([] : Bits)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    simp [hz, empty, n, m]
  change delimit (encodeNat (vertexCount K ((firstFrame (context φ)).length)
      ((rowCount WordWriter.input).word (context φ)).length)) ++
    (delimit ((grid (copyEdges K)).word (context φ) ++
      ((grid (implicationTails K)).word (context φ) ++ (rows (inputTails K)).word (context φ))) ++
      (grid (copyOrigins K)).word (context φ)) = _
  rw [hEdges, hBase, rowCount_context, List.length_replicate]
  simp only [context, firstFrame_delimit]
  rfl

private theorem serialize_correct {K : ℕ} (hK : 4 ≤ K) (φ : DenseSAT.CNF) :
    minimumBroadcastTimeFixedKDec K ((serialize K).word (DenseSAT.encodeCNF φ)) = true ↔
      DenseSAT.SAT (DenseSAT.encodeCNF φ) := by
  rw [serialize_apply hK]
  simp only [minimumBroadcastTimeFixedKDec, bitDecode_bitEncode, decide_eq_true_eq,
    gadget_wellFormed hK, true_and, gadget_correct hK, satisfied_incidence_iff]
  exact (matrix_sat φ _ (bound_width φ)).symm

open Cslib.Complexity.CookLevin.Hardness Cslib.Complexity.DenseSAT in
/-- The fixed-bound SAT reduction produces a well-formed broadcast instance even on inputs
that do not encode a formula. -/
theorem exists_wellFormed_reduction (K : ℕ) (hK : 4 ≤ K) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, ∃ i,
      f x = bitEncode i ∧ WellFormed (withBound K i) ∧
      Cslib.CookLevin.satDec x = minimumBroadcastTimeFixedKDec K (f x) := by
  obtain ⟨p, R, ⟨V₀⟩, hR⟩ := Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  let V : Turing.TM2ComputableInPolyTime Verifier.pairEncode (fun b : Bool => [b]) (R ∘ id) :=
    TM2Composition.compComputable ToCanonical.computable V₀
  refine ⟨(serialize K).word ∘ red V p, (isPolyTime_red V p).comp (serialize K).poly, fun x => ?_⟩
  have hc := v_correct V (R := fun a w => R (a, w) = true)
    (L' := fun a => Cslib.CookLevin.satDec a = true) (fun _ => Iff.rfl) hR x
  have he : ∃ φ, red V p x = DenseSAT.encodeCNF φ := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := he
  refine ⟨_, ?_, gadget_wellFormed hK (matrix φ (DenseSAT.encodeCNF φ).length), ?_⟩
  · rw [Function.comp_apply, hφ, serialize_apply hK]
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, hφ, serialize_correct hK, ← hφ]
  exact hc

/-- **SAT reduces to MINIMUM BROADCAST TIME for every fixed `K ≥ 4`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND49], comment (Garey and
Johnson, unpublished). -/
public theorem satDec_polyManyOneRed_minimumBroadcastTimeFixedK (K : ℕ) (hK : 4 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (minimumBroadcastTimeFixedKDec K) := by
  obtain ⟨f, hf, h⟩ := exists_wellFormed_reduction K hK
  exact ⟨f, hf, fun x => (h x).choose_spec.2.2⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
