/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessorsDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Hardness of no-wait flow shops with a fixed number of processors

We turn three-coloring into constraints requiring exactly one of three switches to be
active. A switch chooses a perfect matching in a cycle. A fixed wiring of their ports gives
one tour precisely when the constraints hold. Sliding windows of four task lengths enforce
the switches by comparisons of three prefix sums. Subsequent processors take one time unit.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Port := ℕ × ℕ
private abbrev Wire := Port × Port

private def Hit (s : ℕ → Bool) (r : Row) : Prop :=
  (s r.1).toNat + (s r.2.1).toNat + (s r.2.2).toNat = 1

private def Proper (n : ℕ) (r : Row) : Prop :=
  0 < r.1 ∧ r.1 ≤ n ∧ 0 < r.2.1 ∧ r.2.1 ≤ n ∧ 0 < r.2.2 ∧ r.2.2 ≤ n ∧
    r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2

private def touches (v : ℕ) (r : Row) : Bool :=
  decide (v = r.1) || decide (v = r.2.1) || decide (v = r.2.2)

/-- Port zero in each switch is on the backbone. Each occurrence adds four ports. -/
private def top (rs : List Row) (v : ℕ) : ℕ := 4 * (rs.filter (touches v)).length

private def port (rs : List Row) (v i : ℕ) : Port := (v, top rs v + i)

/-- Wiring for a triple, in three groups of four input ports. The three possible
single hits thread all twelve ports; the other five choices leave a closed circuit. -/
private def piece (rs : List Row) (r : Row) : List Wire :=
  let a := port rs r.1
  let b := port rs r.2.1
  let c := port rs r.2.2
  [(a 1, b 4), (a 2, c 1), (a 3, c 4), (a 4, a 1),
   (b 1, c 2), (b 2, a 4), (b 3, b 1), (b 4, c 3),
   (c 1, b 2), (c 2, a 3), (c 3, a 2), (c 4, b 3)]

private def pieces : List Row → List Wire
  | [] => []
  | r :: rs => piece rs r ++ pieces rs

private def spine (n : ℕ) : List Wire :=
  ((n, 0), (0, 0)) :: (List.range n).map fun i => ((i, 0), (i + 1, 0))

private def wires (n : ℕ) (rs : List Row) : List Wire := spine n ++ pieces rs

private def back (rs : List Row) (s : ℕ → Bool) (p : Port) : Port :=
  (p.1, if s p.1 then if p.2 = 0 then top rs p.1 else p.2 - 1 else p.2)

private theorem top_cons (r : Row) (rs : List Row) (v : ℕ) :
    top (r :: rs) v = top rs v + if touches v r then 4 else 0 := by
  simp only [top, List.filter_cons]
  split <;> simp [Nat.mul_add]

private theorem top_le (rs : List Row) (v : ℕ) : top rs v ≤ 4 * rs.length :=
  Nat.mul_le_mul_left _ (List.length_filter_le _ _)

private theorem top_zero {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r) : top rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨ha, _, hb, _, hc, _⟩ := h r (by simp)
    rw [top_cons, ih (fun u hu => h u (by simp [hu]))]
    simp [touches, ha.ne, hb.ne, hc.ne]

private def Valid (n : ℕ) (rs : List Row) (p : Port) : Prop :=
  p.1 ≤ n ∧ p.2 ≤ top rs p.1

private theorem piece_ports {n : ℕ} {r : Row} (h : Proper n r) (rs : List Row)
    (f : Wire → Port) (hf : f = Prod.fst ∨ f = Prod.snd) :
    ((piece rs r).map f).Nodup ∧ ∀ v i, (v, i) ∈ (piece rs r).map f ↔
      touches v r ∧ top rs v < i ∧ i ≤ top rs v + 4 := by
  obtain ⟨a, b, c⟩ := r
  obtain ⟨_, _, _, _, _, _, hab, hac, hbc⟩ := h
  change a ≠ b at hab
  change a ≠ c at hac
  change b ≠ c at hbc
  constructor
  · rcases hf with rfl | rfl <;>
      simp [piece, port, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  · intro v i
    by_cases ha : v = a
    · subst v
      rcases hf with rfl | rfl <;> simp [piece, port, touches, hab, hac] <;> omega
    by_cases hb : v = b
    · subst v
      rcases hf with rfl | rfl <;> simp [piece, port, touches, ha, hbc] <;> omega
    by_cases hc : v = c
    · subst v
      rcases hf with rfl | rfl <;> simp [piece, port, touches, ha, hb] <;> omega
    rcases hf with rfl | rfl <;> simp [piece, port, touches, ha, hb, hc]

private theorem pieces_ports {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r)
    (f : Wire → Port) (hf : f = Prod.fst ∨ f = Prod.snd) :
    ((pieces rs).map f).Nodup ∧ ∀ v i, (v, i) ∈ (pieces rs).map f ↔
      v ≤ n ∧ 0 < i ∧ i ≤ top rs v := by
  induction rs with
  | nil => simp [pieces, top]; omega
  | cons r rs ih =>
    have hr := h r (by simp)
    obtain ⟨hn, hm⟩ := piece_ports hr rs f hf
    obtain ⟨hn', hm'⟩ := ih (fun t ht => h _ (by simp [ht]))
    rw [pieces, List.map_append]
    constructor
    · refine List.nodup_append.2 ⟨hn, hn', ?_⟩
      rintro ⟨v, i⟩ hi _ hj rfl
      exact (hm _ _ |>.mp hi).2.1.not_ge ((hm' _ _).mp hj).2.2
    · intro v i
      rw [List.mem_append, hm, hm', top_cons]
      by_cases ht : touches v r = true
      · have hv : v ≤ n := by
          simp [touches] at ht
          unfold Proper at hr
          omega
        simp only [ht, ↓reduceIte, true_and]
        omega
      · simp [ht]

private theorem ports {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r)
    (f : Wire → Port) (hf : f = Prod.fst ∨ f = Prod.snd) :
    ((wires n rs).map f).Nodup ∧ ∀ p, p ∈ (wires n rs).map f ↔ Valid n rs p := by
  have hs : ((spine n).map f).Nodup ∧ ∀ v i, (v, i) ∈ (spine n).map f ↔ v ≤ n ∧ i = 0 := by
    rcases hf with rfl | rfl
    · simp [spine, Function.comp_def, List.nodup_map_iff_inj_on List.nodup_range]
      grind
    · constructor
      · simp [spine, Function.comp_def, List.nodup_map_iff_inj_on List.nodup_range]
      · intro v i
        cases v <;> simp [spine, eq_comm]
  obtain ⟨hn, hm⟩ := pieces_ports h f hf
  rw [wires, List.map_append]
  constructor
  · refine List.nodup_append.2 ⟨hs.1, hn, ?_⟩
    rintro ⟨v, i⟩ hi _ hj rfl
    exact ((hm _ _).mp hj).2.1.ne' ((hs.2 _ _).mp hi).2
  · rintro ⟨v, i⟩
    rw [List.mem_append, hs.2, hm]
    simp only [Valid]
    omega

private abbrev Index (n : ℕ) (rs : List Row) := Fin (wires n rs).length
private abbrev Socket (n : ℕ) (rs : List Row) := {p // Valid n rs p}

private noncomputable def socket {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r)
    (f : Wire → Port) (hf : f = Prod.fst ∨ f = Prod.snd) : Index n rs ≃ Socket n rs :=
  Equiv.ofBijective (fun i => ⟨f ((wires n rs).get i), (ports h f hf).2 _ |>.mp
    (List.mem_map_of_mem ((wires n rs).get_mem i))⟩) (by
      constructor
      · intro i j e
        apply Fin.ext
        have he := congrArg Subtype.val e
        change f ((wires n rs).get i) = f ((wires n rs).get j) at he
        have e' := (ports h f hf).1.injective_get
          (a₁ := ⟨i, by simp⟩) (a₂ := ⟨j, by simp⟩) (by simpa using he)
        have hval := congrArg Fin.val e'
        exact hval
      · rintro ⟨p, hp⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (((ports h f hf).2 _).mpr hp)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
        exact ⟨i, rfl⟩)

noncomputable section

private abbrev entry {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r) :=
  socket h Prod.fst (.inl rfl)

private abbrev exitPort {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r) :=
  socket h Prod.snd (.inr rfl)

private def predPort (s : ℕ → Bool) (p : Port) : Port :=
  (p.1, if s p.1 then p.2 - 1 else p.2)

/-- When exactly one switch is active, its incoming value reaches every new port. -/
private theorem piece_hit {s : ℕ → Bool} {r : Row} {rs : List Row} (hs : Hit s r)
    (t : Port → Prop) (he : ∀ w ∈ piece rs r, t (predPort s w.1) = t w.2) :
    ∃ v, touches v r ∧ s v ∧ ∀ p ∈ (piece rs r).map Prod.snd, t p = t (v, top rs v) := by
  obtain ⟨a, b, c⟩ := r
  simp only [piece, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, port, predPort] at he
  simp only [Hit] at hs
  cases ha : s a <;> cases hb : s b <;> cases hc : s c <;>
    simp [ha, hb, hc] at hs he
  · refine ⟨c, by simp [touches], hc, ?_⟩
    simp [piece, port]
    grind (splits := 25)
  · refine ⟨b, by simp [touches], hb, ?_⟩
    simp [piece, port]
    grind (splits := 25)
  · refine ⟨a, by simp [touches], ha, ?_⟩
    simp [piece, port]
    grind (splits := 25)

/-- Each invalid choice leaves a nonempty set of outputs closed backwards. -/
private theorem piece_miss {n : ℕ} {s : ℕ → Bool} {r : Row} (rs : List Row)
    (hr : Proper n r) (hs : ¬Hit s r) :
    ∃ T : List Port, T ≠ [] ∧ T ⊆ (piece rs r).map Prod.snd ∧
      ∀ w ∈ piece rs r, w.2 ∈ T → predPort s w.1 ∈ T := by
  obtain ⟨a, b, c⟩ := r
  simp only [Proper] at hr
  obtain ⟨_, _, _, _, _, _, hab, hac, hbc⟩ := hr
  simp only [Hit] at hs
  cases ha : s a <;> cases hb : s b <;> cases hc : s c <;> simp [ha, hb, hc] at hs
  · refine ⟨_, ?_, List.Subset.refl ((piece rs (a, b, c)).map Prod.snd), ?_⟩
    · simp [piece]
    · simp [piece, port, predPort, ha, hb, hc]
  · refine ⟨[port rs c 3, port rs b 3], by simp, ?_, ?_⟩
    · simp [List.subset_def, piece]
    · simp [piece, port, predPort, ha, hb, hc, hab, hac, hbc, Ne.symm hbc]
  · refine ⟨[port rs a 1, port rs c 1, port rs a 3], by simp, ?_, ?_⟩
    · simp [List.subset_def, piece]
    · simp [piece, port, predPort, ha, hb, hc, hac, hbc, Ne.symm hab, Ne.symm hac]
  · refine ⟨[port rs a 2, port rs c 3, port rs c 4, port rs b 3], by simp, ?_, ?_⟩
    · simp [List.subset_def, piece]
    · simp [piece, port, predPort, ha, hb, hc, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  · refine ⟨[port rs c 3, port rs b 3], by simp, ?_, ?_⟩
    · simp [List.subset_def, piece]
    · simp [piece, port, predPort, ha, hb, hc, hab, hac, hbc, Ne.symm hbc]

private theorem pieces_hit {n : ℕ} {s : ℕ → Bool} {rs : List Row}
    (hr : ∀ r ∈ rs, Proper n r) (hs : ∀ r ∈ rs, Hit s r) (t : Port → Prop)
    (he : ∀ w ∈ pieces rs, t (predPort s w.1) = t w.2) :
    (∀ v, s v → t (v, top rs v) = t (v, 0)) ∧
    ∀ p ∈ (pieces rs).map Prod.snd, ∃ v ≤ n, t p = t (v, 0) := by
  induction rs with
  | nil => simp [pieces, top]
  | cons r rs ih =>
    obtain ⟨ht, hp⟩ := ih (fun u h => hr u (List.mem_cons_of_mem _ h))
      (fun u h => hs u (List.mem_cons_of_mem _ h)) (fun w h => he w (List.mem_append_right _ h))
    have hit := hs r (by simp)
    have proper := hr r (by simp)
    obtain ⟨u, hu, su, eq⟩ := piece_hit hit t (rs := rs)
      (fun w h => he w (List.mem_append_left _ h))
    constructor
    · intro v hv
      rw [top_cons]
      split
      · rename_i hvr
        have ev : u = v := by
          simp [touches] at hu hvr
          unfold Hit at hit
          grind [Bool.toNat]
        subst v
        apply Eq.trans _ (ht u su)
        exact eq _ (((piece_ports proper rs Prod.snd (.inr rfl)).2 _ _).mpr
          ⟨hu, by omega, le_rfl⟩)
      · exact ht v hv
    · intro p h
      rw [pieces, List.map_append, List.mem_append] at h
      rcases h with h | h
      · refine ⟨u, ?_, (eq p h).trans (ht u su)⟩
        simp [touches] at hu
        unfold Proper at proper
        omega
      exact hp p h

private theorem network_hit {n : ℕ} {s : ℕ → Bool} {rs : List Row}
    (hr : ∀ r ∈ rs, Proper n r) (hs : ∀ r ∈ rs, Hit s r) (t : Port → Prop)
    (he : ∀ w ∈ wires n rs, t (back rs s w.1) = t w.2) :
    ∀ p, Valid n rs p → t p = t (0, 0) := by
  have sub (w) (hw : w ∈ pieces rs) : t (predPort s w.1) = t w.2 := by
    have hp := ((pieces_ports hr Prod.fst (.inl rfl)).2 w.1.1 w.1.2).mp
      (List.mem_map_of_mem hw)
    simpa [back, predPort, hp.2.1.ne'] using he w (List.mem_append_right _ hw)
  obtain ⟨ht, hp⟩ := pieces_hit hr hs t sub
  have base (v : ℕ) (hv : v ≤ n) : t (v, 0) = t (0, 0) := by
    induction v with
    | zero => rfl
    | succ v ih =>
      have hh := he ((v, 0), (v + 1, 0)) (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩)))
      rw [← hh]
      by_cases e : s v <;> simp [back, e, ht, ih (by omega)]
  rintro ⟨v, i⟩ hv
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact base v hv.1
  obtain ⟨u, hu, heq⟩ := hp _ (((pieces_ports hr Prod.snd (.inr rfl)).2 v i).mpr
    ⟨hv.1, hi, hv.2⟩)
  exact heq.trans (base u hu)

private theorem network_miss {n : ℕ} {rs : List Row} {s : ℕ → Bool}
    (hr : ∀ r ∈ rs, Proper n r) (hs : ¬∀ r ∈ rs, Hit s r) :
    ∃ T : List Port, (0, 0) ∉ T ∧ (∃ p ∈ T, Valid n rs p) ∧
      ∀ w ∈ wires n rs, w.2 ∈ T → back rs s w.1 ∈ T := by
  push Not at hs
  obtain ⟨r, hr', hm⟩ := hs
  obtain ⟨l, l', heq⟩ := List.append_of_mem hr'
  have sub : piece l' r ⊆ pieces rs := by
    rw [heq]
    clear heq
    induction l with
    | nil => exact List.subset_append_left _ _
    | cons a l ih => exact fun _ h => List.mem_append_right _ (ih h)
  obtain ⟨T, ht, hsub, hc⟩ := piece_miss l' (hr r hr') hm
  have sub' : T ⊆ (pieces rs).map Prod.snd := fun _ e => List.map_subset _ sub (hsub e)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro h
    exact (Nat.lt_irrefl 0) (((pieces_ports hr Prod.snd (.inr rfl)).2 _ _).mp (sub' h)).2.1
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ ht
    refine ⟨p, hp, ((ports hr Prod.snd (.inr rfl)).2 _).mp ?_⟩
    rw [wires, List.map_append]
    exact List.mem_append_right _ (sub' hp)
  · intro w hw h
    obtain ⟨z, hz, e⟩ := List.mem_map.mp (hsub h)
    have hzw : z = w := List.inj_on_of_nodup_map (ports hr Prod.snd (.inr rfl)).1
      (List.mem_append_right _ (sub hz)) hw e
    subst z
    have hpos := (((pieces_ports hr Prod.fst (.inl rfl)).2 w.1.1 w.1.2).mp
      (List.mem_map_of_mem (sub hz))).2.1
    simpa [back, predPort, hpos.ne'] using hc w hz h

/-! ### Tours -/

open Equiv.Perm

/-- The permutation sends a job (or wire) to its predecessor in the tour. -/
private def Tour {α : Type} (R : α → α → Prop) : Prop :=
  ∃ f : Equiv.Perm α, f.IsCycleOn Set.univ ∧ ∀ i, R (f i) i

private theorem cyclic {α : Type} (f : Equiv.Perm α)
    (h : ∀ t : α → Prop, (∀ x, t (f x) = t x) → ∀ x y, t x = t y) :
    f.IsCycleOn Set.univ := by
  refine ⟨f.bijective.bijOn_univ, fun x _ y _ => ?_⟩
  exact (h (f.SameCycle x) (fun _ => propext sameCycle_apply_right) x y) ▸ SameCycle.rfl

private theorem invariant {α : Type} [Finite α] {f : Equiv.Perm α} (h : f.IsCycleOn Set.univ)
    (t : α → Prop) (ht : ∀ x, t x → t (f x)) (x y : α) (hx : t x) : t y := by
  obtain ⟨k, rfl⟩ := h.exists_pow_eq' Set.finite_univ (Set.mem_univ x) (Set.mem_univ y)
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ht _ ih

private def Allows (rs : List Row) (q p : Port) : Prop :=
  q.1 = p.1 ∧ (q.2 = p.2 ∨ q.2 = if p.2 = 0 then top rs p.1 else p.2 - 1)

private def switchPerm (n : ℕ) (rs : List Row) (s : ℕ → Bool) : Equiv.Perm (Socket n rs) where
  toFun p := ⟨back rs s p, p.2.1, by
    have h := p.2.2
    simp only [back]
    split_ifs <;> omega⟩
  invFun p := ⟨(p.val.1, if s p.val.1 then
      if p.val.2 = top rs p.val.1 then 0 else p.val.2 + 1 else p.val.2), p.2.1, by
    have h := p.2.2
    dsimp
    split_ifs <;> omega⟩
  left_inv p := by
    apply Subtype.ext
    have h := p.2.2
    refine Prod.ext rfl ?_
    simp only [back]
    split_ifs <;> omega
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    by_cases a : s p.val.1 <;> by_cases b : p.val.2 = top rs p.val.1 <;> simp [back, a, b]

/-- A fixed port forces the next one fixed. Propagating up to the last port
also forces port zero, hence there is only one choice per block. -/
private theorem switches {n : ℕ} {rs : List Row} (g : Equiv.Perm (Socket n rs))
    (hg : ∀ p, Allows rs (g p) p) : ∃ s, ∀ p, (g p).val = back rs s p := by
  classical
  refine ⟨fun v => decide (¬∃ p, p.val.1 = v ∧ g p = p), ?_⟩
  rintro ⟨⟨v, j⟩, hv, hj⟩
  let a (i : ℕ) (hi : i ≤ top rs v) : Socket n rs := ⟨(v, i), hv, hi⟩
  have up (i : ℕ) (hi : i ≤ top rs v) (h : g (a i hi) = a i hi) :
      ∀ k (hk : k ≤ top rs v), i ≤ k → g (a k hk) = a k hk := by
    intro k hk hle
    induction k, hle using Nat.le_induction with
    | base => exact h
    | succ k hle ih =>
      obtain ⟨h1, h2⟩ := hg (a (k + 1) hk)
      rcases h2 with h2 | h2
      · exact Subtype.ext (Prod.ext h1 h2)
      · have e : g (a (k + 1) hk) = a k (by omega) := Subtype.ext
          (Prod.ext h1 (by simpa [a] using h2))
        have := g.injective (e.trans (ih (by omega)).symm)
        exact (Nat.succ_ne_self k (congrArg (fun p : Socket n rs => p.val.2) this)).elim
  change (g (a j hj)).val = _
  simp only [back, decide_eq_true_eq]
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := hg (a j hj)
    refine Prod.ext h1 (h2.resolve_left fun e => ?_)
    exact h ⟨a j hj, rfl, Subtype.ext (Prod.ext h1 e)⟩
  · rename_i h
    obtain ⟨⟨⟨u, i⟩, hu, hi⟩, rfl, hp⟩ := not_not.mp h
    have last := up i hi hp _ le_rfl (by assumption)
    have zero : g (a 0 (by omega)) = a 0 (by omega) := by
      obtain ⟨h1, h2⟩ := hg (a 0 (by omega))
      rcases h2 with h2 | h2
      · exact Subtype.ext (Prod.ext h1 h2)
      have e := g.injective ((show g (a 0 (by omega)) = a _ le_rfl from
        Subtype.ext (Prod.ext h1 h2)).trans last.symm)
      exact (congrArg g e).trans (last.trans e.symm)
    exact congrArg Subtype.val (up 0 (by omega) zero j hj (by omega))

private theorem tour_iff {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r) :
    Tour (fun i j => Allows rs (exitPort h i) (entry h j)) ↔ ∃ s, ∀ r ∈ rs, Hit s r := by
  constructor
  · rintro ⟨f, hc, hf⟩
    let g := (entry h).symm.trans (f.trans (exitPort h))
    have hg (p) : Allows rs (g p) p := by
      obtain ⟨i, rfl⟩ := (entry h).surjective p
      simpa only [g, Equiv.trans_apply, Equiv.symm_apply_apply] using hf i
    obtain ⟨s, hs⟩ := switches g hg
    refine ⟨s, ?_⟩
    by_contra bad
    obtain ⟨T, ht, ⟨p, hp, hv⟩, closed⟩ := network_miss h bad
    obtain ⟨x, hx⟩ := (exitPort h).surjective ⟨p, hv⟩
    obtain ⟨y, hy⟩ := (exitPort h).surjective ⟨(0, 0), Nat.zero_le _, Nat.zero_le _⟩
    have step (i) (hi : (exitPort h i).val ∈ T) : (exitPort h (f i)).val ∈ T := by
      have e := hs (entry h i)
      simp only [g, Equiv.trans_apply, Equiv.symm_apply_apply] at e
      rw [e]
      exact closed _ ((wires n rs).get_mem i) hi
    have hz := invariant hc (fun i => (exitPort h i).val ∈ T) step x y (by rw [hx]; exact hp)
    rw [hy] at hz
    exact ht hz
  · rintro ⟨s, hs⟩
    let f := (entry h).trans ((switchPerm n rs s).trans (exitPort h).symm)
    have eq (i) : (exitPort h (f i)).val = back rs s (entry h i) := by
      simp only [f, Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl
    refine ⟨f, cyclic f ?_, ?_⟩
    · intro t ht x y
      let u (p : Port) := ∃ i, (exitPort h i).val = p ∧ t i
      have eu (i) : u (exitPort h i) = t i := by
        apply propext
        exact ⟨fun ⟨j, hj, h'⟩ => (exitPort h).injective (Subtype.ext hj) ▸ h',
          fun hi => ⟨i, rfl, hi⟩⟩
      have he (w) (hw : w ∈ wires n rs) : u (back rs s w.1) = u w.2 := by
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
        change u (back rs s (entry h i)) = u (exitPort h i)
        rw [← eq, eu, eu, ht]
      have hu (i) := (eu i).symm.trans (network_hit h hs u he _ (exitPort h i).property)
      exact (hu x).trans (hu y).symm
    · intro i
      rw [eq]
      unfold Allows back
      split_ifs <;> simp_all only [true_and, true_or, or_true]

/-! ### Processing times -/

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def width (rs : List Row) := 4 * rs.length + 1
private def scale (n : ℕ) (rs : List Row) := (n + 2) * width rs
private def code (rs : List Row) (p : Port) := p.1 * width rs + p.2

private theorem code_bounds {n : ℕ} {rs : List Row} {p : Port} (hp : Valid n rs p) :
    code rs p < scale n rs ∧ 0 < scale n rs ∧ p.2 < width rs := by
  have ht := hp.2.trans (top_le _ _)
  have hw : p.2 < width rs := by unfold width; omega
  have h := Nat.mul_le_mul_right (width rs) (show p.1 + 1 ≤ n + 2 from
    Nat.succ_le_succ (Nat.le_succ_of_le hp.1))
  rw [Nat.succ_mul] at h
  unfold scale code
  omega

private theorem code_lt {n : ℕ} {rs : List Row} {p q : Port} (hp : Valid n rs p)
    (h : p.1 < q.1) : code rs p < q.1 * width rs := by
  have := (code_bounds hp).2.2
  have hl := Nat.mul_le_mul_right (width rs) h
  rw [Nat.succ_mul] at hl
  unfold code
  omega

private theorem code_inj {n : ℕ} {rs : List Row} {p q : Port} (hp : Valid n rs p)
    (hq : Valid n rs q) (e : code rs p = code rs q) : p = q := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · have := code_lt hp (q := q) h
    unfold code at *
    omega
  · unfold code at e
    rw [h] at e
    exact Prod.ext h (Nat.add_left_cancel e)
  · have := code_lt hq (q := p) h
    unfold code at *
    omega

private def bonus (B : ℕ) (rs : List Row) (p : Port) :=
  if p.2 = 0 then 5 * B else if p.2 = top rs p.1 then 5 * B else 0

private def input (B : ℕ) (rs : List Row) (p : Port) : Triple :=
  let x := code rs p
  (2 + x, 60 * B - (3 * x + 2), 60 * B + 3 * x + bonus B rs p)

private def marker (B : ℕ) (rs : List Row) (p : Port) :=
  200 * B - (code rs p + bonus B rs p)

private def output (B : ℕ) (rs : List Row) (p : Port) : Triple :=
  if p.1 = 0 then (1, 1, 1) else
    let x := code rs p
    if p.2 = top rs p.1 then
      let y := p.1 * width rs
      (2 + y, 60 * B - (2 * x + (2 + y)), 65 * B + 2 * x)
    else (2 + x, 60 * B - (3 * x + 4), 60 * B + 2 * x + 2)

private def Dominates (u v : Triple) : Prop :=
  u.1 ≤ v.1 ∧ u.1 + u.2.1 ≤ v.1 + v.2.1 ∧
    u.1 + u.2.1 + u.2.2 ≤ v.1 + v.2.1 + v.2.2

private theorem input_bounds {n : ℕ} {rs : List Row} {p : Port} (hp : Valid n rs p) :
    let B := scale n rs
    let a := input B rs p
    let d := marker B rs p
    0 < a.1 ∧ a.1 ≤ 2 * B ∧ 50 * B < a.2.1 ∧ a.2.1 < 60 * B ∧
      60 * B ≤ a.2.2 ∧ a.2.2 < 70 * B ∧ 190 * B < d ∧
        a.1 + a.2.1 + a.2.2 + d = 320 * B := by
  obtain ⟨hx, hb, _⟩ := code_bounds hp
  simp only [input, marker, bonus]
  split_ifs <;> omega

private theorem output_bounds {n : ℕ} {rs : List Row} {p : Port} (hp : Valid n rs p) :
    let B := scale n rs
    let a := output B rs p
    0 < a.1 ∧ a.1 ≤ 2 * B ∧ 0 < a.2.1 ∧ 0 < a.2.2 := by
  obtain ⟨hx, hb, _⟩ := code_bounds hp
  simp only [output]
  unfold code at *
  split_ifs <;> dsimp <;> omega

/-- The first two cumulative times select an interval of codes: a pair of consecutive
ports, or the whole block for the wraparound. The third time restricts the latter to
its endpoints. Switch zero has no occurrences; its output cuts the tour open. -/
private theorem dominates {n : ℕ} {rs : List Row} {p q : Port} (hp : Valid n rs p)
    (hq : Valid n rs q) :
    Dominates (output (scale n rs) rs q) (input (scale n rs) rs p) ↔
      q.1 = 0 ∨ Allows rs q p := by
  obtain ⟨hx, hb, _⟩ := code_bounds hp
  have hy := (code_bounds hq).1
  by_cases h : q.1 = 0
  · simp only [Dominates, output, h, ↓reduceIte, true_or, iff_true]
    obtain ⟨_, _, _, _, _, _, _, _⟩ := input_bounds hp
    omega
  have h₁ : q.1 < p.1 → code rs q + 1 < code rs p ∨
      q.2 = top rs q.1 ∧ code rs q < code rs p := by
    intro he
    by_cases he' : q.2 = top rs q.1
    · have := code_lt hq (q := p) he
      exact Or.inr ⟨he', this.trans_le (Nat.le_add_right _ _)⟩
    have hv : Valid n rs (q.1, q.2 + 1) := ⟨hq.1, Nat.succ_le_of_lt (lt_of_le_of_ne hq.2 he')⟩
    have := code_lt hv (q := p) he
    simp only [code] at *
    omega
  have h₂ : p.1 < q.1 → code rs p < q.1 * width rs := fun he => code_lt hp (q := q) he
  have hp' := hp.2
  have hq' := hq.2
  simp only [Dominates, output, h, ↓reduceIte, false_or, input, bonus, Allows]
  rcases lt_trichotomy q.1 p.1 with hl | hl | hl
  · specialize h₁ hl
    unfold code at *
    split_ifs <;> dsimp <;> omega
  · unfold code at *
    rw [hl] at *
    split_ifs <;> dsimp <;> omega
  · specialize h₂ hl
    unfold code at *
    split_ifs <;> dsimp <;> omega

private def window (a : Triple) (d : ℕ) (b : Triple) : Fin 4 → Quad
  | 0 => (a.1, a.2.1, a.2.2, d)
  | 1 => (a.2.1, a.2.2, d, b.1)
  | 2 => (a.2.2, d, b.1, b.2.1)
  | _ => (d, b.1, b.2.1, b.2.2)

private def Compatible (a b : Quad) := Dominates a.2 (b.1, b.2.1, b.2.2.1)

private abbrev Job (n : ℕ) (rs : List Row) := Index n rs × Fin 4

private def four {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r) (i : Job n rs) : Quad :=
  let B := scale n rs
  window (input B rs (entry h i.1)) (marker B rs (entry h i.1)) (output B rs (exitPort h i.1)) i.2

private theorem four_pos {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r) (i : Job n rs) :
    let a := four h i
    0 < a.1 ∧ 0 < a.2.1 ∧ 0 < a.2.2.1 ∧ 0 < a.2.2.2 := by
  obtain ⟨i, k⟩ := i
  obtain ⟨_, _, _, _, _, _, _, _⟩ := input_bounds (entry h i).property
  obtain ⟨_, _, _, _⟩ := output_bounds (exitPort h i).property
  have := (code_bounds (entry h i).property).2.1
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl <;>
    simp only [four, window] <;> omega

private theorem four_sum {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r) :
    ∑ i, (four h i).1 = (wires n rs).length * (320 * scale n rs) := by
  rw [Fintype.sum_prod_type]
  have aux (i : Index n rs) : ∑ k : Fin 4, (four h (i, k)).1 = 320 * scale n rs := by
    simpa [Fin.sum_univ_succ, four, window, add_assoc] using
      (input_bounds (entry h i).property).2.2.2.2.2.2.2
  simp [aux, Index]

/-! ### Forcing consecutive windows -/

private theorem cases4 (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

private theorem second_inj {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r)
    {i j : Job n rs} (he : (four h i).2.1 = (four h j).2.1)
    (hi : 2 * scale n rs < (four h i).2.1) : i = j := by
  obtain ⟨i, k⟩ := i
  obtain ⟨j, l⟩ := j
  have eq (e : code rs (entry h i) = code rs (entry h j)) : i = j :=
    (entry h).injective (Subtype.ext (code_inj (entry h i).property (entry h j).property e))
  have hb := (code_bounds (entry h i).property).2.1
  have hx := (code_bounds (entry h i).property).1
  have hy := (code_bounds (entry h j).property).1
  obtain ⟨_, _, _, _, _, _, _, _⟩ := input_bounds (entry h i).property
  obtain ⟨_, _, _, _, _, _, _, _⟩ := input_bounds (entry h j).property
  have hu := (output_bounds (exitPort h i).property).2.1
  have hv := (output_bounds (exitPort h j).property).2.1
  rcases cases4 k with rfl | rfl | rfl | rfl <;>
    rcases cases4 l with rfl | rfl | rfl | rfl <;>
    simp only [four, window] at he hi <;> try omega
  all_goals
    refine Prod.ext (eq ?_) rfl
    simp only [input, marker, bonus] at he
    first | omega | split_ifs at he <;> omega

/-- Truncating the first and second times below `2 * B` leaves identical multisets.
Every comparison in a tour is therefore tight after truncation. Nonzero values identify
the internal joins uniquely. -/
private theorem forced {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r)
    {f : Equiv.Perm (Job n rs)} (hf : ∀ i, Compatible (four h (f i)) (four h i)) :
    ∀ i, f (i, 1) = (i, 0) ∧ f (i, 2) = (i, 1) ∧ f (i, 3) = (i, 2) := by
  let B := scale n rs
  let a (j) := (four h j).1 - 2 * B
  let b (j) := (four h j).2.1 - 2 * B
  have le (j) (_ : j ∈ Finset.univ) : b (f j) ≤ a j := Nat.sub_le_sub_right (hf j).1 _
  have sum : ∑ j, b (f j) = ∑ j, a j := by
    rw [Equiv.sum_comp f b, Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have ha := (input_bounds (entry h i).property).2.1
    have hb := (output_bounds (exitPort h i).property).2.1
    simp only [a, b, B, Fin.sum_univ_four, four, window]
    omega
  have e := (Finset.sum_eq_sum_iff_of_le le).mp sum
  intro i
  obtain ⟨_, _, _, _, _, _, _, _⟩ := input_bounds (entry h i).property
  have hz := (code_bounds (entry h i).property).2.1
  have aux (k l : Fin 4) (hkl : (four h (i, k)).1 = (four h (i, l)).2.1)
      (hh : 2 * B < (four h (i, k)).1) : f (i, k) = (i, l) := by
    have hd := e (i, k) (Finset.mem_univ _)
    unfold a b at hd
    apply second_inj h <;> unfold B at * <;> omega
  exact ⟨aux 1 0 rfl (by simp only [B, four, window]; omega),
    aux 2 1 rfl (by simp only [B, four, window]; omega),
    aux 3 2 rfl (by simp only [B, four, window]; omega)⟩

private def expand {α : Type} (g : Equiv.Perm α) : Equiv.Perm (α × Fin 4) where
  toFun i := if i.2 = 0 then (g i.1, 3) else (i.1, i.2 - 1)
  invFun i := if i.2 = 3 then (g.symm i.1, 0) else (i.1, i.2 + 1)
  left_inv := by
    rintro ⟨i, k⟩
    rcases cases4 k with rfl | rfl | rfl | rfl <;> simp +decide
  right_inv := by
    rintro ⟨i, k⟩
    rcases cases4 k with rfl | rfl | rfl | rfl <;> simp +decide

private theorem expand_cycle {α : Type} [Finite α] (g : Equiv.Perm α) :
    (expand g).IsCycleOn Set.univ ↔ g.IsCycleOn Set.univ := by
  constructor
  · intro hc
    apply cyclic
    intro t ht i j
    have aux (x : α × Fin 4) : t x.1 → t (expand g x).1 := by
      simp only [expand, Equiv.coe_fn_mk]
      split <;> simp [ht]
    exact propext ⟨invariant hc _ aux (i, 0) (j, 0), invariant hc _ aux (j, 0) (i, 0)⟩
  · intro hc
    apply cyclic
    intro t ht i j
    have step (x : α) (k : Fin 4) : t (x, k) = t (x, 0) := by
      have e₁ : t (x, 0) = t (x, 1) := ht (x, 1)
      have e₂ : t (x, 1) = t (x, 2) := ht (x, 2)
      have e₃ : t (x, 2) = t (x, 3) := ht (x, 3)
      rcases cases4 k with rfl | rfl | rfl | rfl <;> grind
    have aux (x) : t (x, 0) → t (g x, 0) := by
      have e : t (g x, 3) = t (x, 0) := ht (x, 0)
      rw [step] at e
      exact e.ge
    obtain ⟨i, k⟩ := i
    obtain ⟨j, l⟩ := j
    rw [step i k, step j l]
    exact propext ⟨invariant hc _ aux i j, invariant hc _ aux j i⟩

private theorem contract {α : Type} [Finite α] (f : Equiv.Perm (α × Fin 4))
    (hf : ∀ i, f (i, 1) = (i, 0) ∧ f (i, 2) = (i, 1) ∧ f (i, 3) = (i, 2)) :
    ∃ g : Equiv.Perm α, f = expand g := by
  let g (i) := (f (i, 0)).1
  have e (i) : f (i, 0) = (g i, 3) := by
    refine Prod.ext rfl ?_
    rcases cases4 (f (i, 0)).2 with h | h | h | h
    · have he := f.injective ((show f (i, 0) = (g i, 0) from Prod.ext rfl h).trans
        (hf (g i)).1.symm)
      simp at he
    · have he := f.injective ((show f (i, 0) = (g i, 1) from Prod.ext rfl h).trans
        (hf (g i)).2.1.symm)
      simp at he
    · have he := f.injective ((show f (i, 0) = (g i, 2) from Prod.ext rfl h).trans
        (hf (g i)).2.2.symm)
      simp at he
    exact h
  have inj : Function.Injective g := by
    intro i j he
    exact congrArg Prod.fst (f.injective (by rw [e, e j, he] : f (i, 0) = f (j, 0)))
  refine ⟨Equiv.ofBijective g ⟨inj, Finite.injective_iff_surjective.mp inj⟩, ?_⟩
  apply Equiv.ext
  rintro ⟨i, k⟩
  rcases cases4 k with rfl | rfl | rfl | rfl
  · exact e i
  · exact (hf i).1
  · exact (hf i).2.1
  · exact (hf i).2.2

/-! ### From windows to ports -/

private theorem window_tour {n : ℕ} {rs : List Row} (h : ∀ r ∈ rs, Proper n r) :
    Tour (fun i j => Compatible (four h i) (four h j)) ↔ ∃ s, ∀ r ∈ rs, Hit s r := by
  rw [← tour_iff h]
  constructor
  · rintro ⟨f, hc, hf⟩
    obtain ⟨g, rfl⟩ := contract f (forced h hf)
    have alt (i) : (exitPort h (g i)).val.1 = 0 ∨ Allows rs (exitPort h (g i)) (entry h i) :=
      (dominates (entry h i).property (exitPort h (g i)).property).mp (hf (i, 0))
    obtain ⟨z, hz⟩ := (entry h).surjective ⟨(0, 0), Nat.zero_le _, Nat.zero_le _⟩
    have ez : (exitPort h (g z)).val.1 = 0 := by
      rcases alt z with e | e
      · exact e
      rw [e.1, hz]
    have zero (p : Socket n rs) (e : p.val.1 = 0) : p.val = (0, 0) := by
      have hi := p.property.2
      rw [e, top_zero h] at hi
      exact Prod.ext e (Nat.eq_zero_of_le_zero hi)
    refine ⟨g, (expand_cycle g).mp hc, fun i => ?_⟩
    rcases alt i with e | e
    · have ie := g.injective ((exitPort h).injective (Subtype.ext
        ((zero _ e).trans (zero _ ez).symm)))
      subst i
      rw [hz, zero _ ez]
      exact ⟨rfl, .inl rfl⟩
    exact e
  · rintro ⟨g, hc, hg⟩
    refine ⟨expand g, (expand_cycle g).mpr hc, ?_⟩
    rintro ⟨i, k⟩
    rcases cases4 k with rfl | rfl | rfl | rfl
    · exact (dominates (entry h i).property (exitPort h (g i)).property).mpr (.inr (hg i))
    all_goals exact ⟨le_rfl, le_rfl, le_rfl⟩

/-! ### Packed schedules -/

open NoWaitFlowShopScheduling (IsOpenShopSchedule NoWaitFlowShopSchedulingFeasible taskLength)

private def Positive (q : Quad) := 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2
private def tailCost (q : Quad) := q.2.1 + q.2.2.1 + q.2.2.2

private def tasks (m : ℕ) (q : Quad) :=
  q.1 :: q.2.1 :: q.2.2.1 :: q.2.2.2 :: List.replicate (m - 4) 1

private def delay (q : Quad) (p : ℕ) :=
  if p = 0 then 0 else if p = 1 then q.1 else if p = 2 then q.1 + q.2.1 else
    if p = 3 then q.1 + q.2.1 + q.2.2.1 else q.1 + tailCost q + (p - 4)

private theorem delay_step {m : ℕ} (q : Quad) (p : Fin m) :
    delay q p + (tasks m q).getD p 0 = delay q (p.val + 1) := by
  obtain ⟨p, hp⟩ := p
  rcases p with _ | _ | _ | _ | k
  · simp [delay, tasks]
  · rfl
  · rfl
  · simp [delay, tasks, tailCost, add_assoc]
  · simp only [tasks, List.getD_cons_succ, List.getD_replicate 1 (show k < m - 4 by omega)]
    simp [delay, add_assoc]

private theorem delay_mono {q : Quad} (hq : Positive q) : StrictMono (delay q) := by
  apply strictMono_nat_of_lt_succ
  intro p
  change delay q p < delay q (p + 1)
  unfold Positive at hq
  rcases p with _ | _ | _ | _ | k <;> simp [delay, tailCost] <;> omega

private theorem delay_sep {q r : Quad} (hr : Positive r) (h : Compatible q r) (p : ℕ) :
    delay q (p + 1) ≤ q.1 + delay r p := by
  simp only [Compatible, Dominates] at h
  unfold Positive at hr
  unfold delay tailCost
  split_ifs <;> omega

private theorem unit_tail {q r : Quad} (hq : Positive q) (hr : Positive r)
    (h : tailCost q ≤ 3) : Compatible q r := by
  unfold Positive at hq hr
  unfold tailCost at h
  simp only [Compatible, Dominates]
  omega

private theorem tour_of_order {α : Type} {N : ℕ} {R : α → α → Prop} (o : Fin (N + 1) ≃ α)
    (hs : ∀ i : Fin N, R (o i.castSucc) (o i.succ)) (hl : R (o (Fin.last N)) (o 0)) : Tour R := by
  let f := o.symm.trans ((finRotate (N + 1)).symm.trans o)
  have step (i : Fin N) : f (o i.succ) = o i.castSucc := by
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact congrArg o ((finRotate _).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm)
  refine ⟨f, cyclic f ?_, ?_⟩
  · intro t ht x y
    have const (i : Fin (N + 1)) : t (o i) = t (o 0) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← ht (o i.succ), step, ih]
    obtain ⟨i, rfl⟩ := o.surjective x
    obtain ⟨j, rfl⟩ := o.surjective y
    exact (const i).trans (const j).symm
  · intro x
    obtain ⟨i, rfl⟩ := o.surjective x
    cases i using Fin.cases with
    | zero =>
      have hz : f (o 0) = o (Fin.last N) := by
        simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
        exact congrArg o ((finRotate _).symm_apply_eq.mpr finRotate_last.symm)
      rwa [hz]
    | succ i => rw [step]; exact hs i

private theorem order_of_tour {α : Type} [Fintype α] {N : ℕ} {R : α → α → Prop}
    (hc : Fintype.card α = N + 1) (last : α) (ht : Tour R) :
    ∃ o : Fin (N + 1) ≃ α, o (Fin.last N) = last ∧ ∀ i : Fin N, R (o i.castSucc) (o i.succ) := by
  classical
  obtain ⟨f, hf, hr⟩ := ht
  have hu : f.IsCycleOn (↑(Finset.univ : Finset α) : Set α) := by simpa using hf
  let g (i : Fin (N + 1)) := (f ^ (N - i.val)) last
  have hinj : Function.Injective g := by
    intro i j e
    have := hu.injOn_pow_apply (Finset.mem_univ last) (x₁ := N - i.val) (x₂ := N - j.val)
      (by simp [hc]) (by simp [hc]) e
    omega
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by simp [hc]⟩), ?_, ?_⟩
  · change g (Fin.last N) = last
    simp [g]
  · intro i
    change R (g i.castSucc) (g i.succ)
    have e : g i.castSucc = f (g i.succ) := by
      simp only [g, Fin.val_castSucc, Fin.val_succ]
      rw [show N - i.val = N - (i.val + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
    rw [e]
    exact hr _

/-- The first machine has no idle time, since even the shortest tail takes three
units plus one for each extra processor. -/
private theorem packed {N : ℕ} (t a : Fin (N + 1) → ℕ) (d : ℕ)
    (step : ∀ i : Fin N, t i.castSucc + a i.castSucc ≤ t i.succ)
    (last : t (Fin.last N) + a (Fin.last N) + d ≤ (∑ i, a i) + 3) (hd : 3 ≤ d) :
    d ≤ 3 ∧ ∀ i : Fin N, t i.castSucc + a i.castSucc = t i.succ := by
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  have ht := (Fin.sum_univ_castSucc t).symm.trans (Fin.sum_univ_succ t)
  rw [Fin.sum_univ_castSucc] at last
  rw [Finset.sum_add_distrib] at le
  refine ⟨by omega, fun i => (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => step i)).mp ?_ i (Finset.mem_univ i)⟩
  rw [Finset.sum_add_distrib]
  omega

private theorem tour_of_feasible {α : Type} [Fintype α] {N m D : ℕ} (hm : 4 ≤ m)
    (hc : Fintype.card α = N + 1) (q : α → Quad) (hq : ∀ i, Positive (q i))
    (hd : D = (∑ i, (q i).1) + 3 + (m - 4)) (L : List (List ℕ))
    (e : α ≃ Fin L.length) (he : ∀ i, L.get (e i) = tasks m (q i))
    (h : NoWaitFlowShopSchedulingFeasible (m, L, D)) :
    Tour (fun i j => Compatible (q i) (q j)) := by
  obtain ⟨σ, ⟨⟨inj, sep, _, due⟩, _⟩, wait⟩ := h
  let z : Fin m := ⟨0, by omega⟩
  let start (x : α) := σ z (e x)
  have time (i : α) (p : Fin m) : σ p (e i) = start i + delay (q i) p := by
    obtain ⟨p, hp⟩ := p
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [wait (e i) ⟨p, by change p < m; omega⟩ _ rfl, ih (by omega)]
      unfold taskLength
      dsimp only
      rw [he, add_assoc]
      exact congrArg _ (delay_step (m := m) (q i) ⟨p, by omega⟩)
  have gap (i j : α) (p : Fin m) (lt : start i < start j) :
      start i + delay (q i) (p.val + 1) ≤ start j + delay (q j) p := by
    have ord (k : ℕ) (hk : k < m) : σ ⟨k, hk⟩ (e i) < σ ⟨k, hk⟩ (e j) := by
      induction k with
      | zero => exact lt
      | succ k ih =>
        let u : Fin m := ⟨k, by omega⟩
        have hs := sep u _ _ (ih u.isLt)
        have hi := wait (e i) u ⟨k+1, hk⟩ rfl
        have hj := wait (e j) u ⟨k+1, hk⟩ rfl
        have ne : σ ⟨k+1, hk⟩ (e i) ≠ σ ⟨k+1, hk⟩ (e j) :=
          fun h => lt.ne (congrArg (σ z) (inj _ h))
        omega
    have hs := sep p _ _ (ord p p.isLt)
    rw [time, time] at hs
    unfold taskLength at hs
    dsimp only at hs
    rw [he, add_assoc, delay_step] at hs
    exact hs
  let a := (Fintype.equivFinOfCardEq hc).symm
  let o := (Tuple.sort (start ∘ a)).trans a
  have mono : StrictMono (start ∘ o) := (Tuple.monotone_sort (start ∘ a)).strictMono_of_injective
    (((inj z).comp e.injective).comp o.injective)
  have lt (i : Fin N) : start (o i.castSucc) < start (o i.succ) := mono Fin.castSucc_lt_succ
  let l := o (Fin.last N)
  have fin : start l + (q l).1 + tailCost (q l) ≤ (∑ i, (q (o i)).1) + 3 := by
    let u : Fin m := ⟨m-1, by omega⟩
    have endTime := due u (e l)
    rw [time] at endTime
    unfold taskLength at endTime
    change start l + _ + (L.get (e l)).getD u 0 ≤ D at endTime
    rw [he, add_assoc, delay_step, show u.val + 1 = m by simp [u]; omega] at endTime
    rw [Equiv.sum_comp o (fun x => (q x).1)]
    unfold delay at endTime
    split_ifs at endTime <;> omega
  have pos := hq l
  unfold Positive at pos
  obtain ⟨hl, hs⟩ := packed (start ∘ o) (fun i => (q (o i)).1) (tailCost (q l))
    (fun i => by simpa [z, delay] using gap _ _ z (lt i)) fin (by unfold tailCost; omega)
  refine tour_of_order o ?_ (unit_tail (hq l) (hq _) hl)
  intro i
  have h1 := gap _ _ ⟨1, by omega⟩ (lt i)
  have h2 := gap _ _ ⟨2, by omega⟩ (lt i)
  have h3 := gap _ _ ⟨3, by omega⟩ (lt i)
  have eq := hs i
  simp [delay, tailCost, Compatible, Dominates] at h1 h2 h3 eq ⊢
  omega

/-! ### Constructing a schedule -/

private theorem feasible_of_tour {α : Type} [Fintype α] {N m D : ℕ} (hm : 4 ≤ m)
    (hc : Fintype.card α = N + 1) (q : α → Quad) (hq : ∀ i, Positive (q i))
    (hd : D = (∑ i, (q i).1) + 3 + (m - 4)) (L : List (List ℕ))
    (e : α ≃ Fin L.length) (he : ∀ i, L.get (e i) = tasks m (q i))
    (last : α) (hl : tailCost (q last) = 3)
    (h : Tour (fun i j => Compatible (q i) (q j))) :
    NoWaitFlowShopSchedulingFeasible (m, L, D) := by
  obtain ⟨o, ho, hr⟩ := order_of_tour hc last h
  let w (i) := q (o i)
  let cost (i) := (w i).1
  let t (i) := ∑ j ∈ Finset.Iio i, cost j
  have finish (i) : t i + cost i = ∑ j ∈ Finset.Iic i, cost j := by
    rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons, add_comm]
  have next (i : Fin N) : t i.castSucc + cost i.castSucc = t i.succ := by
    have eq : Finset.Iic i.castSucc = Finset.Iio i.succ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_Iio]
      change j.val ≤ i.val ↔ j.val < i.val + 1
      omega
    rw [finish, eq]
  have total : t (Fin.last N) + cost (Fin.last N) + 3 + (m - 4) = D := by
    have eq : Finset.Iic (Fin.last N) = Finset.univ := by ext i; simp [Fin.le_last]
    rw [finish, eq, hd, Equiv.sum_comp o (fun x => (q x).1)]
  let T (p : ℕ) (i) := t i + delay (w i) p
  have adj (p) (i : Fin N) : T (p + 1) i.castSucc ≤ T p i.succ := by
    have := delay_sep (hq (o i.succ)) (hr i) p
    unfold T
    rw [← next]
    exact (Nat.add_le_add_left this _).trans_eq (add_assoc _ _ _).symm
  have pos (p) (i) : T p i < T (p + 1) i := Nat.add_lt_add_left
    (delay_mono (hq (o i)) (Nat.lt_succ_self p)) _
  have mono (p) : StrictMono (T p) := Fin.strictMono_iff_lt_succ.mpr fun i =>
    (pos p i.castSucc).trans_le (adj p i)
  have sep (p) (i j) (hij : i < j) : T (p + 1) i ≤ T p j := by
    cases i using Fin.lastCases with
    | last => exact ((Fin.le_last j).not_gt hij).elim
    | cast i => exact (adj p i).trans ((mono p).monotone (show i.succ ≤ j from hij))
  have endTime : T m (Fin.last N) = D := by
    have hu : tailCost (w (Fin.last N)) = 3 := by simp [w, ho, hl]
    change t _ + delay (w _) m = D
    unfold delay
    change t _ + (w _).1 + 3 + (m - 4) = D at total
    split_ifs <;> omega
  let r := (o.trans e).symm
  let σ (p : Fin m) (j : Fin L.length) := T p.val (r j)
  have eq (p : Fin m) (j : Fin L.length) :
      σ p j + taskLength (m, L, D) p j = T (p.val + 1) (r j) := by
    have ej : L.get j = tasks m (w (r j)) := by
      rw [← he (o (r j))]
      exact congrArg L.get ((o.trans e).apply_symm_apply j).symm
    change t _ + delay (w _) _ + (L.get j).getD p 0 = _
    rw [ej, add_assoc, delay_step]
  have wait (j : Fin L.length) (p u : Fin m) (e : u.val = p.val + 1) :
      σ u j = σ p j + taskLength (m, L, D) p j := by rw [eq]; simp [σ, e]
  refine ⟨σ, ⟨⟨fun p => (mono p.val).injective.comp r.injective, ?_, ?_, ?_⟩,
    fun j p u e => (wait j p u e).ge⟩, wait⟩
  · intro p j k hlt
    rw [eq]
    exact sep _ _ _ ((mono p.val).lt_iff_lt.mp hlt)
  · intro j p u hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rw [eq] at hx hy
    have hm' : Monotone (fun k => T k (r j)) := monotone_nat_of_le_succ fun k => (pos k _).le
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hpu | hup
    · exact hx.2.not_ge ((hm' hpu).trans hy.1)
    exact hy.2.not_ge ((hm' hup).trans hx.1)
  · intro p j
    rw [eq]
    exact ((mono _).monotone (Fin.le_last _)).trans
      ((monotone_nat_of_le_succ (f := fun k => T k (Fin.last N)) (fun k => (pos k _).le)
        p.isLt).trans_eq endTime)

/-! ### Emitting jobs -/

private def batch (m B : ℕ) (rs : List Row) (w : Wire) : List (List ℕ) :=
  let f := window (input B rs w.1) (marker B rs w.1) (output B rs w.2)
  [tasks m (f 0), tasks m (f 1), tasks m (f 2), tasks m (f 3)]

private def shop (m n : ℕ) (rs : List Row) :
    NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance :=
  let B := scale n rs
  let L := wires n rs
  (m, L.flatMap (batch m B rs), L.length * (320 * B) + 3 + (m - 4))

private theorem jobs_length (m B : ℕ) (rs : List Row) (L : List Wire) :
    (L.flatMap (batch m B rs)).length = L.length * 4 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul, add_comm]
    rfl

private theorem job_at (m B : ℕ) (rs : List Row) (L : List Wire) (i k : ℕ)
    (hi : i < L.length) (hk : k < 4) :
    (L.flatMap (batch m B rs))[k + 4 * i]'(by rw [jobs_length]; omega) =
      (batch m B rs L[i])[k]'hk := by
  induction L generalizing i with
  | nil => simp at hi
  | cons w L ih =>
    simp only [List.flatMap_cons]
    have len : (batch m B rs w).length = 4 := rfl
    cases i with
    | zero => rw [List.getElem_append_left (by omega)]; rfl
    | succ i =>
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_cons_succ]
      convert ih i (by simpa using hi) using 1
      congr 1

private theorem shop_correct {m n : ℕ} (hm : 4 ≤ m) {rs : List Row}
    (h : ∀ r ∈ rs, Proper n r) :
    noWaitFlowShopFixedProcessorsDec m (bitEncode (shop m n rs)) = true ↔
      ∃ s, ∀ r ∈ rs, Hit s r := by
  classical
  let B := scale n rs
  let L := (wires n rs).flatMap (batch m B rs)
  let e : Job n rs ≃ Fin L.length :=
    finProdFinEquiv.trans (finCongr (jobs_length m B rs (wires n rs)).symm)
  have he (i : Job n rs) : L.get (e i) = tasks m (four h i) := by
    obtain ⟨i, k⟩ := i
    rw [List.get_eq_getElem]
    change L[k.val + 4 * i.val]'(by unfold L; rw [jobs_length]; omega) = _
    unfold L
    rw [job_at m B rs _ _ _ i.isLt k.isLt]
    rcases cases4 k with rfl | rfl | rfl | rfl <;> rfl
  have wf : WellFormed m (shop m n rs) := by
    refine ⟨⟨by change 0 < m; omega, ?_, by simp [shop]⟩, rfl⟩
    intro job hj
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (show job ∈ L from hj)
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [he]
    simp [tasks, shop]
    omega
  have hc : ∃ N, Fintype.card (Job n rs) = N + 1 := by
    have hp : 0 < Fintype.card (Job n rs) := by simp [Job, Index, wires, spine]
    exact ⟨_, (Nat.sub_add_cancel hp).symm⟩
  obtain ⟨N, hc⟩ := hc
  have hd : (shop m n rs).2.2 = (∑ i, (four h i).1) + 3 + (m - 4) := by rw [four_sum]; rfl
  simp only [noWaitFlowShopFixedProcessorsDec, bitDecode_bitEncode, decide_eq_true_eq, wf, true_and]
  rw [← window_tour h]
  refine ⟨tour_of_feasible hm hc (four h) (four_pos h) hd L e he, ?_⟩
  obtain ⟨i, hi⟩ := (exitPort h).surjective ⟨(0, 0), Nat.zero_le _, Nat.zero_le _⟩
  exact feasible_of_tour hm hc (four h) (four_pos h) hd L e he (i, 3)
    (by simp [tailCost, four, window, hi, output])

/-! ### Three-coloring to triples -/

private abbrev Edge := ℕ × ℕ
private def varId (v k : ℕ) := 6 * v + k + 1
private def slack (i k : ℕ) := 6 * i + k + 4
private def colors (v : ℕ) : Row := (varId v 0, varId v 1, varId v 2)
private def conflict (e : Edge) (i k : ℕ) : Row := (varId e.1 k, varId e.2 k, slack i k)

/-- Each endpoint chooses one color. For each edge and color, a fresh slack variable
is true precisely when neither endpoint uses that color. -/
private def constraints (es : List Edge) : List Row :=
  es.zipIdx.flatMap fun p => colors p.1.1 :: colors p.1.2 ::
    (List.range 3).map (conflict p.1 p.2)

private theorem constraints_proper {es : List Edge} {b : ℕ}
    (hb : ∀ e ∈ es, e.1 < b ∧ e.2 < b ∧ e.1 ≠ e.2) :
    ∀ r ∈ constraints es, Proper (6 * (b + es.length)) r := by
  intro r hr
  obtain ⟨⟨e, i⟩, hi, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
  dsimp only at hlt he
  have := hb e (he ▸ List.getElem_mem hlt)
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | ⟨k, hk, rfl⟩ <;>
    simp only [Proper, colors, conflict, varId, slack] <;> omega

private theorem constraints_iff (es : List Edge) :
    (∃ s, ∀ r ∈ constraints es, Hit s r) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨s, hs⟩
    let c (v : ℕ) : Fin 3 := if s (varId v 0) then 0 else if s (varId v 1) then 1 else 2
    have pick (v) (h : colors v ∈ constraints es) : s (varId v (c v).val) = true := by
      have ht := hs _ h
      by_cases ha : s (varId v 0)
      · simp [c, ha]
      by_cases hb : s (varId v 1)
      · simp [c, ha, hb]
      simpa [Hit, colors, c, ha, hb] using ht
    refine ⟨c, ?_⟩
    intro e he eq
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
    have hem : (e, i.val) ∈ es.zipIdx := List.mem_zipIdx_iff_getElem?.mpr
      (by simpa [List.get_eq_getElem] using congrArg some hi)
    have sub (r) (hr : r ∈ colors e.1 :: colors e.2 ::
        (List.range 3).map (conflict e i.val)) : r ∈ constraints es :=
      List.mem_flatMap.mpr ⟨(e, i.val), hem, hr⟩
    have hu := pick e.1 (sub _ (by simp))
    have hv := pick e.2 (sub _ (by simp))
    rw [← eq] at hv
    have ht := hs _ (sub (conflict e i.val (c e.1).val)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem
        (List.mem_range.mpr (c e.1).isLt)))))
    simp [Hit, conflict, hu, hv] at ht
    omega
  · rintro ⟨c, hc⟩
    let s (x : ℕ) :=
      let i := (x - 1) / 6
      let k := (x - 1) % 6
      let e := es.getD i (0, 0)
      if k < 3 then decide ((c i).val = k)
      else decide ((c e.1).val ≠ k - 3 ∧ (c e.2).val ≠ k - 3)
    have vs (u k) (hk : k < 3) : s (varId u k) = decide ((c u).val = k) := by
      have e₁ : (varId u k - 1) / 6 = u := by unfold varId; omega
      have e₂ : (varId u k - 1) % 6 = k := by unfold varId; omega
      simp only [s, e₁, e₂, hk, ↓reduceIte]
    have choose (u) : Hit s (colors u) := by
      simp only [Hit, colors, vs _ _ (by decide : 0 < 3), vs _ _ (by decide : 1 < 3),
        vs _ _ (by decide : 2 < 3)]
      rcases show (c u).val = 0 ∨ (c u).val = 1 ∨ (c u).val = 2 by omega with h | h | h <;>
        simp [h]
    refine ⟨s, ?_⟩
    intro r hr
    obtain ⟨⟨e, i⟩, hi, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | rfl | ⟨k, hk, rfl⟩
    · exact choose _
    · exact choose _
    dsimp only at hlt he
    have ne := Fin.val_ne_of_ne (hc e (he ▸ List.getElem_mem hlt))
    have se : s (slack i k) = decide ((c e.1).val ≠ k ∧ (c e.2).val ≠ k) := by
      have e₁ : (slack i k - 1) / 6 = i := by unfold slack; omega
      have e₂ : (slack i k - 1) % 6 = k + 3 := by unfold slack; omega
      simp only [s, e₁, e₂, List.getD_eq_getElem _ _ hlt, he, show ¬ k + 3 < 3 by omega,
        ↓reduceIte, Nat.add_sub_cancel]
    simp only [Hit, conflict, vs _ k hk, se]
    by_cases hu : (c e.1).val = k <;> by_cases hv : (c e.2).val = k <;>
      simp [hu, hv]
    omega

open GraphColoring.Hardness GraphColoring.Transducer

/-- Retain the unary graph encoding alongside the simple graph so that the number of
switches is bounded by list lengths even on arbitrary inputs to the compiler. -/
private abbrev Data := List Bool × GraphColoring.GraphColoringInstance

private def bound (x : Data) := x.1.length + x.2.2.1.length

private def convertShop (m : ℕ) (x : Data) :=
  let es := x.2.2.1
  shop m (6 * (bound x + es.length)) (constraints es)

private theorem convert_correct {m n : ℕ} (hm : 4 ≤ m) {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    noWaitFlowShopFixedProcessorsDec m (bitEncode (convertShop m (encodeE n es, target n es))) =
      col3Dec (encodeE n es) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hf := (wellFormed_target hr).2
  have ht : ∀ e ∈ (target n es).2.1,
      e.1 < (target n es).1 ∧ e.2 < (target n es).1 ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hf e he).1, (hf e he).2.1, (hf e he).2.2.1⟩
  have len (l : List Edge) (j : ℕ) : (gad j l).length = 6 * l.length := by
    induction l generalizing j with
    | nil => rfl
    | cons e l ih => simp [gad, gadget, ih]; omega
  have le : (target n es).1 ≤ bound (encodeE n es, target n es) := by
    simp [target, bound, len, encodeE]
    omega
  have hp := constraints_proper (b := bound (encodeE n es, target n es))
    (es := (target n es).2.1) (fun e he =>
      ⟨(ht e he).1.trans_le le, (ht e he).2.1.trans_le le, (ht e he).2.2⟩)
  apply Bool.eq_iff_iff.mpr
  unfold convertShop
  rw [shop_correct hm hp, constraints_iff, ← colorable_iff_exists_colProper ht,
    col3Dec_encodeE_eq_true, and_iff_right hr]
  exact colorable_target_iff hb

/-! ### Polynomial-time compilation -/

open PolyRaw (pair natAdd natSub natMul natEq natLt boolOp cons const listFlatMapIdx listMap)

private theorem rawConstraints : PolyRaw constraints := by
  have var {A : Type} [BitstringEncoding A] {u k : A → ℕ} (hu : PolyRaw u) (hk : PolyRaw k) :
      PolyRaw (fun x => varId (u x) (k x)) :=
    natAdd (natAdd (natMul (const 6) hu) hk) (const 1)
  have color {A : Type} [BitstringEncoding A] {v : A → ℕ} (hv : PolyRaw v) :
      PolyRaw (fun x => colors (v x)) :=
    pair (var hv (const 0)) (pair (var hv (const 1)) (var hv (const 2)))
  have edge : PolyRaw (fun p : Edge × ℕ => (List.range 3).map (conflict p.1 p.2)) := by
    refine listMap (h := fun _ : Edge × ℕ => List.range 3)
      (f := fun p k => conflict p.1 p.2 k) (const _) ?_
    have a : PolyRaw (fun p : (Edge × ℕ) × ℕ => p.1.1.1) :=
      PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
    have b : PolyRaw (fun p : (Edge × ℕ) × ℕ => p.1.1.2) :=
      PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
    exact pair (var a PolyRaw.snd) (pair (var b PolyRaw.snd) (natAdd
      (natAdd (natMul (const 6) (PolyRaw.fst.comp PolyRaw.snd)) PolyRaw.snd) (const 4)))
  have e : PolyRaw (fun p : Edge × ℕ => colors p.1.1 :: colors p.1.2 ::
      (List.range 3).map (conflict p.1 p.2)) := cons (color (PolyRaw.fst.comp PolyRaw.fst))
        (cons (color (PolyRaw.fst.comp PolyRaw.snd)) edge)
  exact listFlatMapIdx (h := fun es : List Edge => es)
    (f := fun _ (p : Edge × ℕ) => colors p.1.1 :: colors p.1.2 ::
      (List.range 3).map (conflict p.1 p.2)) PolyRaw.id (PolyRaw.snd.comp e)

section

variable {A : Type} [BitstringEncoding A]

private theorem rawTop {l : A → List Row} {v : A → ℕ} (hl : PolyRaw l) (hv : PolyRaw v) :
    PolyRaw (fun x => top (l x) (v x)) := by
  have u : PolyRaw (fun p : A × Row => v p.1) := PolyRaw.fst.comp hv
  have ht : PolyRaw (fun p : A × Row => touches (v p.1) p.2) :=
    boolOp (· || ·) (boolOp (· || ·)
      ((pair u PolyRaw.snd_fst).comp natEq)
      ((pair u (PolyRaw.snd.comp PolyRaw.snd_fst)).comp natEq))
      ((pair u (PolyRaw.snd.comp PolyRaw.snd_snd)).comp natEq)
  have h := PolyRaw.listFlatMap (f := fun x r => if touches (v x) r then [r] else []) hl
    (ht.ite (PolyRaw.snd.singleton) PolyRaw.nil)
  refine (natMul (const 4) (h.comp PolyRaw.length)).congr fun x => ?_
  unfold top
  generalize l x = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    split <;> simp only [List.cons_append, List.nil_append, List.length_cons] <;> omega

private theorem rawPiece {l : A → List Row} {r : A → Row} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw (fun x => piece (l x) (r x)) := by
  have p {v : A → ℕ} (hv : PolyRaw v) (i : ℕ) : PolyRaw (fun x => port (l x) (v x) i) :=
    pair hv (natAdd (rawTop hl hv) (const i))
  have a := p (hr.comp PolyRaw.fst)
  have b := p (hr.comp PolyRaw.snd_fst)
  have c := p (hr.comp PolyRaw.snd_snd)
  exact cons (pair (a 1) (b 4)) (cons (pair (a 2) (c 1)) (cons (pair (a 3) (c 4))
    (cons (pair (a 4) (a 1)) (cons (pair (b 1) (c 2)) (cons (pair (b 2) (a 4))
    (cons (pair (b 3) (b 1)) (cons (pair (b 4) (c 3)) (cons (pair (c 1) (b 2))
    (cons (pair (c 2) (a 3)) (cons (pair (c 3) (a 2)) (cons (pair (c 4) (b 3))
      PolyRaw.nil)))))))))))

private theorem rawDrop : PolyRaw (fun p : List Row × ℕ => p.1.drop (p.2 + 1)) := by
  have test : PolyRaw (fun p : (List Row × ℕ) × Row × ℕ => decide (p.1.2 < p.2.2)) :=
    (pair (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd_snd).comp natLt
  refine (listFlatMapIdx (f := fun p q => if decide (p.2 < q.2) then [q.1] else [])
    (h := fun p : List Row × ℕ => p.1) PolyRaw.fst
    (test.ite PolyRaw.snd_fst.singleton PolyRaw.nil)).congr ?_
  rintro ⟨rs, i⟩
  induction rs generalizing i with
  | nil => simp
  | cons r rs ih =>
    cases i with
    | zero =>
      simp [List.zipIdx_cons, List.zipIdx_succ, List.flatMap_map, ← List.map_eq_flatMap]
    | succ i =>
      simpa [List.zipIdx_cons, List.zipIdx_succ, List.flatMap_map] using ih i

private theorem rawPieces : PolyRaw pieces := by
  refine (listFlatMapIdx (h := fun l : List Row => l)
    (f := fun l p => piece (l.drop (p.2 + 1)) p.1) PolyRaw.id
    (rawPiece ((pair PolyRaw.fst PolyRaw.snd_snd).comp rawDrop) PolyRaw.snd_fst)).congr ?_
  intro l
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [List.zipIdx_cons, List.zipIdx_succ, List.flatMap_cons, List.flatMap_map,
      List.drop_succ_cons, List.drop_zero, pieces]
    rw [← ih]

/-! ### Arithmetic of the windows -/

private theorem rawWidth {l : A → List Row} (hl : PolyRaw l) : PolyRaw (fun x => width (l x)) :=
  natAdd (natMul (const 4) (hl.comp PolyRaw.length)) (const 1)

private theorem rawCode {l : A → List Row} {p : A → Port} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun x => code (l x) (p x)) :=
  natAdd (natMul (hp.comp PolyRaw.fst) (rawWidth hl)) (hp.comp PolyRaw.snd)

private theorem rawTest {B : Type} [BitstringEncoding B] {i j : A → ℕ} {y z : A → B}
    (hi : PolyRaw i) (hj : PolyRaw j) (hy : PolyRaw y) (hz : PolyRaw z) :
    PolyRaw (fun x => if i x = j x then y x else z x) :=
  (((pair hi hj).comp natEq).ite hy hz).congr fun _ => by simp

private theorem rawBonus {b : A → ℕ} {l : A → List Row} {p : A → Port}
    (hb : PolyRaw b) (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun x => bonus (b x) (l x) (p x)) :=
  rawTest (hp.comp PolyRaw.snd) (const 0) (natMul (const 5) hb)
    (rawTest (hp.comp PolyRaw.snd) (rawTop hl (hp.comp PolyRaw.fst))
      (natMul (const 5) hb) (const 0))

private theorem rawInput {b : A → ℕ} {l : A → List Row} {p : A → Port}
    (hb : PolyRaw b) (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun x => input (b x) (l x) (p x)) := by
  have u := natMul (const 3) (rawCode hl hp)
  have v := natMul (const 60) hb
  exact pair (natAdd (const 2) (rawCode hl hp)) (pair (natSub v (natAdd u (const 2)))
    (natAdd (natAdd v u) (rawBonus hb hl hp)))

private theorem rawOutput {b : A → ℕ} {l : A → List Row} {p : A → Port}
    (hb : PolyRaw b) (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun x => output (b x) (l x) (p x)) := by
  have x := rawCode hl hp
  have y := natMul (hp.comp PolyRaw.fst) (rawWidth hl)
  have v := natMul (const 60) hb
  have u := natMul (const 2) x
  exact rawTest (hp.comp PolyRaw.fst) (const 0) (const (1, 1, 1))
    (rawTest (hp.comp PolyRaw.snd) (rawTop hl (hp.comp PolyRaw.fst))
      (pair (natAdd (const 2) y) (pair (natSub v (natAdd u (natAdd (const 2) y)))
        (natAdd (natMul (const 65) hb) u)))
      (pair (natAdd (const 2) x) (pair (natSub v (natAdd (natMul (const 3) x) (const 4)))
        (natAdd (natAdd v u) (const 2)))))

private theorem rawBatch (m : ℕ) {b : A → ℕ} {l : A → List Row} {w : A → Wire}
    (hb : PolyRaw b) (hl : PolyRaw l) (hw : PolyRaw w) :
    PolyRaw (fun x => batch m (b x) (l x) (w x)) := by
  have row {a b c d : A → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c)
      (hd : PolyRaw d) : PolyRaw (fun x => tasks m (a x, b x, c x, d x)) :=
    cons ha (cons hb (cons hc (cons hd (const (List.replicate (m - 4) 1)))))
  have p := hw.comp PolyRaw.fst
  have a := rawInput hb hl p
  have d := natSub (natMul (const 200) hb) (natAdd (rawCode hl p) (rawBonus hb hl p))
  have z := rawOutput hb hl (hw.comp PolyRaw.snd)
  have x₁ := a.comp PolyRaw.fst
  have x₂ := a.comp PolyRaw.snd_fst
  have x₃ := a.comp PolyRaw.snd_snd
  have y₁ := z.comp PolyRaw.fst
  have y₂ := z.comp PolyRaw.snd_fst
  have y₃ := z.comp PolyRaw.snd_snd
  exact cons (row x₁ x₂ x₃ d) (cons (row x₂ x₃ d y₁) (cons (row x₃ d y₁ y₂)
    (cons (row d y₁ y₂ y₃) PolyRaw.nil)))

private theorem rawWires {n : A → ℕ} {l : A → List Row} (hn : PolyRaw n) (hl : PolyRaw l)
    (hr : PolyRaw (fun x => List.range (n x))) : PolyRaw (fun x => wires (n x) (l x)) := by
  have step : PolyRaw (fun x : A × ℕ => ((x.2, 0), (x.2 + 1, 0))) :=
    pair (pair PolyRaw.snd (const 0)) (pair (natAdd PolyRaw.snd (const 1)) (const 0))
  have rest := listMap (f := fun _ i => ((i, 0), (i + 1, 0))) hr step
  exact (cons (pair (pair hn (const 0)) (const (0, 0))) rest).append (hl.comp rawPieces)

private theorem rawShop (m : ℕ) {n : A → ℕ} {l : A → List Row} (hn : PolyRaw n) (hl : PolyRaw l)
    (hr : PolyRaw (fun x => List.range (n x))) : PolyRaw (fun x => shop m (n x) (l x)) := by
  have hw := rawWires hn hl hr
  have hs := natMul (natAdd hn (const 2)) (rawWidth hl)
  have hj := PolyRaw.listFlatMap (f := fun x w => batch m (scale (n x) (l x)) (l x) w) hw
    (rawBatch m (PolyRaw.fst.comp hs) (PolyRaw.fst.comp hl) PolyRaw.snd)
  exact pair (const m) (pair hj (natAdd (natAdd
    (natMul (hw.comp PolyRaw.length) (natMul (const 320) hs)) (const 3)) (const (m - 4))))

end

private theorem rawConversion (m : ℕ) : PolyRaw (convertShop m) := by
  have he : PolyRaw (fun x : Data => x.2.2.1) := PolyRaw.snd.comp PolyRaw.snd_fst
  have hd : PolyRaw (fun x : Data => x.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hl := he.comp PolyRaw.length
  have hn := natMul (const 6) (natAdd (natAdd hd hl) hl)
  refine rawShop m hn (he.comp rawConstraints) (hn.range (Polynomial.C 18 * Polynomial.X) ?_)
  rintro ⟨s, n, es, k⟩
  have hx := PolyRaw.length_le_encode_list s
  have hy := PolyRaw.length_le_encode_list es
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PolyRaw.encode_pair,
    List.length_append, length_delimit]
  omega

end

open GraphColoring.Hardness GraphColoring.Transducer in
/-- **SAT reduces to NO-WAIT FLOW-SHOP SCHEDULING for every fixed number `m ≥ 4` of processors.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16], comment; Papadimitriou
and Kanellakis (1980). -/
public theorem satDec_polyManyOneRed_noWaitFlowShopFixedProcessors (m : ℕ) (hm : 4 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (noWaitFlowShopFixedProcessorsDec m) := by
  obtain ⟨f, hf, spec⟩ := rawConversion m
  have pack := FrameLoop.polyPack
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode (α := List Bool))
    isPolyTime_convF
  refine ⟨_, isPolyTime_reduceCol.comp (pack.comp hf), ?_⟩
  intro x
  obtain ⟨n, es, h, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, h, convF_encodeE]
  rw [← PolyRaw.encode_pair, spec]
  exact (convert_correct hm hb).symm

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors
