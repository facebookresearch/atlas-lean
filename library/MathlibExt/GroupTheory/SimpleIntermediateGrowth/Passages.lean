/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleIntermediateGrowth.TileLine

/-!
# Passages through the tiles

Letters act on the points of a tile and cross connectors. A word in these letters gives a trajectory
in a tile for each starting point. This module compares the number of passages of these trajectories
through the tiles, from one end to the other, with the number of passages through the blocks of
eight tiles.

## Main definitions

* `run`, `traj`: the product of the first letters of a word, and the trajectory through a given
  point at a given time.
* `nextAct`: the action of the letters on the blocks.
* `arrivals`: the times at which a passage through the tile is completed at a given end.
* `crossings`: the times, during a passage, at which the letter sees the connectors of a given
  label.

## Main results

* `three_mul_card_arrivals_next_le`: the number of passages through the blocks is at most two thirds
  of the number of passages through the tiles.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowth

open Equiv

/-! ### Trajectories -/

section Trajectories

variable {Λ X : Type*} (A : Λ → Perm X) (g : ℕ → Λ)

/-- The product of the first `n` letters of the word `g`; the letter `g 0` acts first. -/
def run : ℕ → Perm X
  | 0 => 1
  | n + 1 => A (g n) * run n

/-- The trajectory of the word `g` which is at `y` at time `j`. -/
def traj (j : ℕ) (y : X) (t : ℕ) : X := run A g t ((run A g j)⁻¹ y)

/-- The trajectory specified by position `y` at time `j` passes through `y` at that time. -/
lemma traj_self (j : ℕ) (y : X) : traj A g j y j = y := by simp [traj]

private lemma traj_succ (j : ℕ) (y : X) (t : ℕ) :
    traj A g j y (t + 1) = A (g t) (traj A g j y t) := rfl

variable {A g}

/-- Two paths following the same steps and agreeing at the final time agree on the interval. -/
lemma traj_eq {j : ℕ} {y : X} {Z : ℕ → X} {s s' : ℕ}
    (hZ : ∀ t, s ≤ t → t < s' → Z (t + 1) = A (g t) (Z t)) (h : Z s' = traj A g j y s') :
    ∀ t, s ≤ t → t ≤ s' → Z t = traj A g j y t := by
  have key : ∀ d t, t + d = s' → s ≤ t → Z t = traj A g j y t := by
    intro d
    induction d with
    | zero => intro t ht _; obtain rfl : t = s' := by omega
              exact h
    | succ d ih =>
      intro t ht hs
      have h1 := ih (t + 1) (by omega) (by omega)
      rw [hZ t hs (by omega), traj_succ] at h1
      exact (A (g t)).injective h1
  intro t hs ht
  exact key (s' - t) t (by omega) hs

private lemma traj_eq_traj {j j' : ℕ} {y y' : X} {t : ℕ} (h : traj A g j y t = traj A g j' y' t) :
    traj A g j y = traj A g j' y' := by
  funext s
  have h1 : (run A g j)⁻¹ y = (run A g j')⁻¹ y' := (run A g t).injective h
  simp [traj, h1]

end Trajectories

/-! ### Discrete continuity -/

private lemma exists_step {P : ℕ → Prop} {s s' : ℕ} (hs : s ≤ s') (h : ¬ P s) (h' : P s') :
    ∃ m, s ≤ m ∧ m < s' ∧ ¬ P m ∧ P (m + 1) := by
  by_contra hcon
  push Not at hcon
  have : ∀ d, s + d ≤ s' → ¬ P (s + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using h
    | succ d ih =>
      intro hd
      exact hcon (s + d) (by omega) (by omega) (ih (by omega))
  exact this (s' - s) (by omega) (by rwa [show s + (s' - s) = s' by omega])

/-! ### Passages -/

variable {Λ W : Type*} (e : Bool ↪ W) (cn : Λ → Conn) (act : Λ → Perm W)

/-- The action of the letters on the blocks of eight tiles. -/
noncomputable def nextAct (l : Λ) : Perm (Fin 8 × W) := innerPerm e (cn l) * diag (Fin 8) (act l)

/-- Each letter with a nonzero connector component fixes both tile ends in its tile action. -/
def FixesEnds : Prop := ∀ l, cn l = (false, false, false) ∨ ∀ b, act l (e b) = e b

variable {e cn act}

/-- If the letters satisfy `FixesEnds`, their actions on blocks do too. -/
lemma FixesEnds.next (h : FixesEnds e cn act) : FixesEnds (outerEnds e) cn (nextAct e cn act) := by
  intro l
  rcases h l with h | h
  · exact Or.inl h
  · refine Or.inr fun b => ?_
    rw [nextAct, Perm.mul_apply, outerEnds_apply, diag_apply, h b, innerPerm_outerTile]

private lemma chi_one : ∀ l, chi l (false, false, false) = false := by decide

/-- Under `FixesEnds`, a step acts within the tile or crosses a connector at a fixed end. -/
lemma lift_mul_diag_apply {T : Type*} (M : Matching (T × Bool)) (h : FixesEnds e cn act) (l : Λ)
    (t : T) (w : W) :
    (M.lift e (cn l) * diag T (act l)) (t, w) = (t, act l w) ∨
      ∃ c c' t' i, w = e c ∧ M.edge (t, c) = some (i, (t', c')) ∧ chi i (cn l) = true ∧
        act l (e c) = e c ∧ (M.lift e (cn l) * diag T (act l)) (t, w) = (t', e c') := by
  rw [Perm.mul_apply, diag_apply]
  simp only
  by_cases hw : ∃ c, act l w = e c
  · obtain ⟨c, hc⟩ := hw
    rcases h l with h | h
    · left
      rw [h, Matching.lift_one, Perm.one_apply]
    · have hwc : w = e c := (act l).injective (by rw [hc, h c])
      subst hwc
      rw [h c, Matching.lift_end]
      rcases hi : M.edge (t, c) with _ | ⟨i, t', c'⟩
      · left; rw [M.crossFun_of_none hi]
      · rw [M.crossFun_of_some hi]
        by_cases hchi : chi i (cn l) = true
        · right
          exact ⟨c, c', t', i, rfl, hi, hchi, h c, by rw [ite_eq_left hchi]⟩
        · left; rw [ite_eq_right hchi]
  · push Not at hw
    left
    rw [Matching.lift_of_notMem _ _ _ _ hw]

/- A letter acts on a block either inside a tile, or by crossing an inner connector. -/
private lemma nextAct_apply (h : FixesEnds e cn act) (l : Λ) (p : Fin 8) (w : W) :
    nextAct e cn act l (p, w) = (p, act l w) ∨
      ∃ c c' p' i, w = e c ∧ innerEdge p c = some (i, p', c') ∧ chi i (cn l) = true ∧
        act l (e c) = e c ∧ nextAct e cn act l (p, w) = (p', e c') :=
  lift_mul_diag_apply innerMatching h l p w

private lemma nextAct_of_innerEdge (h : FixesEnds e cn act) {l : Λ} {p p' : Fin 8} {c c' : Bool}
    {i : Fin 4} (hi : innerEdge p c = some (i, p', c')) (hchi : chi i (cn l) = true) :
    nextAct e cn act l (p, e c) = (p', e c') := by
  rcases h l with h | h
  · rw [h, chi_one] at hchi; exact absurd hchi (by simp)
  · rw [nextAct, Perm.mul_apply, diag_apply]
    simp only
    rw [h c, innerPerm, Matching.lift_end, innerMatching.crossFun_of_some (x := (p, c)) hi,
      ite_eq_left hchi]

/-! #### The three pairs of tiles -/

/- The tile by which a passage through a block enters the pair of tiles joined by the connector of
label `x + 1`; the passage ends at the outer end `b` of the block. -/
private def entTile (b : Bool) (x : Fin 3) : Fin 8 := match b, x with
  | true, 0 => 1
  | true, 1 => 3
  | true, 2 => 5
  | false, 0 => 2
  | false, 1 => 4
  | false, 2 => 6

/- The tile by which a passage through a block leaves the pair of tiles joined by the connector of
label `x + 1`. -/
private def exitTile (b : Bool) (x : Fin 3) : Fin 8 := entTile (!b) x

/- The tiles of the block which a passage meets before the pair. -/
private def Before (b : Bool) (x : Fin 3) (p : Fin 8) : Prop :=
  if b then p < entTile true x else entTile false x < p

/- The tiles of the block which a passage meets after the pair. -/
private def After (b : Bool) (x : Fin 3) (p : Fin 8) : Prop := Before (!b) x p

private instance instDecidableBefore (b : Bool) (x : Fin 3) (p : Fin 8) :
    Decidable (Before b x p) := by
  unfold Before; infer_instance

private instance instDecidableAfter (b : Bool) (x : Fin 3) (p : Fin 8) :
    Decidable (After b x p) := by
  unfold After; infer_instance

private lemma before_outerTile : ∀ b x, Before b x (outerTile (!b)) := by decide

private lemma after_outerTile : ∀ b x, After b x (outerTile b) := by decide

private lemma not_after_of_before : ∀ b x p, Before b x p → ¬ After b x p := by decide

private lemma not_before_exitTile : ∀ b x, ¬ Before b x (exitTile b x) := by decide

private lemma not_before_entTile : ∀ b x, ¬ Before b x (entTile b x) := by decide

private lemma not_after_entTile : ∀ b x, ¬ After b x (entTile b x) := by decide

private lemma entTile_ne_exitTile : ∀ b x, entTile b x ≠ exitTile b x := by decide

private lemma eq_entTile_or_exitTile : ∀ b x p, ¬ Before b x p → ¬ After b x p →
    p = entTile b x ∨ p = exitTile b x := by decide

private lemma innerEdge_of_before : ∀ b x p c i p' c', innerEdge p c = some (i, p', c') →
    Before b x p → ¬ Before b x p' → p' = entTile b x ∧ c' = false := by decide +kernel

private lemma innerEdge_of_after : ∀ b x p c i p' c', innerEdge p c = some (i, p', c') →
    ¬ After b x p → After b x p' → p = exitTile b x ∧ c = false := by decide +kernel

private lemma innerEdge_entTile :
    ∀ b x, innerEdge (entTile b x) true = some (x.succ, exitTile b x, true) := by decide

private lemma innerEdge_exitTile :
    ∀ b x, innerEdge (exitTile b x) true = some (x.succ, entTile b x, true) := by decide

private lemma innerEdge_pair : ∀ b x p c i p' c', innerEdge p c = some (i, p', c') →
    (p = entTile b x ∨ p = exitTile b x) → (p' = entTile b x ∨ p' = exitTile b x) →
      c = true ∧ c' = true := by decide +kernel

/-! #### Crossing a pair of tiles -/

section Crossing

variable {g : ℕ → Λ} {Z : ℕ → Fin 8 × W}

/- A trajectory which enters the pair of tiles of index `x` from the side facing the end `!b` does
so at the end `false` of the tile `entTile b x`. -/
private lemma step_before (h : FixesEnds e cn act)
    (hZ : ∀ t, Z (t + 1) = nextAct e cn act (g t) (Z t))
    {b : Bool} {x : Fin 3} {t : ℕ} (h1 : Before b x (Z t).1) (h2 : ¬ Before b x (Z (t + 1)).1) :
    Z (t + 1) = (entTile b x, e false) := by
  rcases nextAct_apply h (g t) (Z t).1 (Z t).2 with h3 | ⟨c, c', p', i, -, hi, -, -, h3⟩
  · rw [hZ, h3] at h2; exact absurd h1 h2
  · rw [hZ, h3] at h2 ⊢
    obtain ⟨rfl, rfl⟩ := innerEdge_of_before _ _ _ _ _ _ _ hi h1 h2
    rfl

/- A trajectory which leaves the pair of tiles of index `x` on the side facing the end `b` does so
at the end `false` of the tile `exitTile b x`. -/
private lemma step_after (h : FixesEnds e cn act)
    (hZ : ∀ t, Z (t + 1) = nextAct e cn act (g t) (Z t))
    {b : Bool} {x : Fin 3} {t : ℕ} (h1 : ¬ After b x (Z t).1) (h2 : After b x (Z (t + 1)).1) :
    Z t = (exitTile b x, e false) := by
  rcases nextAct_apply h (g t) (Z t).1 (Z t).2 with h3 | ⟨c, c', p', i, hw, hi, -, -, h3⟩
  · rw [hZ, h3] at h2; exact absurd h2 h1
  · rw [hZ, h3] at h2
    obtain ⟨h4, rfl⟩ := innerEdge_of_after _ _ _ _ _ _ _ hi h1 h2
    exact Prod.ext h4 hw

/- A passage through a block, from the outer end `!b` to the outer end `b`, crosses each of the
three pairs of tiles. -/
private lemma exists_crossing (h : FixesEnds e cn act)
    (hZ : ∀ t, Z (t + 1) = nextAct e cn act (g t) (Z t))
    {b : Bool} (x : Fin 3) {i₀ j' : ℕ} (hij : i₀ < j') (hi₀ : Z i₀ = outerEnds e (!b))
    (hj' : Z j' = outerEnds e b) :
    ∃ i j, i₀ ≤ i ∧ i < j ∧ j < j' ∧ Z i = (entTile b x, e false) ∧ Z j = (exitTile b x, e false) ∧
      (∀ m, i ≤ m → m ≤ j → (Z m).1 = entTile b x ∨ (Z m).1 = exitTile b x) ∧
      ∀ m, i < m → m < j → (Z m).2 ≠ e false := by
  classical
  -- the first visit of the exit
  have hex : ∃ m, i₀ ≤ m ∧ m < j' ∧ Z m = (exitTile b x, e false) := by
    obtain ⟨m, h1, h2, h3, h4⟩ := exists_step (P := fun m => After b x (Z m).1) hij.le
      (by rw [hi₀]; exact not_after_of_before _ _ _ (before_outerTile b x))
      (by rw [hj']; exact after_outerTile b x)
    exact ⟨m, h1, h2, step_after h hZ h3 h4⟩
  obtain ⟨hj1, hj2, hj3⟩ := Nat.find_spec hex
  have hjmin : ∀ m, i₀ ≤ m → m < Nat.find hex → Z m ≠ (exitTile b x, e false) := fun m h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, by omega, h3⟩
  generalize Nat.find hex = j at hj1 hj2 hj3 hjmin
  -- the last visit of the entrance before
  have hentr : ∀ s, s ≤ j → Before b x (Z s).1 →
      ∃ m, s < m ∧ m < j ∧ Z m = (entTile b x, e false) := by
    intro s hs hb
    obtain ⟨m, h1, h2, h3, h4⟩ := exists_step (P := fun m => ¬ Before b x (Z m).1) hs
      (by simpa using hb) (by rw [hj3]; exact not_before_exitTile b x)
    have h5 := step_before h hZ (by simpa using h3) h4
    refine ⟨m + 1, by omega, lt_of_le_of_ne h2 fun h6 => ?_, h5⟩
    rw [h6, hj3] at h5
    exact entTile_ne_exitTile b x (congrArg Prod.fst h5).symm
  obtain ⟨m₀, hm1, hm2, hm3⟩ := hentr i₀ hj1 (by rw [hi₀]; exact before_outerTile b x)
  obtain ⟨i, hi, himax⟩ : ∃ i ∈ (Finset.range j).filter (fun m => Z m = (entTile b x, e false)),
      ∀ m ∈ (Finset.range j).filter (fun m => Z m = (entTile b x, e false)), m ≤ i :=
    Finset.exists_max_image _ id ⟨m₀, by simp [hm2, hm3]⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hi himax
  have hi0 : i₀ ≤ i := by have := himax m₀ ⟨hm2, hm3⟩; omega
  have hD : ∀ m, i ≤ m → m ≤ j → ¬ Before b x (Z m).1 ∧ ¬ After b x (Z m).1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      rw [hi.2]
      exact ⟨not_before_entTile b x, not_after_entTile b x⟩
    | succ m hm ih =>
      intro hmj
      obtain ⟨h1, h2⟩ := ih (by omega)
      constructor
      · intro h3
        obtain ⟨m', h4, h5, h6⟩ := hentr (m + 1) hmj h3
        have := himax m' ⟨h5, h6⟩
        omega
      · intro h3
        exact hjmin m (by omega) (by omega) (step_after h hZ h2 h3)
  refine ⟨i, j, hi0, hi.1, hj2, hi.2, hj3, fun m h1 h2 => ?_, fun m h1 h2 h3 => ?_⟩
  · exact eq_entTile_or_exitTile _ _ _ (hD m h1 h2).1 (hD m h1 h2).2
  · rcases eq_entTile_or_exitTile _ _ _ (hD m h1.le h2.le).1 (hD m h1.le h2.le).2 with h4 | h4
    · have := himax m ⟨h2, Prod.ext h4 h3⟩
      omega
    · exact hjmin m (by omega) h2 (Prod.ext h4 h3)

/- Inside a pair of tiles, a trajectory projects to a trajectory of the tile. -/
private lemma snd_step (h : FixesEnds e cn act) (hZ : ∀ t, Z (t + 1) = nextAct e cn act (g t) (Z t))
    {b : Bool} {x : Fin 3} {t : ℕ} (h1 : (Z t).1 = entTile b x ∨ (Z t).1 = exitTile b x)
    (h2 : (Z (t + 1)).1 = entTile b x ∨ (Z (t + 1)).1 = exitTile b x) :
    (Z (t + 1)).2 = act (g t) (Z t).2 := by
  rcases nextAct_apply h (g t) (Z t).1 (Z t).2 with h3 | ⟨c, c', p', i, hw, hi, -, ha, h3⟩
  · rw [hZ, h3]
  · rw [hZ, h3] at h2 ⊢
    obtain ⟨rfl, rfl⟩ := innerEdge_pair _ _ _ _ _ _ _ hi h1 h2
    simp only
    rw [hw, ha]

/- Inside a pair of tiles, a trajectory changes tile exactly when it is at the end `true` and the
letter sees the connector between the two tiles. -/
private lemma fst_step (h : FixesEnds e cn act) (hZ : ∀ t, Z (t + 1) = nextAct e cn act (g t) (Z t))
    {b : Bool} {x : Fin 3} {t : ℕ} (h1 : (Z t).1 = entTile b x ∨ (Z t).1 = exitTile b x)
    (h2 : (Z (t + 1)).1 = entTile b x ∨ (Z (t + 1)).1 = exitTile b x) :
    ((Z (t + 1)).1 = exitTile b x ↔
      Xor ((Z t).1 = exitTile b x) ((Z t).2 = e true ∧ chi x.succ (cn (g t)) = true)) := by
  by_cases hc : (Z t).2 = e true ∧ chi x.succ (cn (g t)) = true
  · have hZt : Z t = ((Z t).1, e true) := Prod.ext rfl hc.1
    rcases h1 with h1 | h1
    · rw [h1] at hZt
      have h3 := nextAct_of_innerEdge h (innerEdge_entTile b x) hc.2
      rw [hZ, hZt, h3]
      simp [entTile_ne_exitTile, hc.2]
    · rw [h1] at hZt
      have h3 := nextAct_of_innerEdge h (innerEdge_exitTile b x) hc.2
      rw [hZ, hZt, h3]
      simp [entTile_ne_exitTile, hc.2]
  · rcases nextAct_apply h (g t) (Z t).1 (Z t).2 with h3 | ⟨c, c', p', i, hw, hi, hchi, ha, h3⟩
    · rw [hZ, h3]
      simp only [hc, Xor]
      tauto
    · refine absurd ?_ hc
      rw [hZ, h3] at h2
      obtain ⟨rfl, rfl⟩ := innerEdge_pair _ _ _ _ _ _ _ hi h1 h2
      refine ⟨hw, ?_⟩
      rcases h1 with h1 | h1
      · rw [h1, innerEdge_entTile] at hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [hi.1]; exact hchi
      · rw [h1, innerEdge_exitTile] at hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        rw [hi.1]; exact hchi

end Crossing

/-! ### Counting the passages -/

section Counting

variable (e cn act)

open scoped Classical in
/- The times `j ≤ n` at which the trajectory of `g` through the end `b` of the tile at time `j`
completes a passage through the tile: it was at the other end after its previous visit of the end
`b`. -/
/-- The times up to `n` when a trajectory completes a passage to end `b` from the other end. -/
noncomputable def arrivals (g : ℕ → Λ) (b : Bool) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun j => ∃ i, i < j ∧ traj act g j (e b) i = e (!b) ∧
    ∀ m, i < m → m < j → traj act g j (e b) m ≠ e b

/-- At most `n + 1` arrival times at a given end occur up to time `n`. -/
lemma card_arrivals_le (g : ℕ → Λ) (b : Bool) (n : ℕ) : (arrivals e act g b n).card ≤ n + 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

open scoped Classical in
/- The times, since the last visit of the end `false`, at which the trajectory of `g` through the
end `false` at time `j` is at the end `true` while the letter sees the connectors of label
`x + 1`. -/
private noncomputable def crossings (g : ℕ → Λ) (x : Fin 3) (j : ℕ) : Finset ℕ :=
  (Finset.range j).filter fun m =>
    ((∀ m', m ≤ m' → m' < j → traj act g j (e false) m' ≠ e false) ∧
      traj act g j (e false) m = e true) ∧ chi x.succ (cn (g m)) = true

private lemma even_sum_chi :
    ∀ u : Conn, Even (∑ x : Fin 3, if chi x.succ u = true then 1 else 0) := by
  decide

/- Every element of the connector group is seen by an even number of the three characters of label
`1`, `2` and `3`. -/
private lemma even_sum_card_crossings (g : ℕ → Λ) (j : ℕ) :
    Even (∑ x : Fin 3, (crossings e cn act g x j).card) := by
  classical
  have h : ∀ x : Fin 3, (crossings e cn act g x j).card = ∑ m ∈ Finset.range j,
      if ((∀ m', m ≤ m' → m' < j → traj act g j (e false) m' ≠ e false) ∧
        traj act g j (e false) m = e true) then
          (if chi x.succ (cn (g m)) = true then 1 else 0) else 0 := by
    intro x
    rw [crossings, Finset.card_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ite_and]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.even_sum _ fun m _ => ?_
  split_ifs
  · exact even_sum_chi _
  · simp

open scoped Classical in
private lemma sum_odd_crossings_le (g : ℕ → Λ) (j : ℕ) :
    ∑ x : Fin 3, (if Odd (crossings e cn act g x j).card then 1 else 0) ≤ 2 := by
  have h := even_sum_card_crossings e cn act g j
  rw [Fin.sum_univ_three] at h ⊢
  rw [Nat.even_iff] at h
  simp only [Nat.odd_iff]
  split_ifs <;> omega

variable {e cn act}

/- A passage through a block contains, for each of the three pairs of tiles, a passage of a tile
with an odd number of crossings of the pair. -/
private lemma exists_arrivals_of_arrivals_next (h : FixesEnds e cn act)
    {g : ℕ → Λ} {b : Bool} {n j' : ℕ}
    (hj' : j' ∈ arrivals (outerEnds e) (nextAct e cn act) g b n) (x : Fin 3) :
    ∃ j, j ∈ arrivals e act g false n ∧ Odd (crossings e cn act g x j).card ∧ j ≤ j' ∧
      traj (nextAct e cn act) g j' (outerEnds e b) j = (exitTile b x, e false) ∧
      ∀ m, j ≤ m → m < j' → traj (nextAct e cn act) g j' (outerEnds e b) m ≠ outerEnds e b := by
  classical
  simp only [arrivals, Finset.mem_filter, Finset.mem_range] at hj'
  obtain ⟨hn, i₀, hi₀, hZi, hZm⟩ := hj'
  have hZ := traj_succ (nextAct e cn act) g j' (outerEnds e b)
  have hZj := traj_self (nextAct e cn act) g j' (outerEnds e b)
  generalize traj (nextAct e cn act) g j' (outerEnds e b) = Z at hZi hZm hZ hZj ⊢
  obtain ⟨i, j, h1, h2, h3, h4, h5, h6, h7⟩ := exists_crossing h hZ x hi₀ hZi hZj
  -- the projection to the tile
  have hy : ∀ t, i ≤ t → t ≤ j → (Z t).2 = traj act g j (e false) t :=
    traj_eq (Z := fun t => (Z t).2) (fun t ht1 ht2 => snd_step h hZ (h6 t ht1 ht2.le)
      (h6 (t + 1) (by omega) ht2)) (by rw [h5, traj_self])
  -- the parity of the number of crossings
  have hpar : ∀ m, i ≤ m → m ≤ j → ((Z m).1 = exitTile b x ↔ Odd ((Finset.Ico i m).filter fun t =>
      (Z t).2 = e true ∧ chi x.succ (cn (g t)) = true).card) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; rw [h4]; simp [entTile_ne_exitTile]
    | succ m hm ih =>
      intro hmj
      rw [fst_step h hZ (h6 m hm (by omega)) (h6 (m + 1) (by omega) hmj), ih (by omega),
        ← Finset.insert_Ico_right_eq_Ico_add_one hm, Finset.filter_insert]
      split_ifs with hc
      · rw [Finset.card_insert_of_notMem (by simp), Nat.odd_add_one]
        simp only [hc, Xor]
        tauto
      · simp only [hc, Xor]
        tauto
  have hodd := (hpar j h2.le le_rfl).1 (by rw [h5])
  have hfl : crossings e cn act g x j = (Finset.Ico i j).filter fun t =>
      (Z t).2 = e true ∧ chi x.succ (cn (g t)) = true := by
    ext m
    simp only [crossings, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, ⟨hm1, hm2⟩, hm3⟩
      have him : i ≤ m := by
        by_contra hcon
        exact hm1 i (by omega) h2 (by rw [← hy i le_rfl h2.le, h4])
      exact ⟨⟨him, hm⟩, by rw [hy m him hm.le, hm2], hm3⟩
    · rintro ⟨⟨him, hm⟩, hm2, hm3⟩
      refine ⟨hm, ⟨fun m' hm1 hm' => ?_, by rw [← hy m him hm.le, hm2]⟩, hm3⟩
      rw [← hy m' (by omega) hm'.le]
      refine h7 m' (lt_of_le_of_ne (by omega) ?_) hm'
      rintro rfl
      obtain rfl : m = i := by omega
      rw [h4] at hm2
      exact absurd (e.injective hm2) (by simp)
  rw [← hfl] at hodd
  refine ⟨j, ?_, hodd, h3.le, h5, fun m hm1 hm2 => hZm m (by omega) hm2⟩
  obtain ⟨m, hm⟩ := Finset.card_pos.1 hodd.pos
  simp only [crossings, Finset.mem_filter, Finset.mem_range] at hm
  simp only [arrivals, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, m, hm.1, hm.2.1.2, fun m' hm1 hm2 => hm.2.1.1 m' hm1.le hm2⟩

/-- With `FixesEnds`, block arrivals at `b` are at most two thirds of tile arrivals at `false`. -/
theorem three_mul_card_arrivals_next_le (h : FixesEnds e cn act) (g : ℕ → Λ) (b : Bool) (n : ℕ) :
    3 * (arrivals (outerEnds e) (nextAct e cn act) g b n).card ≤
      2 * (arrivals e act g false n).card := by
  classical
  have key : ∀ x : Fin 3, (arrivals (outerEnds e) (nextAct e cn act) g b n).card ≤
      ∑ j ∈ arrivals e act g false n, if Odd (crossings e cn act g x j).card then 1 else 0 := by
    intro x
    rw [← Finset.card_filter]
    choose! f hf1 hf2 hf3 hf4 hf5 using fun (j' : ℕ)
      (hj' : j' ∈ arrivals (outerEnds e) (nextAct e cn act) g b n) =>
        exists_arrivals_of_arrivals_next h hj' x
    refine Finset.card_le_card_of_injOn f
      (fun j' hj' => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hf1 j' hj', hf2 j' hj'⟩)) ?_
    intro j₁ hj₁ j₂ hj₂ hj
    have h1 := (hf4 j₁ hj₁).trans (hj ▸ (hf4 j₂ hj₂)).symm
    have h2 := traj_eq_traj h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine hf5 j₂ hj₂ j₁ ?_ hlt ?_
      · rw [← hj]; exact hf3 j₁ hj₁
      · rw [← h2, traj_self]
    · refine hf5 j₁ hj₁ j₂ ?_ hlt ?_
      · rw [hj]; exact hf3 j₂ hj₂
      · rw [h2, traj_self]
  calc 3 * (arrivals (outerEnds e) (nextAct e cn act) g b n).card
      = ∑ _x : Fin 3, (arrivals (outerEnds e) (nextAct e cn act) g b n).card := by simp
    _ ≤ ∑ x : Fin 3, ∑ j ∈ arrivals e act g false n,
          if Odd (crossings e cn act g x j).card then 1 else 0 := Finset.sum_le_sum fun x _ => key x
    _ = ∑ j ∈ arrivals e act g false n, ∑ x : Fin 3,
          if Odd (crossings e cn act g x j).card then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _j ∈ arrivals e act g false n, 2 :=
        Finset.sum_le_sum fun j _ => sum_odd_crossings_le e cn act g j
    _ = 2 * (arrivals e act g false n).card := by simp [mul_comm]

end Counting

end MathlibExt.GroupTheory.SimpleIntermediateGrowth
