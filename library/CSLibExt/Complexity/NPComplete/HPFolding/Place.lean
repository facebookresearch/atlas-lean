/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Runs
import Mathlib.Tactic

/-!
# Row coordinates in a folding with the required number of contacts
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open StatMech.Lattice

variable {m lo hi : ℕ} {gs : List ℕ} {s : List Bool} {d : Data} {t : Trace m s}

def Band.start (g : Band s m lo hi gs) (i : ℕ) := g.cut i + gs.getD i 2

structure Run (s : List Bool) (m lo hi a : ℕ) : Prop where
  low : lo < a
  high : a + m < hi
  left : s.getD (a - 1) false = false
  right : s.getD (a + m + 1) false = false
  ink : ∀ j, j ≤ m → s.getD (a + j) false = true

theorem Band.runs (g : Band s m lo hi gs) :
    (∀ i, i < gs.length → Run s m lo hi (g.start i)) ∧
    (∀ i j, i < j → j < gs.length → g.start i + m < g.start j) := by
  have mono (i j : ℕ) (h : i ≤ j) (hj : j ≤ gs.length) : g.cut i ≤ g.cut j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      rw [g.step _ hj]
      exact (ih (by omega)).trans (by omega)
  constructor
  · intro i hi'
    have h₁ := mono 0 i (by omega) hi'.le
    have h₂ := mono (i + 1) gs.length hi' le_rfl
    rw [g.init] at h₁
    rw [g.stop, g.step _ hi'] at h₂
    have hp := g.pos _ hi'
    have glue := g.glue (i + 1) hi'
    rw [g.step _ hi'] at glue
    exact ⟨by unfold start; omega, by unfold start; omega, g.before _ hi', glue, g.ink _ hi'⟩
  · intro i j h hj
    have h₁ := mono (i + 1) j h hj.le
    rw [g.step _ (by omega)] at h₁
    unfold start
    omega

abbrev Both (d : Data) := Fin d.frame.length ⊕ Fin d.payload.length

def Sections.offset (z : Sections d m t) : Both d → ℕ
  | .inl i => z.walls.start i.val
  | .inr i => z.rows.start i.val

def Sections.xy (z : Sections d m t) (i : ℕ) : Site 2 := z.caps.xy (t.pt i)

def Sections.height (z : Sections d m t) (i : ℕ) := (z.xy i 1).toNat

structure RowLevels (z : Sections d m t) : Prop where
  inside : ∀ i : Both d, 0 < z.height (z.offset i) ∧ z.height (z.offset i) < m
  constant : ∀ i : Both d, z.height (z.offset i) = z.height (z.offset i + m)
  unique : Function.Injective fun i : Both d => z.height (z.offset i)

theorem Sections.levels (z : Sections d m t) (hw : d.width = m + 1) : RowLevels z := by
  let f (i : Both d) (j : ℕ) := z.xy (z.offset i + j)
  have hsep := z.sep
  have hsp := z.space
  have hl := z.hlast
  have indices (i : Both d) : Run s m 0 z.last (z.offset i) ∧
      ∀ j, j ≤ m → Away m 1 z.b (z.offset i + j) := by
    cases i with
    | inl i =>
      have h := z.walls.runs.1 i i.isLt
      have h₁ := h.low
      have h₂ := h.high
      simp only [offset, Away]
      exact ⟨⟨by omega, by omega, h.left, h.right, h.ink⟩, by intros; omega⟩
    | inr i =>
      have h := z.rows.runs.1 i i.isLt
      have h₁ := h.low
      simp only [offset, Away]
      exact ⟨⟨by omega, h.high, h.left, h.right, h.ink⟩, by intros; omega⟩
  have distinct (i i' : Both d) :
      i = i' ∨ z.offset i + m < z.offset i' ∨ z.offset i' + m < z.offset i := by
    have same {a b : ℕ} {gs : List ℕ} (g : Band s m a b gs) (u v : Fin gs.length) :
        u = v ∨ g.start u.val + m < g.start v.val ∨ g.start v.val + m < g.start u.val := by
      rcases lt_trichotomy u v with h | h | h
      · exact .inr (.inl (g.runs.2 _ _ h v.isLt))
      · exact .inl h
      · exact .inr (.inr (g.runs.2 _ _ h u.isLt))
    have diff (u : Fin d.frame.length) (v : Fin d.payload.length) :
        z.walls.start u.val + m < z.rows.start v.val := by
      have h₁ := (z.walls.runs.1 _ u.isLt).high
      have h₂ := (z.rows.runs.1 _ v.isLt).low
      omega
    rcases i with i | i <;> rcases i' with i' | i' <;>
      simp only [offset, Sum.inl.injEq, Sum.inr.injEq]
    · exact same _ _ _
    · exact .inr (.inl (diff i i'))
    · exact .inr (.inr (diff i' i))
    · exact same _ _ _
  have hbox (i : Both d) (j : ℕ) (hj : j ≤ m) :
      0 ≤ f i j 0 ∧ f i j 0 ≤ m ∧ 1 ≤ f i j 1 ∧ f i j 1 ≤ (m : ℤ) - 1 ∧
      (Rim m (t.pt (z.offset i + j)) → f i j 0 = 0 ∨ f i j 0 = m) := by
    obtain ⟨h, away⟩ := indices i
    have hhi := h.high
    have hm : z.offset i + j < s.length := by omega
    exact z.caps.middle _ hm (away j hj) ((t.mem _ hm).mp (h.ink j hj))
  have hi (i : Both d) (j : ℕ) (hj : j ≤ m) :
      0 ≤ f i j 0 ∧ f i j 0 ≤ m ∧ 1 ≤ f i j 1 ∧ f i j 1 ≤ ((m - 1 : ℕ) : ℤ) := by
    obtain ⟨h₁,h₂,h₃,h₄,-⟩ := hbox i j hj
    exact ⟨h₁,h₂,h₃,by omega⟩
  have ends (i : Both d) (j : ℕ) (hj : j = 0 ∨ j = m) : f i j 0 = 0 ∨ f i j 0 = m := by
    have h := (indices i).1
    have h₁ := h.low
    have h₂ := h.high
    apply (hbox i j (by omega)).2.2.2.2
    rcases hj with he | he <;> subst j
    · rw [add_zero]
      apply t.localGeometry.1 (z.offset i) (z.offset i - 1) (by omega) (by omega)
        (h.ink 0 (Nat.zero_le _)) h.left
      have hs := t.moves (z.offset i - 1) (by omega)
      rw [Nat.sub_add_cancel h₁] at hs
      unfold dist at hs ⊢; omega
    · exact t.localGeometry.1 _ _ (by omega) (by omega) (h.ink m le_rfl) h.right
        (t.moves _ (by omega))
  have steps (i : Both d) (j : ℕ) (hj : j < m) : Near (f i j) (f i (j + 1)) := by
    have hhi := (indices i).1.high
    change dist (z.caps.xy (t.pt (z.offset i + j))) (z.caps.xy (t.pt (z.offset i + (j + 1)))) = 1
    rw [z.caps.iso, ← add_assoc]
    exact t.moves _ (by omega)
  have inject (i : Both d) (j : ℕ) (i' : Both d) (j' : ℕ) (hj : j ≤ m) (hj' : j' ≤ m)
      (eq : f i j = f i' j') : i = i' ∧ j = j' := by
    have h := (indices i).1.high
    have h' := (indices i').1.high
    have e := t.inj (z.offset i + j) (z.offset i' + j') (by omega) (by omega) (z.caps.inj eq)
    rcases distinct i i' with rfl | hd | hd
    · exact ⟨rfl, by omega⟩
    · omega
    · omega
  have card : Fintype.card (Both d) = m - 1 := by
    unfold Both
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have := (dimensions d).rows; omega
  have hm : m % 2 = 0 := by have := (dimensions d).odd; omega
  obtain ⟨hconst, hinj⟩ := straight m _ hm card f hi ends steps inject
  refine ⟨fun i => ?_, fun i => congrArg Int.toNat (hconst i), fun i j he => ?_⟩
  · have h := (hbox i 0 (by omega)).2.2
    change 0 < (f i 0 1).toNat ∧ (f i 0 1).toNat < m
    omega
  · apply hinj
    change (f i 0 1).toNat = (f j 0 1).toNat at he
    have h := (hbox i 0 (by omega)).2.2.1
    have h' := (hbox j 0 (by omega)).2.2.1
    change f i 0 1 = f j 0 1
    omega

theorem Sections.placement (z : Sections d m t) (hw : d.width = m + 1) :
    Nonempty (Placement d) := by
  have lev := z.levels hw
  have hsp := z.space
  have hlt := z.sep
  have hl := z.hlast
  let w := z.walls
  let r := z.rows
  let wall (i : ℕ) := if i = 0 then m else z.height (w.start (i - 1))
  let row (i : ℕ) := z.height (r.start i)
  have next (i : ℕ) : wall (i + 1) = z.height (w.start i) := by simp [wall]
  have zero : wall 0 = m := by simp [wall]
  have endcut : w.start d.frame.length = z.b := by
    unfold Band.start
    rw [w.stop, show d.frame.getD d.frame.length 2 = 2 by simp [List.getD]]
    omega
  have bottom : wall (d.frame.length + 1) = 0 := by
    rw [next, endcut]
    simp only [height, xy, z.caps.bottom, Int.toNat_zero]
  have frame (i : ℕ) (hi : i < d.frame.length) : 0 < wall (i + 1) ∧ wall (i + 1) < m := by
    rw [next]; exact lev.inside (.inl ⟨i, hi⟩)
  have inner (i : ℕ) (hi : i < d.payload.length) : 0 < row i ∧ row i < m :=
    lev.inside (.inr ⟨i, hi⟩)
  have one (i j : ℕ) (hij : i + 1 < j) (hj : j < s.length)
      (hi : s.getD i false = true) (hj' : s.getD j false = true)
      (hp : s.getD (i + 1) false = false) (hq : s.getD (j - 1) false = false) :
      ((z.height i : ℤ) - z.height j).natAbs + 2 ≤ j - i := by
    have hh := t.localGeometry.2.2 _ _ hij hj hi hj' hp hq
    rw [← z.caps.iso (t.pt i) (t.pt j)] at hh
    unfold dist at hh
    unfold height xy
    omega
  have distinct (i j : ℕ) (hi : i < d.payload.length) (hj : j < d.payload.length)
      (h : row i = row j) : i = j := by
    have he := lev.unique (a₁ := .inr ⟨i,hi⟩) (a₂ := .inr ⟨j,hj⟩) h
    exact congrArg Fin.val (Sum.inr.inj he)
  refine ⟨⟨wall, row, by omega, bottom, ?_, ?_, ?_, ?_, fun i hi j hj => distinct i j hi hj, ?_⟩⟩
  · rintro (_ | i) hi
    · omega
    · rcases (show i ≤ d.frame.length by omega).eq_or_lt with h | h
      · subst i; omega
      · have := frame i h; omega
  · intro k hk
    have left : 0 < w.cut k ∧ s.getD (w.cut k - 1) false = true ∧
        wall k = z.height (w.cut k - 1) := by
      cases k with
      | zero =>
        rw [w.init, show 1 + m + 5 - 1 = 1 + m + 4 by omega, zero]
        exact ⟨by omega, z.top, by simp only [height, xy, z.caps.top, Int.toNat_natCast]⟩
      | succ i =>
        have e : w.cut (i + 1) = w.start i + m + 1 := w.step i hk
        rw [e, Nat.add_sub_cancel, next]
        exact ⟨by omega, w.ink i hk _ le_rfl, lev.constant (.inl ⟨i,hk⟩)⟩
    have right : w.start k < s.length ∧ s.getD (w.start k) false = true ∧
        s.getD (w.start k - 1) false = false := by
      rcases hk.eq_or_lt with e | e
      · rw [e, endcut]
        exact ⟨by omega, z.bottom, z.before⟩
      · have hi := (w.runs.1 _ e).high
        exact ⟨by omega, w.ink _ e 0 (Nat.zero_le _), w.before _ e⟩
    have gap : 2 ≤ d.frame.getD k 2 := by
      rcases hk.eq_or_lt with e | e
      · simp [e, List.getD]
      · exact w.pos _ e
    have jump := one (w.cut k - 1) (w.start k) (by unfold Band.start; omega) right.1 left.2.1
      right.2.1 (by rw [Nat.sub_add_cancel left.1]; exact w.glue _ hk) right.2.2
    rw [left.2.2, next]
    have : w.start k = w.cut k + d.frame.getD k 2 := rfl
    omega
  · intro i hi; rw [hw, Nat.add_sub_cancel]; exact inner i hi
  · intro i hi k hk
    have hn := inner i hi
    rcases k with _ | k
    · omega
    · rcases (show k ≤ d.frame.length by omega).eq_or_lt with e | e
      · subst k; omega
      · rw [next]
        intro he
        cases lev.unique (a₁ := .inr ⟨i,hi⟩) (a₂ := .inl ⟨k,e⟩) he
  · intro i hi hp
    have hi' : i < d.payload.length := by omega
    have neq : row i ≠ row (i + 1) := fun e => absurd (distinct _ _ hi' hi e) (by omega)
    have hcut : r.cut (i + 1) = r.start i + m + 1 := r.step i hi'
    have e : r.start (i + 1) = r.start i + m + 3 := by
      change r.cut (i + 1) + d.payload.getD (i + 1) 2 = _
      have hh : d.payload.getD (i + 1) 2 = 2 := by
        simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hp ⊢
        exact hp
      omega
    have h₁ := (r.runs.1 _ hi).high
    have h₂ := one (r.start i + m) (r.start (i + 1)) (by omega) (by omega)
      (r.ink _ hi' m le_rfl) (r.ink _ hi 0 (Nat.zero_le _)) (r.runs.1 _ hi').right (r.before _ hi)
    have he : row i = z.height (r.start i + m) := lev.constant (.inr ⟨i, hi'⟩)
    rw [← he] at h₂
    change ((row i : ℤ) - row (i + 1)).natAbs + 2 ≤ _ at h₂
    omega

theorem place (d : Data) (hf : HPFoldingFeasible 2 d.problem) : Nonempty (Placement d) := by
  obtain ⟨f, h, hk⟩ := hf
  change Fin d.chain.length → Site 2 at f
  change IsFolding 2 d.chain f at h
  obtain ⟨a, b, hb⟩ := (criterion d h).mp hk
  let m := d.width - 1
  have hw : d.width = m + 1 := by have := (dimensions d).minWidth; unfold m; omega
  let pt (i : ℕ) : Site 2 := if e : i < d.chain.length then
    ![f ⟨i,e⟩ 0 - a, f ⟨i,e⟩ 1 - b] else 0
  have pt_eq (i) (hi : i < d.chain.length) : pt i = ![f ⟨i,hi⟩ 0 - a, f ⟨i,hi⟩ 1 - b] :=
    dite_eq_left hi
  have good : Nonempty (Trace m d.chain) := by
    refine ⟨⟨pt, ?_, ?_, ?_⟩⟩
    · intro i j hi hj e
      rw [pt_eq _ hi, pt_eq _ hj] at e
      have hx := congrFun e 0
      have hy := congrFun e 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_left_inj] at hx hy
      exact congrArg Fin.val (h.1 (show f ⟨i,hi⟩ = f ⟨j,hj⟩ by
        funext k; fin_cases k <;> first | exact hx | exact hy))
    · intro i hi
      rw [pt_eq _ hi, show d.chain.getD i false = d.chain.get ⟨i,hi⟩ by
        simp only [List.getD, List.getElem?_eq_getElem hi]; rfl, hb]
      simp only [InBox, Inside, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega
    · intro i hi
      have hi' : i < d.chain.length := by omega
      rw [pt_eq _ hi', pt_eq _ hi]
      have ha := h.2 ⟨i,hi'⟩ ⟨i+1,hi⟩ rfl
      simp only [hypercubicLattice_adj, Fin.sum_univ_two] at ha
      simpa only [dist, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_sub_sub_cancel_right] using ha
  obtain ⟨tr⟩ := good
  obtain ⟨z⟩ := sections hw tr
  exact z.placement hw

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
