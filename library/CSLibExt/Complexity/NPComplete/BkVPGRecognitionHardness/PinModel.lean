/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.PinDraw
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.PinSound

/-!
# The drawing of a pin realises the pin

Hosts and partners cross exactly their doors, a host meets its partner in the first room, the two
staircases stay in their own rows, and every path has at most `k` bends.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

private theorem tip_not_wall {k X Y L : ℕ} (hX : L = 0 ∨ X = k + 5)
    {w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)} (hw : gOk (k + 5) (2 * k + 10) w) :
    ¬ ∃ p, (Seg.mk true (10 * Y + 8) (10 * X + 8) (10 * X + 8 + L)).Mem p ∧ (wallSeg w).Mem p := by
  rintro ⟨⟨px, py⟩, h1, h2⟩
  revert hw h2
  rcases w with ⟨i, j⟩ | ⟨⟨i, j⟩, _ | _⟩ | ⟨z, ⟨i, j⟩, _ | _⟩ <;> intro hw h2 <;>
  simp only [gOk, gEnds, Bool.false_eq_true, ite_false, ite_true] at hw <;>
  (obtain ⟨hw1, hz | hz⟩ := hw) <;> (try subst hz) <;>
  simp only [wallSeg, Seg.Mem, xv, ite_true, ite_false, Bool.false_eq_true] at h1 h2 <;>
  (try split_ifs at h2) <;> (try simp at h1 h2) <;> omega

/- **A staircase walk meets no existing wall but its doors, and meets these**, if it has no tip or
its last cell is in column `k + 5`. -/
private theorem stair_wall (k oy : ℕ) (b : Bool) (R L : ℕ)
    (hX : L = 0 ∨ (cell k oy b R).1 = k + 5) {w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)}
    (hw : gOk (k + 5) (2 * k + 10) w) :
    (∃ p ∈ stairPath k oy b R L, (wallSeg w).Mem p) ↔
      ∃ r, 1 ≤ r ∧ r ≤ R ∧ w = .edge (door k oy b r) := by
  constructor
  · rintro ⟨p, hp, hpw⟩
    rcases (mem_stairPath k oy b R L p).mp hp with rfl | ⟨r, hr, hb⟩ | ht
    · exact absurd hpw (center_not_wall _ _)
    · exact ⟨r + 1, by omega, by omega, (block_wall k oy b r hw).mp ⟨p, hb, hpw⟩⟩
    · exact (tip_not_wall hX hw ⟨p, ht, hpw⟩).elim
  · rintro ⟨r, h1, h2, rfl⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨p, hb, hpw⟩ := (block_wall k oy b r' hw).mpr rfl
    exact ⟨p, (mem_stairPath k oy b R L p).mpr (.inr (.inl ⟨r', by omega, hb⟩)), hpw⟩

private theorem turns_append : ∀ (A B : List Bool) (a b : Bool),
    A.getLast? = some a → B.head? = some b →
    turns (A ++ B) = turns A + turns B + (if a = b then 0 else 1)
  | [], _, _, _, h, _ => by simp at h
  | [x], B, a, b, hA, hB => by
    obtain rfl : x = a := by simpa using hA
    rcases B with _ | ⟨y, B⟩
    · simp at hB
    · obtain rfl : y = b := by simpa using hB
      simp only [List.singleton_append, turns]; omega
  | x :: y :: A, B, a, b, hA, hB => by
    simp only [List.getLast?_cons_cons] at hA
    have ih := turns_append (y :: A) B a b hA hB
    simp only [List.cons_append, turns] at ih ⊢
    rw [ih]; omega

private theorem turns_replicate (d : Bool) : ∀ n, turns (List.replicate n d) = 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [List.replicate_succ, List.replicate_succ, turns, ← List.replicate_succ,
      turns_replicate d (n + 1)]
    simp

private theorem turns_flatMap (n : ℕ) : ∀ D : List Bool,
    turns (D.flatMap (List.replicate (n + 1))) = turns D
  | [] => rfl
  | [d] => by simp [turns_replicate]; rfl
  | d :: d' :: ds => by
    have ih := turns_flatMap n (d' :: ds)
    rw [List.flatMap_cons, turns_append _ _ d d' (by simp [List.getLast?_replicate])
      (by rw [List.flatMap_cons]; simp [List.head?_append, List.head?_replicate]), ih,
      turns_replicate]
    simp only [turns]; omega

private theorem turns_le_range {g : ℕ → ℕ} (hg : Monotone g) (h : ℕ → Bool) :
    ∀ R, turns ((List.range (R + 1)).map (h ∘ g)) ≤ g R - g 0 := by
  intro R
  induction R with
  | zero => simp [turns]
  | succ R ih =>
    rw [List.range_succ, List.map_append]
    have hge : g R ≤ g (R + 1) := hg (Nat.le_succ R)
    have hl : ((List.range (R + 1)).map (h ∘ g)).getLast? = some ((h ∘ g) R) := by
      rw [List.getLast?_map, List.getLast?_range]; rfl
    rw [turns_append _ _ _ ((h ∘ g) (R + 1)) hl (by simp)]
    simp only [List.map_cons, List.map_nil, turns, add_zero]
    have h0 : g 0 ≤ g R := hg (Nat.zero_le R)
    by_cases he : g R = g (R + 1)
    · simp only [Function.comp, he, ite_true]; omega
    · have : g R < g (R + 1) := lt_of_le_of_ne hge he
      split_ifs <;> omega

private theorem turns_append_true (A : List Bool) (L : ℕ) (hA : A.getLast? = some true ∨ L = 0) :
    turns (A ++ List.replicate L true) = turns A := by
  rcases L with _ | L
  · simp
  · rcases hA with hA | hA
    · rw [turns_append _ _ true true hA (by simp [List.head?_replicate]), turns_replicate]; simp
    · omega

private theorem getLast?_flatMap_replicate (n : ℕ) : ∀ D : List Bool,
    (D.flatMap (List.replicate (n + 1))).getLast? = D.getLast?
  | [] => rfl
  | d :: D => by
    rw [List.flatMap_cons, List.getLast?_append]
    rcases D with _ | ⟨e, D⟩
    · simp [List.getLast?_replicate]
    · have ih := getLast?_flatMap_replicate n (e :: D)
      rw [ih]
      cases h : (e :: D).getLast? with
      | none => simp at h
      | some x =>
        rw [List.getLast?_cons_cons, h]
        rfl

private theorem roomOf_mono (k : ℕ) : Monotone (fun r => roomOf k (r + 1)) := by
  intro a b h
  simp only [roomOf]
  have : (a + 1 - 2) / 2 ≤ (b + 1 - 2) / 2 := Nat.div_le_div_right (by omega)
  omega

/- **A staircase walk of `R ≥ 1` cell steps has at most `k` bends**, if it has no tip or its last
cell step goes to the right, as the tip does. -/
private theorem bends_stairPath (k oy : ℕ) (b : Bool) {R : ℕ} (L : ℕ) (hR : 1 ≤ R)
    (hlast : sdir k b R = true ∨ L = 0) : bends (stairPath k oy b R L) ≤ k := by
  unfold stairPath stairWord
  rw [bends_walkPts]
  have hfm : ((List.range R).flatMap fun r => List.replicate 10 (sdir k b (r + 1))) =
      ((List.range R).map fun r => sdir k b (r + 1)).flatMap (List.replicate (9 + 1)) := by
    rw [List.flatMap_map]
  rw [hfm, turns_append_true _ _ ?_, turns_flatMap]
  · obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    have := turns_le_range (roomOf_mono k) (fun t => dirU k t == b) R'
    have hk : roomOf k (R' + 1) ≤ k := by simp [roomOf]
    have e : (List.map (fun r => sdir k b (r + 1)) (List.range (R' + 1))) =
        List.map ((fun t => dirU k t == b) ∘ fun r => roomOf k (r + 1)) (List.range (R' + 1)) := rfl
    rw [e]
    exact le_trans this (by omega)
  · rcases hlast with h | h
    · left
      obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      rw [getLast?_flatMap_replicate, List.getLast?_map, List.getLast?_range]
      simp [h]
    · right; exact h

private theorem cell_y_bound (k oy : ℕ) (b : Bool) {r : ℕ} (hr : r ≤ 2 * k + 5)
    (hb : r ≤ 2 * k + 4 ∨ b = true) :
    oy ≤ (cell k oy b r).2 ∧ (cell k oy b r).2 ≤ oy + k + 4 := by
  rcases Nat.lt_or_ge r (2 * k + 5) with h | h
  · have := cell_bound k oy b (r := r) (by omega); omega
  · have hr' : r = 2 * k + 5 := by omega
    subst hr'
    rcases hb with hb | rfl
    · omega
    · rw [cell_last3]; omega

/- The points of a staircase walk stay in the rows of its staircase, for at most `2 k + 4` cell
steps, or `2 k + 5` for a host. -/
theorem stair_y (k oy : ℕ) (b : Bool) {R : ℕ} (L : ℕ) (hR : R ≤ 2 * k + 5)
    (hb : R ≤ 2 * k + 4 ∨ b = true) {p : ℕ × ℕ} (hp : p ∈ stairPath k oy b R L) :
    10 * oy + 8 ≤ p.2 ∧ p.2 ≤ 10 * (oy + k + 4) + 8 := by
  rcases (mem_stairPath k oy b R L p).mp hp with rfl | ⟨r, hr, h⟩ | h
  · have := cell_y_bound k oy b (r := 0) (by omega) (.inl (by omega)); simp [centerOf]; omega
  · have h1 := cell_y_bound k oy b (r := r) (by omega) (.inl (by omega))
    have h2 := cell_y_bound k oy b (r := r + 1) (by omega) (hb.imp (fun h => by omega) id)
    have hc := cell_succ k oy b r
    rw [step_sdir] at hc
    unfold blockSeg at h
    split_ifs at h hc with hd <;> simp only [Seg.Mem, centerOf, ite_true, Bool.false_eq_true,
      ite_false] at h <;> rw [hc] at h2 <;> simp at h2 <;> omega
  · have := cell_y_bound k oy b (r := R) hR hb
    simp only [Seg.Mem, centerOf, ite_true] at h; omega

private theorem center_mem_stair (k oy : ℕ) (b : Bool) {R : ℕ} (L : ℕ) {r : ℕ} (hr : r < R) :
    centerOf (cell k oy b r) ∈ stairPath k oy b R L := by
  rw [mem_stairPath]
  right; left
  refine ⟨r, hr, ?_⟩
  unfold blockSeg; split_ifs <;> simp [Seg.Mem, centerOf]

/- A host and its partner meet at the centre of the first room. -/
private theorem host_part_meet (k oy L : ℕ) :
    ∃ p, p ∈ stairPath k oy true (2 * k + 5) L ∧ p ∈ stairPath k oy false (2 * k + 4) 0 := by
  refine ⟨centerOf (cell k oy true 2), center_mem_stair k oy true L (by omega), ?_⟩
  have e : cell k oy true 2 = cell k oy false 2 := by
    rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, cell_room k oy true (Nat.zero_le k),
      cell_room k oy false (Nat.zero_le k)]
  rw [e]; exact center_mem_stair k oy false 0 (by omega)

open MeshDrawing in
/- The drawing of the local vertices of a pin, hosts with tips of length `L`. -/
def localPath (k L : ℕ) : LV → List (ℕ × ℕ)
  | .wall w => (wallSeg w).points
  | .host s => stairPath k (oyOf k s) true (2 * k + 5) L
  | .part s => stairPath k (oyOf k s) false (2 * k + 4) 0

open MeshDrawing in
private theorem host_tip_ok (k L : ℕ) (b : Bool) :
    L = 0 ∨ (cell k (oyOf k b) true (2 * k + 5)).1 = k + 5 := by
  right; rw [cell_last3]

theorem localPath_grid (k L : ℕ) {v : LV} (hv : LValid k v) :
    IsGridPath (localPath k L v) ∧ bends (localPath k L v) ≤ k := by
  cases v with
  | wall w =>
    have := Seg.isGridPath_points (wallSeg_le w)
    exact ⟨this.1, by change bends (wallSeg w).points ≤ k; rw [this.2]; omega⟩
  | host s =>
    refine ⟨isGridPath_walkPts _ _, bends_stairPath k _ true L (by omega) (.inl ?_)⟩
    have : min k ((2 * k + 3) / 2) = k := by omega
    simp [sdir, roomOf, dirU, this]
  | part s =>
    exact ⟨isGridPath_walkPts _ _, bends_stairPath k _ false 0 (by omega) (.inr rfl)⟩

open MeshDrawing in
private theorem stairs_apart (k : ℕ) {s s' : Bool} (hss : s ≠ s') {b b' : Bool} {R R' L L' : ℕ}
    (hR : R ≤ 2 * k + 5) (hb : R ≤ 2 * k + 4 ∨ b = true) (hR' : R' ≤ 2 * k + 5)
    (hb' : R' ≤ 2 * k + 4 ∨ b' = true) :
    ¬ ∃ p, p ∈ stairPath k (oyOf k s) b R L ∧ p ∈ stairPath k (oyOf k s') b' R' L' := by
  rintro ⟨p, h1, h2⟩
  have y1 := stair_y k _ b L hR hb h1
  have y2 := stair_y k _ b' L' hR' hb' h2
  cases s <;> cases s' <;> simp_all [oyOf] <;> omega

private theorem wall_stair_iff (k oy : ℕ) (b : Bool) (R L : ℕ)
    (hX : L = 0 ∨ (cell k oy b R).1 = k + 5)
    {w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)} (hw : gOk (k + 5) (2 * k + 10) w) :
    (∃ p, p ∈ (wallSeg w).points ∧ p ∈ stairPath k oy b R L) ↔
      ∃ r, 1 ≤ r ∧ r ≤ R ∧ w = .edge (door k oy b r) := by
  rw [← stair_wall k oy b R L hX hw]
  simp only [Seg.mem_points]
  exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩, fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩⟩

private theorem lAdj_wall_stair (k R : ℕ) (b : Bool) (oy : ℕ) (w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)) :
    (∃ r, 1 ≤ r ∧ r ≤ R ∧ w = .edge (door k oy b r)) ↔
      (match w with
        | .edge e => ∃ r, 1 ≤ r ∧ r ≤ R ∧ e = door k oy b r
        | _ => False) := by
  cases w <;> simp

open MeshDrawing in
/- **The drawing of a pin realises the pin**: the paths of two different local vertices meet exactly
when these are adjacent. -/
theorem local_meet (k L : ℕ) {v v' : LV} (hv : LValid k v) (hv' : LValid k v') (hne : v ≠ v') :
    (∃ p, p ∈ localPath k L v ∧ p ∈ localPath k L v') ↔ LAdj k v v' := by
  have swap : ∀ (A B : List (ℕ × ℕ)), (∃ p, p ∈ A ∧ p ∈ B) ↔ (∃ p, p ∈ B ∧ p ∈ A) :=
    fun A B => ⟨fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩, fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩⟩
  have hostW : ∀ s (w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)), gOk (k + 5) (2 * k + 10) w →
      ((∃ p, p ∈ (wallSeg w).points ∧ p ∈ stairPath k (oyOf k s) true (2 * k + 5) L) ↔
        LAdj k (.wall w) (.host s)) := by
    intro s w hw
    rw [wall_stair_iff k _ true _ L (host_tip_ok k L s) hw, lAdj_wall_stair]
    cases w <;> simp [LAdj]
  have partW : ∀ s (w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)), gOk (k + 5) (2 * k + 10) w →
      ((∃ p, p ∈ (wallSeg w).points ∧ p ∈ stairPath k (oyOf k s) false (2 * k + 4) 0) ↔
        LAdj k (.wall w) (.part s)) := by
    intro s w hw
    rw [wall_stair_iff k _ false _ 0 (.inl rfl) hw, lAdj_wall_stair]
    cases w <;> simp [LAdj]
  cases v with
  | wall w =>
    cases v' with
    | wall w' =>
      simp only [localPath, Seg.mem_points, LAdj]
      rw [Seg.meets_iff (wallSeg_le w) (wallSeg_le w')]
      exact wall_meets hv hv' (by simpa using hne)
    | host s => exact hostW s w hv
    | part s => exact partW s w hv
  | host s =>
    cases v' with
    | wall w =>
      simp only [localPath]
      rw [swap, hostW s w hv']
      exact ⟨fun h => lAdj_symm k h, fun h => lAdj_symm k h⟩
    | host s' =>
      have hss : s ≠ s' := fun e => hne (by rw [e])
      simp only [localPath, LAdj, iff_false]
      exact stairs_apart k hss (by omega) (.inr rfl) (by omega) (.inr rfl)
    | part s' =>
      simp only [localPath, LAdj]
      by_cases hss : s = s'
      · subst hss; simp only [iff_true]; exact host_part_meet k _ L
      · simp only [hss, iff_false]
        exact stairs_apart k hss (by omega) (.inr rfl) (by omega) (.inl le_rfl)
  | part s =>
    cases v' with
    | wall w =>
      simp only [localPath]
      rw [swap, partW s w hv']
      exact ⟨fun h => lAdj_symm k h, fun h => lAdj_symm k h⟩
    | host s' =>
      simp only [localPath, LAdj]
      by_cases hss : s = s'
      · subst hss; simp only [iff_true]
        obtain ⟨p, h1, h2⟩ := host_part_meet k (oyOf k s) L
        exact ⟨p, h2, h1⟩
      · simp only [hss, iff_false]
        exact stairs_apart k hss (by omega) (.inl le_rfl) (by omega) (.inr rfl)
    | part s' =>
      have hss : s ≠ s' := fun e => hne (by rw [e])
      simp only [localPath, LAdj, iff_false]
      exact stairs_apart k hss (by omega) (.inl le_rfl) (by omega) (.inl le_rfl)

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
