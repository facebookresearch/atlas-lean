/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy.Internal.Tiles

/-! # Checking the rows of a transcript -/

noncomputable section

namespace Cslib.Complexity.NondetTimeHierarchy.Internal

open scoped Computability

/-! ### The tape alphabet of the universal program -/

-- Tape symbols: blanks, bits, the tiles of a transcript (`tile`), the tile in use (`cur`), used
-- tiles (`done`), the end of a column (`sep`), and further symbols `st`.
public inductive Sym (σ : Type)
  | blank
  | bit (b : Bool)
  | tile (t : Tile)
  | cur (t : Tile)
  | done
  | sep
  | st (q : σ)

variable {σ : Type}

public instance instInhabitedSym : Inhabited (Sym σ) := ⟨.blank⟩

-- An embedding of the symbols into a finite type.
def symCode : Sym σ → Option (Bool ⊕ Tile ⊕ Tile ⊕ Option (Option σ))
  | .blank => none
  | .bit b => some (.inl b)
  | .tile t => some (.inr (.inl t))
  | .cur t => some (.inr (.inr (.inl t)))
  | .done => some (.inr (.inr (.inr none)))
  | .sep => some (.inr (.inr (.inr (some none))))
  | .st q => some (.inr (.inr (.inr (some (some q)))))

public instance instFiniteSym [Finite σ] : Finite (Sym σ) :=
  Finite.of_injective symCode (by intro x y h; cases x <;> cases y <;> simp_all [symCode])

public theorem default_sym : (default : Sym σ) = .blank := rfl

-- The symbol of an optional bit.
@[expose] public def ob : Option Bool → Sym σ
  | none => .blank
  | some b => .bit b

theorem ob_injective : Function.Injective (ob (σ := σ)) := by
  rintro (_ | _) (_ | _) h <;> simp_all [ob]

-- The tape of a tape of optional bits.
@[expose] public def obT (T : ℤ → Option Bool) : ℤ → Sym σ := fun z ↦ ob (T z)

public theorem put_obT (T : ℤ → Option Bool) (a : Option Bool) (d : SignType) :
    put (ob a, d) (obT T : ℤ → Sym σ) = obT (put (a, d) T) := by
  funext z
  simp only [put, obT, Function.update_apply]
  split_ifs <;> rfl

/-! ### One pass over a transcript -/

variable {ι : Type} [DecidableEq ι]

-- The tape `T` after a list of tiles.
def after : List Tile → (ℤ → Option Bool) → ℤ → Option Bool
  | [], T => T
  | t :: ts, T => after ts (put (t.2.1, t.2.2) T)

theorem fits_append_singleton (ts : List Tile) (t : Tile) (T : ℤ → Option Bool) :
    Fits (ts ++ [t]) T ↔ Fits ts T ∧ after ts T 0 = t.1 := by
  induction ts generalizing T with
  | nil => simp [Fits, after]
  | cons u ts ih => simp [Fits, after, ih, and_assoc]

theorem after_append_singleton (ts : List Tile) (t : Tile) (T : ℤ → Option Bool) :
    after (ts ++ [t]) T = put (t.2.1, t.2.2) (after ts T) := by
  induction ts generalizing T with
  | nil => rfl
  | cons u ts ih => exact ih _

theorem undo_put (T : ℤ → Option Bool) (t : Tile) (h : T 0 = t.1) :
    put (t.1, 0) (put (put (t.2.1, t.2.2) T 0, -t.2.2) (put (t.2.1, t.2.2) T)) = T := by
  rw [put_self]
  funext z
  simp only [put, SignType.coe_neg, SignType.coe_zero, add_zero, neg_add_cancel_right,
    Function.update_apply]
  split_ifs with hz
  · rw [hz, h]
  · rfl

-- The letter that takes the step of the tile under the head of `A` on tape `i`.
def apply (A i : ι) : Letter ι (Sym σ) :=
  on₂ A i fun y s ↦ match y with
    | .tile t => open scoped Classical in
      if s = ob t.1 then some ((.cur t, 1), (ob t.2.1, t.2.2)) else none
    | _ => none

-- The letter that takes back the head move of the tile in use.
def unmove (A i : ι) : Letter ι (Sym σ) :=
  on₂ A i fun y s ↦ match y with
    | .cur t => some ((y, 0), (s, -t.2.2))
    | _ => none

-- The letter that restores the cell of the tile in use, which is then used.
def unwrite (A i : ι) : Letter ι (Sym σ) :=
  on₂ A i fun y _ ↦ match y with
    | .cur t => some ((.done, -1), (ob t.1, 0))
    | _ => none

-- `y` is a tile that has not been used.
def IsTile (y : Sym σ) : Prop := ∃ t, y = .tile t

theorem isTile_map (ts : List Tile) : ∀ y ∈ ts.map (Sym.tile (σ := σ)), IsTile y := by
  intro y hy
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
  exact ⟨t, rfl⟩

-- Use the first unused tile of the next column.
def fcol (A i : ι) : Language (Letter ι (Sym σ)) :=
  loop A (· = .done) 1 (apply A i) * loop A IsTile 1 (scan A (· = .sep) 1)

-- Undo the tile in use of the previous column.
def bcol (A i : ι) : Language (Letter ι (Sym σ)) :=
  loop A (· = .done) (-1) (scan A (· = .sep) (-1)) *
    (loop A IsTile (-1) (unmove A i) * one (unwrite A i))

-- Check on tape `i` the row of the first unused tiles of all columns.
public def pass (A i : ι) : Language (Letter ι (Sym σ)) :=
  (fcol A i)∗ * (one (scan A (· = default) (-1)) *
    ((bcol A i)∗ * loop A (· = .done) (-1) (scan A (· = default) 1)))

public theorem isRegular_pass (A i : ι) : (pass A i : Language (Letter ι (Sym σ))).IsRegular := by
  have h1 : (fcol A i : Language (Letter ι (Sym σ))).IsRegular :=
    Language.IsRegular.mul (isRegular_loop _ _ _ _) (isRegular_loop _ _ _ _)
  have h2 : (bcol A i : Language (Letter ι (Sym σ))).IsRegular :=
    Language.IsRegular.mul (isRegular_loop _ _ _ _)
      (Language.IsRegular.mul (isRegular_loop _ _ _ _) (isRegular_one _))
  exact Language.IsRegular.mul (Language.IsRegular.kstar h1) (Language.IsRegular.mul
    (isRegular_one _) (Language.IsRegular.mul (Language.IsRegular.kstar h2)
      (isRegular_loop _ _ _ _)))

-- The symbols of a column with `j` used tiles.
@[expose] public def colSyms (j : ℕ) (c : List Tile) : List (Sym σ) :=
  List.replicate j .done ++ (c.map .tile ++ [.sep])

-- The symbols of a column with `j` used tiles whose next tile `t` is in use.
def curSyms (j : ℕ) (t : Tile) (c : List Tile) : List (Sym σ) :=
  List.replicate j .done ++ (.cur t :: (c.map .tile ++ [.sep]))

variable {A i : ι} {s t : Store ι (Sym σ)} {T : ℤ → Option Bool}

theorem fire_apply (hi : s i = obT T) :
    fire (apply A i) s = some t ↔ ∃ b, s A 0 = .tile b ∧ T 0 = b.1 ∧
      t = Function.update (Function.update s A (put (.cur b, 1) (s A))) i
        (obT (put (b.2.1, b.2.2) T)) := by
  have h0 : s i 0 = ob (T 0) := by rw [hi]; rfl
  rw [apply, fire_on₂, h0]
  cases h : s A 0 with
  | tile b =>
    by_cases hb : T 0 = b.1
    · simp [hb, hi, put_obT, eq_comm]
    · simp [hb, ob_injective.eq_iff]
  | _ => simp

-- The first loop of `fcol`.
theorem run_apply_loop (hne : A ≠ i) {l R : List (Sym σ)} {j : ℕ} {c : List Tile}
    (hA : s A = tp l (colSyms j c ++ R)) (hi : s i = obT T) :
    (Run (loop A (· = .done) 1 (apply A i)) s t ↔ ∃ b ts, c = b :: ts ∧ T 0 = b.1 ∧
      t = Function.update (Function.update s A (tp (.cur b :: (List.replicate j .done ++ l))
        (ts.map .tile ++ .sep :: R))) i (obT (put (b.2.1, b.2.2) T))) ∧
    (Run (loop A (· = .done) 1 (apply A i)) s t →
      RunIn (loop A (· = .done) 1 (apply A i)) (j + 1) s t) := by
  have hex : ∀ s t : Store ι (Sym σ), fire (apply A i) s = some t → ¬ s A 0 = .done := by
    intro s t h h'
    rw [apply, fire_on₂, h'] at h
    simp at h
  have hA' : s A = tp l (List.replicate j .done ++ (c.map .tile ++ .sep :: R)) := by
    simp [hA, colSyms]
  have h1 := loop_right (t := t) hA' (p := (· = .done)) (fun y hy ↦ List.eq_of_mem_replicate hy)
    (by cases c <;> simp) hex
  rw [List.reverse_replicate, List.length_replicate] at h1
  have h2 : Run (loop A (· = .done) 1 (apply A i)) s t ↔ fire (apply A i)
      (Function.update s A (tp (List.replicate j .done ++ l) (c.map .tile ++ .sep :: R))) =
        some t := ⟨h1.1, fun h ↦ (h1.2 h).run⟩
  refine ⟨?_, fun h ↦ h1.2 (h1.1 h)⟩
  rw [h2, fire_apply (by rw [Function.update_of_ne hne.symm, hi])]
  simp only [Function.update_self, tp_zero, put_right, Function.update_idem]
  constructor
  · rintro ⟨b, hb, hT, rfl⟩
    cases c with
    | nil => simp at hb
    | cons b' ts =>
      obtain rfl : b' = b := by simpa using hb
      exact ⟨b', ts, rfl, hT, rfl⟩
  · rintro ⟨b, ts, rfl, hT, rfl⟩
    exact ⟨b, rfl, hT, rfl⟩

theorem run_fcol (hne : A ≠ i) {l R : List (Sym σ)} {j : ℕ} {c : List Tile}
    (hA : s A = tp l (colSyms j c ++ R)) (hi : s i = obT T) :
    (Run (fcol A i) s t → ∃ b ts, c = b :: ts ∧ T 0 = b.1 ∧
      t = Function.update (Function.update s A (tp ((curSyms j b ts).reverse ++ l) R)) i
        (obT (put (b.2.1, b.2.2) T))) ∧
    ∀ b ts, c = b :: ts → T 0 = b.1 → RunIn (fcol A i) (colSyms (σ := σ) j c).length s
      (Function.update (Function.update s A (tp ((curSyms j b ts).reverse ++ l) R)) i
        (obT (put (b.2.1, b.2.2) T))) := by
  have h2 : ∀ (b : Tile) (ts : List Tile), Function.update (Function.update (Function.update s A
      (tp (.cur b :: (List.replicate j .done ++ l)) (ts.map .tile ++ .sep :: R))) i
        (obT (put (b.2.1, b.2.2) T))) A (tp (.sep :: ((ts.map .tile).reverse ++
          (.cur b :: (List.replicate j .done ++ l)))) R) =
      Function.update (Function.update s A (tp ((curSyms j b ts).reverse ++ l) R)) i
        (obT (put (b.2.1, b.2.2) T)) := by
    intro b ts
    rw [Function.update_comm hne.symm, Function.update_idem]
    simp [curSyms]
  have h3 := fun (b : Tile) (ts : List Tile) ↦ det_loop_scan_right (i := A) (p := IsTile)
    (q := (· = .sep)) (u := ts.map .tile) (y := .sep) (r := R)
    (l := .cur b :: (List.replicate j .done ++ l))
    (s := Function.update (Function.update s A (tp (.cur b :: (List.replicate j .done ++ l))
        (ts.map .tile ++ .sep :: R))) i (obT (put (b.2.1, b.2.2) T)))
    (by rw [Function.update_of_ne hne, Function.update_self]) (isTile_map ts) rfl
    (by simp [IsTile])
  constructor
  · intro h
    rw [fcol, run_mul] at h
    obtain ⟨s', h5, h6⟩ := h
    obtain ⟨b, ts, rfl, hT, rfl⟩ := (run_apply_loop hne hA hi).1.mp h5
    exact ⟨b, ts, rfl, hT, ((h3 b ts).1 t h6).trans (h2 b ts)⟩
  · rintro b ts rfl hT
    have h5 := (run_apply_loop hne hA hi).2 ((run_apply_loop hne hA hi).1.mpr ⟨b, ts, rfl, hT, rfl⟩)
    have h6 := (h3 b ts).2
    rw [h2] at h6
    refine (h5.mul h6).mono ?_
    simp [colSyms]
    omega

-- A transcript of columns with `j` used tiles each.
@[expose] public def colsSyms (j : ℕ) (cols : List (List Tile)) : List (Sym σ) :=
  (cols.map (colSyms j)).flatten

-- A transcript of columns with `j` used tiles each, whose next tiles are in use.
def cursSyms (j : ℕ) (cs : List (Tile × List Tile)) : List (Sym σ) :=
  (cs.map fun p ↦ curSyms j p.1 p.2).flatten

theorem not_run_fcol (h : s A 0 = .blank) : ¬ Run (fcol A i) s t := by
  rw [fcol, run_mul]
  rintro ⟨s', h', -⟩
  rcases run_loop_iff.mp h' with h' | ⟨h', -⟩
  · rw [apply, fire_on₂, h] at h'
    simp at h'
  · rw [h] at h'
    simp at h'

-- The way to the right over a transcript.
theorem run_forward (hne : A ≠ i) {l : List (Sym σ)} {j : ℕ} {cols : List (List Tile)}
    (hA : s A = tp l (colsSyms j cols)) (hi : s i = obT T) :
    (Run ((fcol A i)∗ * one (scan A (· = default) (-1))) s t →
      ∃ cs : List (Tile × List Tile), cols = cs.map (fun p ↦ p.1 :: p.2) ∧
        Fits (cs.map Prod.fst) T ∧
        t = Function.update (Function.update s A (tl ((cursSyms j cs).reverse ++ l) [])) i
          (obT (after (cs.map Prod.fst) T))) ∧
    ∀ cs : List (Tile × List Tile), cols = cs.map (fun p ↦ p.1 :: p.2) →
      Fits (cs.map Prod.fst) T →
      RunIn ((fcol A i)∗ * one (scan A (· = default) (-1))) ((colsSyms (σ := σ) j cols).length + 1)
        s (Function.update (Function.update s A (tl ((cursSyms j cs).reverse ++ l) [])) i
          (obT (after (cs.map Prod.fst) T))) := by
  induction cols generalizing s l T with
  | nil =>
    have h0 : s A 0 = .blank := by rw [hA]; rfl
    have hf : ∀ t, fire (scan A (· = default) (-1)) s = some t ↔
        t = Function.update (Function.update s A (tl ((cursSyms j []).reverse ++ l) [])) i
          (obT (after [] T)) := by
      intro t
      rw [fire_scan, h0]
      have h1 : put (Sym.blank, -1) (s A) = tl l [] := by
        rw [hA]
        exact put_step_left l []
      have h2 : ∀ x, Function.update (Function.update s A x) i (obT T) = Function.update s A x := by
        intro x
        rw [← hi, ← Function.update_of_ne hne.symm x s, Function.update_eq_self]
      simp only [h1, after, h2]
      simp [cursSyms, default_sym]
    constructor
    · intro h
      rcases run_star_mul.mp h with h | ⟨s', h, -⟩
      · exact ⟨[], rfl, trivial, (hf t).mp (run_one.mp h)⟩
      · exact absurd h (not_run_fcol h0)
    · intro cs hcs _
      obtain rfl : cs = [] := by simpa using hcs
      exact (Det.one ((hf _).mpr rfl)).2.star_exit
  | cons c cols ih =>
    have hA' : s A = tp l (colSyms j c ++ colsSyms j cols) := hA
    have h0 : s A 0 ≠ default := by
      rw [hA', tp_zero]
      cases j <;> cases c <;> simp [colSyms, List.replicate_succ, default_sym]
    have hupd : ∀ (b : Tile) (ts : List Tile) (cs : List (Tile × List Tile)),
        Function.update (Function.update (Function.update (Function.update s A
          (tp ((curSyms j b ts).reverse ++ l) (colsSyms j cols))) i (obT (put (b.2.1, b.2.2) T))) A
          (tl ((cursSyms j cs).reverse ++ ((curSyms j b ts).reverse ++ l)) [])) i
          (obT (after (cs.map Prod.fst) (put (b.2.1, b.2.2) T))) =
        Function.update (Function.update s A (tl ((cursSyms j ((b, ts) :: cs)).reverse ++ l) [])) i
          (obT (after (((b, ts) :: cs).map Prod.fst) T)) := by
      intro b ts cs
      rw [Function.update_comm hne.symm, Function.update_idem, Function.update_idem]
      simp [cursSyms, after]
    have ih' := fun (b : Tile) (ts : List Tile) ↦ ih (s := Function.update (Function.update s A
      (tp ((curSyms j b ts).reverse ++ l) (colsSyms j cols))) i (obT (put (b.2.1, b.2.2) T)))
      (l := (curSyms j b ts).reverse ++ l) (T := put (b.2.1, b.2.2) T)
      (by rw [Function.update_of_ne hne, Function.update_self]) (Function.update_self _ _ _)
    constructor
    · intro h
      rcases run_star_mul.mp h with h | ⟨s', h, h'⟩
      · exact absurd (fire_scan.mp (run_one.mp h)).1 h0
      · obtain ⟨b, ts, rfl, hT, rfl⟩ := (run_fcol hne hA' hi).1 h
        obtain ⟨cs, rfl, hcs, rfl⟩ := (ih' b ts).1 h'
        exact ⟨(b, ts) :: cs, rfl, ⟨hT, hcs⟩, hupd b ts cs⟩
    · intro cs hcs hf
      cases cs with
      | nil => simp at hcs
      | cons p cs =>
        obtain ⟨b, ts⟩ := p
        obtain ⟨rfl, hcs'⟩ := List.cons.inj hcs
        have h1 := (run_fcol (t := s) hne hA' hi).2 b ts rfl hf.1
        have h2 := (ih' b ts).2 cs hcs' hf.2
        rw [hupd] at h2
        refine (h1.star_step h2).mono ?_
        simp [colsSyms]
        omega

theorem fire_unmove : fire (unmove A i) s = some t ↔ ∃ b, s A 0 = .cur b ∧
    t = Function.update (Function.update s A (put (.cur b, 0) (s A))) i
      (put (s i 0, -b.2.2) (s i)) := by
  rw [unmove, fire_on₂]
  cases h : s A 0 <;> simp [eq_comm]

theorem fire_unwrite : fire (unwrite A i) s = some t ↔ ∃ b, s A 0 = .cur b ∧
    t = Function.update (Function.update s A (put (.done, -1) (s A))) i
      (put (ob b.1, 0) (s i)) := by
  rw [unwrite, fire_on₂]
  cases h : s A 0 <;> simp [eq_comm]

-- One column on the way back.
theorem det_bcol (hne : A ≠ i) {L R : List (Sym σ)} {a j : ℕ} {b : Tile} {ts : List Tile}
    (hA : s A = tl (List.replicate a .done ++ ((curSyms j b ts).reverse ++ L)) R)
    (hT : T 0 = b.1) (hi : s i = obT (put (b.2.1, b.2.2) T)) :
    Det (bcol A i) (a + ts.length + 3) s (Function.update (Function.update s A
      (tl (List.replicate j .done ++ L)
        (.done :: (ts.map .tile ++ .sep :: (List.replicate a .done ++ R))))) i (obT T)) := by
  have hA' : s A = tl (List.replicate a .done ++ .sep :: ((ts.map .tile).reverse ++
      .cur b :: (List.replicate j .done ++ L))) R := by
    simp [hA, curSyms]
  -- over the used tiles of the column to the right
  have h1 := det_loop_scan_left (p := (· = .done)) (q := (· = .sep)) hA'
    (fun y hy ↦ List.eq_of_mem_replicate hy) rfl (by simp)
  rw [List.reverse_replicate, List.length_replicate] at h1
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Function.update s A (tl ((ts.map .tile).reverse ++
      .cur b :: (List.replicate j .done ++ L)) (.sep :: (List.replicate a .done ++ R))) := ⟨_, rfl⟩
  rw [← hs₁] at h1
  -- over the unused tiles, and back on the other tape
  have hA₁ : s₁ A = tl ((ts.map .tile).reverse ++ .cur b :: (List.replicate j .done ++ L))
    (.sep :: (List.replicate a .done ++ R)) := by rw [hs₁, Function.update_self]
  have hi₁ : s₁ i = obT (put (b.2.1, b.2.2) T) := by rw [hs₁, Function.update_of_ne hne.symm, hi]
  have hex : ∀ s t : Store ι (Sym σ), fire (unmove A i) s = some t → ¬ IsTile (s A 0) := by
    intro s t h
    obtain ⟨b, hb, -⟩ := fire_unmove.mp h
    simp [hb, IsTile]
  have hu : ∀ y ∈ (ts.map (Sym.tile (σ := σ))).reverse, IsTile y := fun y hy ↦
    isTile_map ts y (List.mem_reverse.mp hy)
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = Function.update (Function.update s₁ A
      (tl (.cur b :: (List.replicate j .done ++ L))
        (ts.map .tile ++ .sep :: (List.replicate a .done ++ R)))) i
      (put (s₁ i 0, -b.2.2) (s₁ i)) := ⟨_, rfl⟩
  have h2 : fire (unmove A i) (Function.update s₁ A
      (tl (.cur b :: (List.replicate j .done ++ L)) ((ts.map (Sym.tile (σ := σ))).reverse.reverse ++
        .sep :: (List.replicate a .done ++ R)))) = some s₂ := by
    refine fire_unmove.mpr ⟨b, by simp, ?_⟩
    rw [hs₂, Function.update_self, Function.update_of_ne hne.symm, put_tl_stay,
      List.reverse_reverse, Function.update_idem]
    rfl
  have h3 : fire (unwrite A i) s₂ = some (Function.update (Function.update s A
      (tl (List.replicate j .done ++ L)
        (.done :: (ts.map .tile ++ .sep :: (List.replicate a .done ++ R))))) i (obT T)) := by
    refine fire_unwrite.mpr ⟨b, ?_, ?_⟩
    · rw [hs₂, Function.update_of_ne hne, Function.update_self]
      rfl
    · rw [hs₂, Function.update_of_ne hne, Function.update_self, Function.update_self, put_tl_left,
        hi₁]
      have h4 : put (ob b.1, 0) (put ((obT (put (b.2.1, b.2.2) T) : ℤ → Sym σ) 0, -b.2.2)
          (obT (put (b.2.1, b.2.2) T))) = obT T := by
        rw [show (obT (put (b.2.1, b.2.2) T) : ℤ → Sym σ) 0 = ob (put (b.2.1, b.2.2) T 0) from rfl,
          put_obT, put_obT, undo_put T b hT]
      rw [h4, Function.update_comm hne.symm, Function.update_idem, Function.update_idem, hs₁,
        Function.update_idem]
      rfl
  constructor
  · intro t h
    rw [bcol, run_mul] at h
    obtain ⟨u, h5, h6⟩ := h
    obtain rfl := h1.1 u h5
    rw [run_mul] at h6
    obtain ⟨v, h7, h8⟩ := h6
    have h9 := (loop_left (t := v) hA₁ hu (by simp [IsTile]) hex).1 h7
    obtain rfl := Option.some.inj (h2.symm.trans h9)
    exact (Option.some.inj (h3.symm.trans (run_one.mp h8))).symm
  · have h9 := (loop_left (t := s₂) hA₁ hu (by simp [IsTile]) hex).2 h2
    refine (h1.2.mul (h9.mul ((Det.one h3).2))).mono ?_
    simp
    omega

-- The way back over a transcript.
theorem det_backward (hne : A ≠ i) {R : List (Sym σ)} {a j : ℕ} {cs : List (Tile × List Tile)}
    (hA : s A = tl (List.replicate a .done ++ (cursSyms j cs).reverse) R)
    (hT : Fits (cs.map Prod.fst) T) (hi : s i = obT (after (cs.map Prod.fst) T)) :
    Det ((bcol A i)∗ * loop A (· = .done) (-1) (scan A (· = default) 1))
      (2 * (cursSyms (σ := σ) j cs).length + a + 1) s (Function.update (Function.update s A
        (tp [] (colsSyms (j + 1) (cs.map Prod.snd) ++ (List.replicate a .done ++ R)))) i
          (obT T)) := by
  induction cs using List.reverseRecOn generalizing s a R with
  | nil =>
    have hA' : s A = tl (List.replicate a .done) R := by simpa [cursSyms] using hA
    have hself : ∀ x, Function.update (Function.update s A x) i (obT T) =
        Function.update s A x := by
      intro x
      have : obT T = s i := hi.symm
      rw [this, ← Function.update_of_ne hne.symm x s, Function.update_eq_self]
    have h1 := det_loop_blank (p := (· = .done)) hA' (fun y hy ↦ List.eq_of_mem_replicate hy)
      (by simp [default_sym])
    rw [List.reverse_replicate, List.length_replicate] at h1
    simp only [colsSyms, List.map_nil, List.flatten_nil, List.nil_append, hself, cursSyms,
      List.length_nil, Nat.mul_zero, Nat.zero_add]
    refine ⟨fun t h ↦ ?_, h1.2.star_exit⟩
    rcases run_star_mul.mp h with h | ⟨s', h, -⟩
    · exact h1.1 t h
    · exfalso
      rw [bcol, run_mul] at h
      obtain ⟨u, h, -⟩ := h
      have h2 := (loop_left (t := u) (l := []) (u := List.replicate a .done) (r := R)
        (p := (· = .done)) (ℓ := scan A (· = .sep) (-1)) (by simpa using hA')
        (fun y hy ↦ List.eq_of_mem_replicate hy) (by simp [default_sym])
        fun s t h ↦ by simp [(fire_scan.mp h).1]).1 h
      have := (fire_scan.mp h2).1
      simp [default_sym] at this
  | append_singleton cs p ih =>
    obtain ⟨b, ts⟩ := p
    have hA' : s A = tl (List.replicate a .done ++ ((curSyms j b ts).reverse ++
        (cursSyms j cs).reverse)) R := by simpa [cursSyms] using hA
    rw [List.map_append, List.map_singleton] at hT hi
    rw [fits_append_singleton] at hT
    rw [after_append_singleton] at hi
    have h1 := det_bcol hne hA' hT.2 hi
    have h2 := ih (s := Function.update (Function.update s A
      (tl (List.replicate j .done ++ (cursSyms j cs).reverse)
        (.done :: (ts.map .tile ++ .sep :: (List.replicate a .done ++ R))))) i
          (obT (after (cs.map Prod.fst) T))) (a := j)
      (R := .done :: (ts.map .tile ++ .sep :: (List.replicate a .done ++ R)))
      (by rw [Function.update_of_ne hne, Function.update_self]) hT.1 (Function.update_self _ _ _)
    have h3 : colsSyms (j + 1) (cs.map Prod.snd) ++ (List.replicate j .done ++
        .done :: (ts.map .tile ++ .sep :: (List.replicate a .done ++ R))) =
        colsSyms (j + 1) ((cs ++ [(b, ts)]).map Prod.snd) ++ (List.replicate a .done ++ R) := by
      simp [colsSyms, colSyms, List.replicate_succ']
    rw [h3, Function.update_comm hne.symm, Function.update_idem, Function.update_idem] at h2
    constructor
    · intro t h
      rcases run_star_mul.mp h with h | ⟨s', h, h'⟩
      · exfalso
        have h4 := (loop_left (t := t) (u := List.replicate a .done) (p := (· = .done))
          (ℓ := scan A (· = default) 1) hA' (fun y hy ↦ List.eq_of_mem_replicate hy)
          (by simp [curSyms]) fun s t h ↦ by simp [(fire_scan.mp h).1, default_sym]).1 h
        have := (fire_scan.mp h4).1
        simp [curSyms, default_sym] at this
      · obtain rfl := h1.1 s' h
        exact h2.1 t h'
    · refine (h1.2.star_step h2.2).mono ?_
      simp [cursSyms, curSyms]
      omega

-- A pass checks that the first unused tiles of all columns fit on tape `i`, and marks them as used;
-- it leaves tape `i` as it was.
public theorem run_pass (hne : A ≠ i) {j : ℕ} {cols : List (List Tile)}
    (hA : s A = tp [] (colsSyms j cols)) (hi : s i = obT T) :
    (∀ t, Run (pass A i) s t → (∀ c ∈ cols, c ≠ []) ∧ Fits (rowOf 0 cols) T ∧
      t = Function.update s A (tp [] (colsSyms (j + 1) (cols.map List.tail)))) ∧
    ((∀ c ∈ cols, c ≠ []) → Fits (rowOf 0 cols) T →
      RunIn (pass A i) (3 * (colsSyms (σ := σ) j cols).length + 2) s
        (Function.update s A (tp [] (colsSyms (j + 1) (cols.map List.tail))))) := by
  have hself : ∀ x, Function.update (Function.update s A x) i (obT T) = Function.update s A x := by
    intro x
    have : obT T = s i := hi.symm
    rw [this, ← Function.update_of_ne hne.symm x s, Function.update_eq_self]
  have hrow : ∀ cs : List (Tile × List Tile),
      rowOf 0 (cs.map fun p ↦ p.1 :: p.2) = cs.map Prod.fst := by
    intro cs
    simp [rowOf]
  have htail : ∀ cs : List (Tile × List Tile),
      (cs.map fun p ↦ p.1 :: p.2).map List.tail = cs.map Prod.snd := by
    intro cs
    simp
  have hlen : ∀ cs : List (Tile × List Tile), (cursSyms (σ := σ) j cs).length =
      (colsSyms (σ := σ) j (cs.map fun p ↦ p.1 :: p.2)).length := by
    intro cs
    simp [cursSyms, colsSyms, curSyms, colSyms, Function.comp_def]
  have h2 : ∀ cs : List (Tile × List Tile), Fits (cs.map Prod.fst) T → _ := fun cs hcs ↦
    det_backward (a := 0) (R := []) (j := j) (cs := cs) hne
      (s := Function.update (Function.update s A (tl ((cursSyms j cs).reverse ++ []) [])) i
        (obT (after (cs.map Prod.fst) T)))
      (by rw [Function.update_of_ne hne, Function.update_self]; simp) hcs
      (Function.update_self _ _ _)
  have h3 : ∀ cs : List (Tile × List Tile), Function.update (Function.update (Function.update
      (Function.update s A (tl ((cursSyms j cs).reverse ++ []) [])) i
        (obT (after (cs.map Prod.fst) T))) A (tp [] (colsSyms (j + 1) (cs.map Prod.snd) ++
          (List.replicate 0 .done ++ [])))) i (obT T) =
      Function.update s A (tp [] (colsSyms (j + 1) (cs.map Prod.snd))) := by
    intro cs
    rw [Function.update_comm hne.symm, Function.update_idem, Function.update_idem, hself]
    simp
  have hassoc : (pass A i : Language (Letter ι (Sym σ))) =
      (fcol A i)∗ * one (scan A (· = default) (-1)) *
        ((bcol A i)∗ * loop A (· = .done) (-1) (scan A (· = default) 1)) := by
    rw [pass, mul_assoc]
  rw [hassoc]
  constructor
  · intro t h
    obtain ⟨u, h4, h5⟩ := run_mul.mp h
    obtain ⟨cs, rfl, hcs, rfl⟩ := (run_forward hne hA hi).1 h4
    refine ⟨fun c hc ↦ ?_, by rwa [hrow], ?_⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
      exact List.cons_ne_nil _ _
    rw [htail, ← h3]
    exact (h2 cs hcs).1 t h5
  · intro hc hf
    obtain ⟨cs, rfl⟩ : ∃ cs : List (Tile × List Tile), cols = cs.map fun p ↦ p.1 :: p.2 := by
      refine ⟨cols.map fun c ↦ (c.headD (none, none, 0), c.tail), ?_⟩
      rw [List.map_map]
      refine (List.map_id _).symm.trans (List.map_congr_left fun c hc' ↦ ?_)
      cases c with
      | nil => exact absurd rfl (hc _ hc')
      | cons b ts => rfl
    rw [hrow] at hf
    have h4 := (run_forward (t := s) hne hA hi).2 cs rfl hf
    have h5 := (h2 cs hf).2
    rw [h3, hlen] at h5
    rw [htail]
    exact (h4.mul h5).mono (by omega)

/-! ### All remaining rows -/

variable {S : ι}

-- Check that all tiles of the transcript are used.
public def allUsed (A : ι) : Language (Letter ι (Sym σ)) :=
  loop A (fun y ↦ y = .done ∨ y = .sep) 1 (scan A (· = default) 0)

public theorem isRegular_allUsed (A : ι) : (allUsed A : Language (Letter ι (Sym σ))).IsRegular :=
  isRegular_loop _ _ _ _

theorem run_loop_all {p : Sym σ → Prop} {d : SignType} {l X : List (Sym σ)} (hs : s i = tp l X)
    (hX : ∀ y ∈ X, y ≠ default) (h : Run (loop i p 1 (scan i (· = default) d)) s t) :
    ∀ y ∈ X, p y := by
  induction X generalizing s l with
  | nil => simp
  | cons y X ih =>
    have h0 : s i 0 = y := by rw [hs]; rfl
    rcases run_loop_iff.mp h with h | ⟨h1, h2⟩
    · exact absurd (h0 ▸ (fire_scan.mp h).1) (hX y List.mem_cons_self)
    · refine List.forall_mem_cons.mpr ⟨h0 ▸ h1, ih (l := y :: l) ?_
        (fun z hz ↦ hX z (List.mem_cons_of_mem _ hz)) h2⟩
      rw [Function.update_self, h0, hs, put_right]
      rfl

public theorem colsSyms_ne_blank (j : ℕ) (cols : List (List Tile)) :
    ∀ y ∈ colsSyms (σ := σ) j cols, y ≠ default := by
  simp only [colsSyms, colSyms, List.mem_flatten, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.mem_append, List.mem_replicate, List.mem_singleton]
  rintro y c - (⟨-, rfl⟩ | ⟨b, -, rfl⟩ | rfl) <;> simp [default_sym]

theorem run_allUsed {j : ℕ} {cols : List (List Tile)} (hA : s A = tp [] (colsSyms j cols)) :
    (Run (allUsed A) s t → ∀ c ∈ cols, c = []) ∧ ((∀ c ∈ cols, c = []) →
      ∃ t, RunIn (allUsed A) ((colsSyms (σ := σ) j cols).length + 1) s t) := by
  constructor
  · intro h c hc
    have h1 := run_loop_all hA (colsSyms_ne_blank j cols) h
    cases c with
    | nil => rfl
    | cons b ts =>
      have := h1 (.tile b) (by
        simp only [colsSyms, List.mem_flatten, List.mem_map]
        exact ⟨_, ⟨_, hc, rfl⟩, by simp [colSyms]⟩)
      simp at this
  · intro h
    refine ⟨_, (loop_right (u := colsSyms j cols) (l := []) (r := []) (by simpa using hA) ?_
      (by simp [default_sym]) (fun s t h ↦ by simp [(fire_scan.mp h).1, default_sym])).2
      (fire_scan.mpr ⟨by simp, rfl⟩)⟩
    simp only [colsSyms, colSyms, List.mem_flatten, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, List.mem_append, List.mem_replicate, List.mem_singleton]
    rintro y c hc (⟨-, rfl⟩ | ⟨b, hb, rfl⟩ | rfl)
    · exact Or.inl rfl
    · simp [h c hc] at hb
    · exact Or.inr rfl

public theorem rowOf_succ (k : ℕ) (cols : List (List Tile)) :
    rowOf (k + 1) cols = rowOf k (cols.map List.tail) := by
  simp only [rowOf, List.map_map]
  refine List.map_congr_left fun c _ ↦ ?_
  cases c <;> simp

public theorem length_colsSyms_tail (j : ℕ) {cols : List (List Tile)} (h : ∀ c ∈ cols, c ≠ []) :
    (colsSyms (σ := σ) (j + 1) (cols.map List.tail)).length =
      (colsSyms (σ := σ) j cols).length := by
  induction cols with
  | nil => rfl
  | cons c cols ih =>
    have ih' := ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
    have hc := h c List.mem_cons_self
    simp only [colsSyms, List.map_cons, List.flatten_cons, List.length_append] at ih' ⊢
    rw [ih']
    cases c with
    | nil => exact absurd rfl hc
    | cons b ts => simp [colSyms]; omega

-- Passes on a blank tape until all tiles are used: every column has the same number of unused
-- tiles, and all their rows fit on the blank tape.
public theorem run_passes (hne : A ≠ S) (hS : s S = obT fun _ ↦ none) {j : ℕ}
    {cols : List (List Tile)} (hA : s A = tp [] (colsSyms j cols)) :
    (Run ((pass A S)∗ * allUsed A) s t → ∃ r, (∀ c ∈ cols, c.length = r) ∧
      ∀ k < r, Fits (rowOf k cols) fun _ ↦ none) ∧
    ∀ r, (∀ c ∈ cols, c.length = r) → (∀ k < r, Fits (rowOf k cols) fun _ ↦ none) →
      ∃ t, RunIn ((pass A S)∗ * allUsed A) ((r + 1) * (3 * (colsSyms (σ := σ) j cols).length + 2))
        s t := by
  constructor
  · intro h
    obtain ⟨s', h1, h2⟩ := run_mul.mp h
    rw [run_star] at h1
    induction h1 using Relation.ReflTransGen.head_induction_on generalizing j cols with
    | refl => exact ⟨0, fun c hc ↦ by simp [(run_allUsed hA).1 h2 c hc], by simp⟩
    | head h3 _ ih =>
      obtain ⟨h4, h5, rfl⟩ := (run_pass hne hA hS).1 _ h3
      obtain ⟨r, h6, h7⟩ := ih (by rw [Function.update_of_ne hne.symm, hS])
        (Function.update_self _ _ _) (run_mul.mpr ⟨s', run_star.mpr ‹_›, h2⟩)
      refine ⟨r + 1, fun c hc ↦ ?_, fun k hk ↦ ?_⟩
      · have h8 := h6 c.tail (List.mem_map_of_mem hc)
        have h9 := List.length_pos_iff.mpr (h4 c hc)
        rw [List.length_tail] at h8
        omega
      · cases k with
        | zero => exact h5
        | succ k => rw [rowOf_succ]; exact h7 k (by omega)
  · intro r
    induction r generalizing s j cols with
    | zero =>
      intro h _
      obtain ⟨t, ht⟩ := (run_allUsed (t := s) hA).2 fun c hc ↦ List.length_eq_zero_iff.mp (h c hc)
      exact ⟨t, ht.star_exit.mono (by omega)⟩
    | succ r ih =>
      intro h h'
      have hc : ∀ c ∈ cols, c ≠ [] := fun c hc h0 ↦ by simpa [h0] using h c hc
      have h1 := (run_pass hne hA hS).2 hc (h' 0 (by omega))
      obtain ⟨t, ht⟩ := ih
        (s := Function.update s A (tp [] (colsSyms (j + 1) (cols.map List.tail))))
        (by rw [Function.update_of_ne hne.symm, hS]) (Function.update_self _ _ _)
        (fun c hc' ↦ by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
          rw [List.length_tail, h d hd]
          rfl)
        fun k hk ↦ by rw [← rowOf_succ]; exact h' (k + 1) (by omega)
      refine ⟨t, (h1.star_step ht).mono ?_⟩
      rw [length_colsSyms_tail j hc]
      apply le_of_eq
      ring

end Cslib.Complexity.NondetTimeHierarchy.Internal
