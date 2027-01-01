/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy.Internal.Pass

/-! # Guessing a transcript from a description -/

noncomputable section

namespace Cslib.Complexity.NondetTimeHierarchy.Internal

open scoped Computability

variable {σ ι : Type} [DecidableEq ι] {A : ι} {s t : Store ι (Sym σ)}

/-! ### Unary codes -/

-- The code `1ⁿ0` of `n`.
@[expose] public def uno (n : ℕ) : List Bool := List.replicate n true ++ [false]

-- The code of a list of numbers.
@[expose] public def unary (ns : List ℕ) : List Bool := (ns.map uno).flatten

-- The tape symbols of a word.
@[expose] public def bits (x : List Bool) : List (Sym σ) := x.map .bit

variable {Z : ι} {l a : List (Sym σ)} {v : List Bool}

-- Read the code of `n` on tape `Z`.
def readNum (Z : ι) (n : ℕ) : List (Letter ι (Sym σ)) :=
  List.replicate n (scan Z (· = .bit true) 1) ++ [scan Z (· = .bit false) 1]

-- The letter that reads `0` on tape `Z` and writes `g` on tape `A`.
def readWrite (Z A : ι) (g : Sym σ) : Letter ι (Sym σ) :=
  open scoped Classical in on₂ Z A fun y _ ↦ if y = .bit false then some ((y, 1), (g, 1)) else none

-- Read the code of `n` on tape `Z` and write `g` on tape `A`.
def copyNum (Z A : ι) (n : ℕ) (g : Sym σ) : List (Letter ι (Sym σ)) :=
  List.replicate n (scan Z (· = .bit true) 1) ++ [readWrite Z A g]

theorem scan_bit (hs : s Z = tp l (bits v)) (b : Bool) : fire (scan Z (· = .bit b) 1) s = some t ↔
    ∃ v', v = b :: v' ∧ t = Function.update s Z (tp (.bit b :: l) (bits v')) := by
  rw [fire_scan, hs, tp_zero, put_right]
  cases v with
  | nil => simp [bits, default_sym]
  | cons c v =>
    simp only [bits, List.map_cons, List.headD_cons, Sym.bit.injEq, List.tail_cons, List.cons.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨v, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

theorem fire_readWrite (hs : s Z = tp l (bits v)) (hA : s A = tp a []) (g : Sym σ) :
    fire (readWrite Z A g) s = some t ↔ ∃ v', v = false :: v' ∧
      t = Function.update (Function.update s Z (tp (.bit false :: l) (bits v'))) A
        (tp (g :: a) []) := by
  rw [readWrite, fire_on₂, hs, hA, tp_zero]
  cases v with
  | nil => simp [bits, default_sym]
  | cons c v =>
    cases c
    · simp [bits, eq_comm]
    · simp [bits]

theorem bits_ones (n : ℕ) (l : List (Sym σ)) :
    (bits (List.replicate (n + 1) true)).reverse ++ l =
      (bits (List.replicate n true)).reverse ++ .bit true :: l := by
  simp [bits, List.replicate_succ]

theorem exec_ones (hs : s Z = tp l (bits v)) (n : ℕ) (ℓ : Letter ι (Sym σ)) :
    exec (List.replicate n (scan Z (· = .bit true) 1) ++ [ℓ]) s = some t ↔
      ∃ v', v = List.replicate n true ++ v' ∧ fire ℓ (Function.update s Z
        (tp ((bits (List.replicate n true)).reverse ++ l) (bits v'))) = some t := by
  induction n generalizing s l v with
  | zero =>
    have : Function.update s Z (tp l (bits v)) = s := by rw [← hs, Function.update_eq_self]
    simp [exec, bits] at this ⊢
    simp [this]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, exec, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u, h1, h2⟩
      obtain ⟨v', rfl, rfl⟩ := (scan_bit hs true).mp h1
      obtain ⟨v'', rfl, h3⟩ := (ih (Function.update_self _ _ _)).mp h2
      refine ⟨v'', rfl, ?_⟩
      rwa [Function.update_idem, ← bits_ones] at h3
    · rintro ⟨v', rfl, h⟩
      refine ⟨_, (scan_bit hs true).mpr ⟨_, rfl, rfl⟩, (ih (Function.update_self _ _ _)).mpr
        ⟨v', rfl, ?_⟩⟩
      rwa [Function.update_idem, ← bits_ones]

theorem run_readNum (hs : s Z = tp l (bits v)) (n : ℕ) : Run (word (readNum Z n)) s t ↔
    ∃ v', v = uno n ++ v' ∧
      t = Function.update s Z (tp ((bits (uno n)).reverse ++ l) (bits v')) := by
  rw [run_word, readNum, exec_ones hs]
  constructor
  · rintro ⟨v', rfl, h⟩
    obtain ⟨v'', rfl, rfl⟩ := (scan_bit (Function.update_self _ _ _) false).mp h
    exact ⟨v'', by simp [uno], by simp [uno, bits]⟩
  · rintro ⟨v', rfl, rfl⟩
    exact ⟨false :: v', by simp [uno], (scan_bit (Function.update_self _ _ _) false).mpr
      ⟨v', rfl, by simp [uno, bits]⟩⟩

theorem run_copyNum (hne : Z ≠ A) (hs : s Z = tp l (bits v)) (hA : s A = tp a []) (n : ℕ)
    (g : Sym σ) : Run (word (copyNum Z A n g)) s t ↔ ∃ v', v = uno n ++ v' ∧
      t = Function.update (Function.update s Z (tp ((bits (uno n)).reverse ++ l) (bits v'))) A
        (tp (g :: a) []) := by
  have hA' : ∀ x, Function.update s Z x A = tp a [] := fun x ↦ by
    rw [Function.update_of_ne hne.symm, hA]
  rw [run_word, copyNum, exec_ones hs]
  constructor
  · rintro ⟨v', rfl, h⟩
    obtain ⟨v'', rfl, rfl⟩ := (fire_readWrite (Function.update_self _ _ _) (hA' _) g).mp h
    exact ⟨v'', by simp [uno], by simp [uno, bits]⟩
  · rintro ⟨v', rfl, rfl⟩
    exact ⟨false :: v', by simp [uno], (fire_readWrite (Function.update_self _ _ _) (hA' _) g).mpr
      ⟨v', rfl, by simp [uno, bits]⟩⟩

theorem length_readNum (n : ℕ) : (readNum (σ := σ) Z n).length = (uno n).length := by
  simp [readNum, uno]

theorem length_copyNum (n : ℕ) (g : Sym σ) : (copyNum Z A n g).length = (uno n).length := by
  simp [copyNum, uno]

-- Skip one code on tape `Z`.
def skipNum (Z : ι) : Language (Letter ι (Sym σ)) :=
  loop Z (· = .bit true) 1 (scan Z (· = .bit false) 1)

theorem run_skipNum (hs : s Z = tp l (bits v)) (h : Run (skipNum Z) s t) :
    ∃ n v', v = uno n ++ v' ∧
      t = Function.update s Z (tp ((bits (uno n)).reverse ++ l) (bits v')) := by
  induction v generalizing s l with
  | nil =>
    have h0 : s Z 0 = .blank := by rw [hs]; rfl
    rcases run_loop_iff.mp h with h | ⟨h, -⟩
    · simpa [h0] using (fire_scan.mp h).1
    · simp [h0] at h
  | cons b v ih =>
    rcases run_loop_iff.mp h with h | ⟨h1, h2⟩
    · obtain ⟨v', hv, rfl⟩ := (scan_bit hs false).mp h
      exact ⟨0, v', hv, by simp [uno, bits]⟩
    · have hb : b = true := by simpa [hs, bits] using h1
      subst hb
      have h3 : put (s Z 0, 1) (s Z) = tp (.bit true :: l) (bits v) := by
        rw [hs, tp_zero, put_right]
        rfl
      rw [h3] at h2
      obtain ⟨n, v', rfl, rfl⟩ := ih (Function.update_self _ _ _) h2
      exact ⟨n + 1, v', by simp [uno, List.replicate_succ],
        by simp [uno, bits, List.replicate_succ]⟩

theorem runIn_skipNum (n : ℕ) (hs : s Z = tp l (bits (uno n ++ v))) :
    RunIn (skipNum Z) (uno n).length s
      (Function.update s Z (tp ((bits (uno n)).reverse ++ l) (bits v))) := by
  have h := det_loop_scan_right (i := Z) (s := s) (p := (· = .bit true)) (q := (· = .bit false))
    (u := List.replicate n (.bit true)) (y := .bit false) (r := bits v) (l := l)
    (by simpa [uno, bits] using hs) (fun y hy ↦ List.eq_of_mem_replicate hy) rfl (by simp)
  have h2 : RunIn (skipNum Z) _ _ _ := h.2
  simpa [uno, bits] using h2

/-! ### Guessing a transcript -/

theorem run_skips (hs : s Z = tp l (bits v)) (h : Run (skipNum Z)∗ s t) :
    ∃ ns v', v = unary ns ++ v' ∧
      t = Function.update s Z (tp ((bits (unary ns)).reverse ++ l) (bits v')) := by
  rw [run_star] at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing l v with
  | refl =>
    refine ⟨[], v, rfl, ?_⟩
    rw [show tp ((bits (unary [])).reverse ++ l) (bits v) = t Z from hs.symm,
      Function.update_eq_self]
  | head h _ ih =>
    obtain ⟨n, v', rfl, rfl⟩ := run_skipNum hs h
    obtain ⟨ns, v'', rfl, h'⟩ := ih (Function.update_self _ _ _)
    exact ⟨n :: ns, v'', by simp [unary], by rw [h']; simp [unary, bits]⟩

theorem runIn_skips (ns : List ℕ) (hs : s Z = tp l (bits (unary ns ++ v))) :
    RunIn (skipNum Z)∗ (unary ns).length s
      (Function.update s Z (tp ((bits (unary ns)).reverse ++ l) (bits v))) := by
  induction ns generalizing s l with
  | nil =>
    rw [show tp ((bits (unary [])).reverse ++ l) (bits v) = s Z from hs.symm,
      Function.update_eq_self]
    exact RunIn.star_nil s
  | cons n ns ih =>
    have h1 := runIn_skipNum n (s := s) (Z := Z) (l := l) (v := unary ns ++ v)
      (by rw [hs]; simp [unary])
    have h2 := ih
      (s := Function.update s Z (tp ((bits (uno n)).reverse ++ l) (bits (unary ns ++ v))))
      (Function.update_self _ _ _)
    rw [Function.update_idem] at h2
    have h3 := h1.star_cons h2
    simpa [unary, bits] using h3

-- The letters of the description of a machine: columns are written as a start letter, which says
-- whether the column is a last column, their tiles, and an end letter.
public inductive Ltr
  | tag (b : Bool)
  | sep
  | tile (t : Tile)

-- The code of a letter; `0` is not used.
@[expose] public def Ltr.code : Ltr → ℕ
  | .tag b => 1 + b.toNat
  | .sep => 3
  | .tile t => 4 + (Finite.equivFin Tile t).val

public theorem Ltr.code_injective : Function.Injective Ltr.code := by
  rintro (b | _ | t) (b' | _ | t') h
  · cases b <;> cases b' <;> simp_all [Ltr.code]
  · cases b <;> simp [Ltr.code] at h
  · cases b <;> simp only [Ltr.code, Bool.toNat_false, Bool.toNat_true] at h <;> omega
  · cases b' <;> simp [Ltr.code] at h
  · rfl
  · simp only [Ltr.code] at h
    omega
  · cases b' <;> simp only [Ltr.code, Bool.toNat_false, Bool.toNat_true] at h <;> omega
  · simp only [Ltr.code] at h
    omega
  · simp only [Ltr.code, Nat.add_left_cancel_iff] at h
    rw [(Finite.equivFin Tile).injective (Fin.ext h)]

-- The letters of a column.
@[expose] public def colLtrs (b : Bool) (c : List Tile) : List Ltr :=
  .tag b :: (c.map .tile ++ [.sep])

-- The code of a word of letters.
@[expose] public def ltrs (w : List Ltr) : List Bool := unary (w.map Ltr.code)

-- Copy the tiles of a column from tape `Z` to tape `A`.
def copyTiles (Z A : ι) : Language (Letter ι (Sym σ)) :=
  (anyOf fun t : Tile ↦ word (copyNum Z A (Ltr.tile t).code (.tile t)))∗

theorem run_copyTiles (hne : Z ≠ A) (hs : s Z = tp l (bits v)) (hA : s A = tp a [])
    (h : Run (copyTiles Z A) s t) :
    ∃ (c : List Tile) (v' : List Bool), v = ltrs (c.map .tile) ++ v' ∧
      t = Function.update (Function.update s Z
        (tp ((bits (ltrs (c.map .tile))).reverse ++ l) (bits v'))) A
        (tp ((c.map .tile).reverse ++ a) []) := by
  rw [copyTiles, run_star] at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing l v a with
  | refl =>
    refine ⟨[], v, rfl, ?_⟩
    change t = Function.update (Function.update t Z (tp l (bits v))) A (tp a [])
    rw [← hs, ← hA, Function.update_eq_self, Function.update_eq_self]
  | head h _ ih =>
    obtain ⟨b, h⟩ := run_anyOf.mp h
    obtain ⟨v', rfl, rfl⟩ := (run_copyNum hne hs hA _ _).mp h
    obtain ⟨c, v'', rfl, h'⟩ := ih (by rw [Function.update_of_ne hne, Function.update_self])
      (Function.update_self _ _ _)
    refine ⟨b :: c, v'', by simp [ltrs, unary], ?_⟩
    rw [h', Function.update_comm hne.symm, Function.update_idem, Function.update_idem]
    simp [ltrs, unary, bits]

theorem runIn_copyTiles (hne : Z ≠ A) (c : List Tile)
    (hs : s Z = tp l (bits (ltrs (c.map .tile) ++ v))) (hA : s A = tp a []) :
    RunIn (copyTiles Z A) (ltrs (c.map .tile)).length s
      (Function.update (Function.update s Z
        (tp ((bits (ltrs (c.map .tile))).reverse ++ l) (bits v))) A
        (tp ((c.map .tile).reverse ++ a) [])) := by
  induction c generalizing s l a with
  | nil =>
    have : Function.update (Function.update s Z (tp ((bits (ltrs ([].map .tile))).reverse ++ l)
        (bits v))) A (tp (([].map .tile).reverse ++ a) []) = s := by
      have h1 : tp ((bits (ltrs ([].map Ltr.tile))).reverse ++ l) (bits v) = s Z := by
        rw [hs]; rfl
      have h2 : tp (([].map Sym.tile).reverse ++ a) [] = s A := by rw [hA]; rfl
      rw [h1, h2, Function.update_eq_self, Function.update_eq_self]
    rw [this]
    exact RunIn.star_nil s
  | cons b c ih =>
    have h1 := (run_copyNum hne (l := l) (v := uno (Ltr.tile b).code ++ (ltrs (c.map .tile) ++ v))
      (t := _) (by rw [hs]; simp [ltrs, unary]) hA (Ltr.tile b).code (.tile b)).mpr ⟨_, rfl, rfl⟩
    have h1' := RunIn.anyOf (P := fun t : Tile ↦ word (copyNum Z A (Ltr.tile t).code (.tile t))) b
      h1.runIn_word
    have h2 := ih (s := Function.update (Function.update s Z
        (tp ((bits (uno (Ltr.tile b).code)).reverse ++ l) (bits (ltrs (c.map .tile) ++ v)))) A
        (tp (.tile b :: a) [])) (by rw [Function.update_of_ne hne, Function.update_self])
      (Function.update_self _ _ _)
    rw [Function.update_comm hne.symm, Function.update_idem, Function.update_idem] at h2
    have h3 : RunIn (copyTiles Z A) _ _ _ := h1'.star_cons h2
    rw [length_copyNum] at h3
    simpa [ltrs, unary, bits] using h3

theorem bits_append (x y : List Bool) : bits (σ := σ) (x ++ y) = bits x ++ bits y :=
  List.map_append

public theorem bits_ne_blank (x : List Bool) : ∀ y ∈ bits (σ := σ) x, y ≠ default := by
  intro y hy
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
  simp [default_sym]

-- Append to the transcript some column of the description, with start letter `tag b`.
def guessCol (Z A : ι) (b : Bool) : Language (Letter ι (Sym σ)) :=
  (skipNum Z)∗ * (word (readNum Z (Ltr.tag b).code) * (copyTiles Z A *
    (word (copyNum Z A Ltr.sep.code .sep) * goBack Z)))

-- The word `x` has the column `c` with start letter `tag b`, after `n` letters.
@[expose] public def HasCol (x : List Bool) (b : Bool) (c : List Tile) (n : ℕ) : Prop :=
  ∃ ns v, x = unary ns ++ (ltrs (colLtrs b c) ++ v) ∧
    (unary ns).length + (ltrs (colLtrs b c)).length = n

theorem ltrs_colLtrs (b : Bool) (c : List Tile) : ltrs (colLtrs b c) =
    uno (Ltr.tag b).code ++ (ltrs (c.map .tile) ++ uno Ltr.sep.code) := by
  simp [ltrs, colLtrs, unary]

theorem run_guessCol (hne : Z ≠ A) {x : List Bool} (hs : s Z = tp [] (bits x)) (hA : s A = tp a [])
    (b : Bool) :
    (Run (guessCol Z A b) s t → ∃ c n, HasCol x b c n ∧
      t = Function.update s A (tp ((colSyms 0 c).reverse ++ a) [])) ∧
    ∀ c n, HasCol x b c n →
      RunIn (guessCol Z A b) (2 * n + 2) s
        (Function.update s A (tp ((colSyms 0 c).reverse ++ a) [])) := by
  -- the states on the way
  have upd : ∀ (y y' : ℤ → Sym σ) (w : ℤ → Sym σ), Function.update (Function.update
      (Function.update s Z y) A w) Z y' = Function.update (Function.update s Z y') A w := by
    intro y y' w
    rw [Function.update_comm hne.symm, Function.update_idem]
  have fin : ∀ w : ℤ → Sym σ, Function.update (Function.update s Z (tp [] (bits x))) A w =
      Function.update s A w := by
    intro w
    rw [← hs, Function.update_eq_self]
  have hc : ∀ (ns : List ℕ) (c : List Tile), (bits (uno Ltr.sep.code)).reverse ++
      ((bits (ltrs (c.map .tile))).reverse ++ ((bits (uno (Ltr.tag b).code)).reverse ++
        ((bits (unary ns)).reverse ++ []))) =
      (bits (σ := σ) (unary ns ++ ltrs (colLtrs b c))).reverse := by
    intro ns c
    simp [ltrs_colLtrs, bits]
  constructor
  · intro h
    obtain ⟨s₁, h1, h⟩ := run_mul.mp h
    obtain ⟨ns, v₁, rfl, rfl⟩ := run_skips hs h1
    obtain ⟨s₂, h2, h⟩ := run_mul.mp h
    obtain ⟨v₂, rfl, rfl⟩ := (run_readNum (Function.update_self _ _ _) _).mp h2
    rw [Function.update_idem] at h
    obtain ⟨s₃, h3, h⟩ := run_mul.mp h
    obtain ⟨c, v₃, rfl, rfl⟩ := run_copyTiles hne (Function.update_self _ _ _)
      (by rw [Function.update_of_ne hne.symm, hA]) h3
    rw [Function.update_idem] at h
    obtain ⟨s₄, h4, h⟩ := run_mul.mp h
    obtain ⟨v₄, rfl, rfl⟩ := (run_copyNum hne (by rw [Function.update_of_ne hne,
      Function.update_self]) (Function.update_self _ _ _) _ _).mp h4
    rw [upd, Function.update_idem] at h
    have h5 := (det_goBack (a := bits (unary ns ++ ltrs (colLtrs b c))) (r := bits v₄)
      (by rw [Function.update_of_ne hne, Function.update_self, hc]) (bits_ne_blank _)).1 t h
    refine ⟨c, _, ⟨ns, v₄, by simp [ltrs_colLtrs], rfl⟩, ?_⟩
    rw [h5, upd, ← bits_append]
    have : unary ns ++ ltrs (colLtrs b c) ++ v₄ = unary ns ++ (uno (Ltr.tag b).code ++
      (ltrs (c.map .tile) ++ (uno Ltr.sep.code ++ v₄))) := by simp [ltrs_colLtrs]
    rw [this, fin]
    simp [colSyms]
  · rintro c n ⟨ns, v, rfl, rfl⟩
    have hv : ltrs (colLtrs b c) ++ v = uno (Ltr.tag b).code ++
      (ltrs (c.map .tile) ++ (uno Ltr.sep.code ++ v)) := by simp [ltrs_colLtrs]
    have h1 := runIn_skips ns hs
    rw [hv] at h1
    have h2 := ((run_readNum (s := Function.update s Z
      (tp ((bits (unary ns)).reverse ++ []) (bits (uno (Ltr.tag b).code ++ (ltrs (c.map .tile) ++
        (uno Ltr.sep.code ++ v)))))) (t := _) (Function.update_self _ _ _) _).mpr
          ⟨_, rfl, rfl⟩).runIn_word
    rw [Function.update_idem] at h2
    have h3 := runIn_copyTiles hne c (s := Function.update s Z
      (tp ((bits (uno (Ltr.tag b).code)).reverse ++ ((bits (unary ns)).reverse ++ []))
        (bits (ltrs (c.map .tile) ++ (uno Ltr.sep.code ++ v))))) (a := a)
      (Function.update_self _ _ _) (by rw [Function.update_of_ne hne.symm, hA])
    rw [Function.update_idem] at h3
    have h4 := ((run_copyNum hne (s := Function.update (Function.update s Z
      (tp ((bits (ltrs (c.map .tile))).reverse ++ ((bits (uno (Ltr.tag b).code)).reverse ++
        ((bits (unary ns)).reverse ++ []))) (bits (uno Ltr.sep.code ++ v)))) A
        (tp ((c.map .tile).reverse ++ a) [])) (t := _) (by rw [Function.update_of_ne hne,
          Function.update_self]) (Function.update_self _ _ _) Ltr.sep.code .sep).mpr
            ⟨_, rfl, rfl⟩).runIn_word
    rw [upd, Function.update_idem] at h4
    have h5 := (det_goBack (a := bits (unary ns ++ ltrs (colLtrs b c))) (s := Function.update
      (Function.update s Z (tp ((bits (uno Ltr.sep.code)).reverse ++
        ((bits (ltrs (c.map .tile))).reverse ++ ((bits (uno (Ltr.tag b).code)).reverse ++
          ((bits (unary ns)).reverse ++ [])))) (bits v))) A
        (tp (.sep :: ((c.map .tile).reverse ++ a)) [])) (by rw [Function.update_of_ne hne,
      Function.update_self, hc]) (bits_ne_blank _)).2
    rw [upd, ← bits_append, List.append_assoc, fin] at h5
    have h6 : tp (.sep :: ((c.map .tile).reverse ++ a)) [] =
      (tp ((colSyms 0 c).reverse ++ a) [] : ℤ → Sym σ) := by simp [colSyms]
    rw [h6] at h5 h4
    refine (h1.mul (h2.mul (h3.mul (h4.mul h5)))).mono ?_
    rw [length_readNum, length_copyNum]
    simp only [ltrs_colLtrs, bits, List.length_map, List.length_append]
    omega

-- Guess a transcript: some columns that start with `tag false`, and one that starts with
-- `tag true`.
public def guess (Z A : ι) : Language (Letter ι (Sym σ)) :=
  (guessCol Z A false)∗ * guessCol Z A true

public theorem isRegular_guess (Z A : ι) :
    (guess Z A : Language (Letter ι (Sym σ))).IsRegular := by
  have h1 : (skipNum Z : Language (Letter ι (Sym σ))).IsRegular := isRegular_loop _ _ _ _
  have h2 : (copyTiles Z A : Language (Letter ι (Sym σ))).IsRegular :=
    Language.IsRegular.kstar (isRegular_anyOf fun _ ↦ isRegular_word _)
  have h3 : ∀ b, (guessCol Z A b : Language (Letter ι (Sym σ))).IsRegular := fun b ↦
    Language.IsRegular.mul (Language.IsRegular.kstar h1) (Language.IsRegular.mul
      (isRegular_word _) (Language.IsRegular.mul h2 (Language.IsRegular.mul (isRegular_word _)
        (isRegular_goBack _))))
  exact Language.IsRegular.mul (Language.IsRegular.kstar (h3 _)) (h3 _)

public theorem colsSyms_cons (j : ℕ) (c : List Tile) (cs : List (List Tile)) :
    colsSyms (σ := σ) j (c :: cs) = colSyms j c ++ colsSyms j cs := rfl

public theorem run_guess (hne : Z ≠ A) {x : List Bool} (hs : s Z = tp [] (bits x))
    (hA : s A = tp a []) :
    (Run (guess Z A) s t → ∃ cs c, (∀ d ∈ cs, ∃ n, HasCol x false d n) ∧ (∃ n, HasCol x true c n) ∧
      t = Function.update s A (tp ((colsSyms 0 (cs ++ [c])).reverse ++ a) [])) ∧
    ∀ cs c N, (∀ d ∈ cs, ∃ n ≤ N, HasCol x false d n) → (∃ n ≤ N, HasCol x true c n) →
      RunIn (guess Z A) ((cs.length + 1) * (2 * N + 2)) s
        (Function.update s A (tp ((colsSyms 0 (cs ++ [c])).reverse ++ a) [])) := by
  constructor
  · intro h
    obtain ⟨s', h1, h2⟩ := run_mul.mp h
    rw [run_star] at h1
    induction h1 using Relation.ReflTransGen.head_induction_on generalizing a with
    | refl =>
      obtain ⟨c, n, hc, rfl⟩ := (run_guessCol hne hs hA true).1 h2
      exact ⟨[], c, by simp, ⟨n, hc⟩, by simp [colsSyms]⟩
    | head h3 h4 ih =>
      obtain ⟨d, n, hd, rfl⟩ := (run_guessCol hne hs hA false).1 h3
      obtain ⟨cs, c, h5, h6, h7⟩ := ih (by rw [Function.update_of_ne hne, hs])
        (Function.update_self _ _ _) (run_mul.mpr ⟨s', run_star.mpr h4, h2⟩)
      refine ⟨d :: cs, c, List.forall_mem_cons.mpr ⟨⟨n, hd⟩, h5⟩, h6, ?_⟩
      rw [h7, Function.update_idem]
      simp [colsSyms_cons]
  · intro cs c N hcs hc
    induction cs generalizing s a with
    | nil =>
      obtain ⟨n, hn, hc⟩ := hc
      have h := ((run_guessCol (t := s) hne hs hA true).2 c n hc).star_exit
        (P := guessCol Z A false)
      refine (show RunIn (guess Z A) _ _ _ from ?_)
      have h1 : (colSyms 0 c : List (Sym σ)) = colsSyms 0 ([] ++ [c]) := by simp [colsSyms]
      rw [← h1]
      exact h.mono (by simp; omega)
    | cons d cs ih =>
      obtain ⟨⟨n, hn, hd⟩, hcs⟩ := List.forall_mem_cons.mp hcs
      have h1 := (run_guessCol (t := s) hne hs hA false).2 d n hd
      have h2 := ih (s := Function.update s A (tp ((colSyms 0 d).reverse ++ a) []))
        (by rw [Function.update_of_ne hne, hs]) (Function.update_self _ _ _) hcs
      rw [Function.update_idem] at h2
      have h3 : RunIn (guess Z A) _ _ _ := h1.star_step h2
      have h4 : (colsSyms 0 (d :: cs ++ [c]) : List (Sym σ)).reverse ++ a =
          (colsSyms 0 (cs ++ [c])).reverse ++ ((colSyms 0 d).reverse ++ a) := by
        simp [colsSyms_cons]
      rw [h4]
      refine h3.mono ?_
      simp only [List.length_cons]
      nlinarith

end Cslib.Complexity.NondetTimeHierarchy.Internal
