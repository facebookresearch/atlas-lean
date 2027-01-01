/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KPlumberDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to KPLUMBER

`satDec_polyManyOneRed_kPlumber` states that SAT has a polynomial-time many-one reduction to
KPLUMBER. The problem and its source are recorded in `CSLibExt.Complexity.NPComplete.KPlumberDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KPlumber

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity Karp PolynomialEncoding PolyRaw

/-! ### Tiles and rows -/

/-- The empty tile. -/
private abbrev blank : Tile := (false, false, false, false)

/-- The dead end. -/
private abbrev stub : Tile := (true, false, false, false)

/-- The straight line. -/
private abbrev line : Tile := (true, false, true, false)

/-- The curve. -/
private abbrev bend : Tile := (true, true, false, false)

/-- Some rotation of the tile `t` shows `n`, `e`, `s`, `w` on its north, east, south and west
sides. -/
private def Fits (t : Tile) (n e s w : Bool) : Prop :=
  ∃ k, rotatedSide t k 0 = n ∧ rotatedSide t k 1 = e ∧ rotatedSide t k 2 = s ∧
    rotatedSide t k 3 = w

private instance instDecidableFits (t : Tile) (n e s w : Bool) : Decidable (Fits t n e s w) :=
  inferInstanceAs (Decidable (∃ _, _))

private theorem fits_blank : ∀ n e s w, Fits blank n e s w →
    n = false ∧ e = false ∧ s = false ∧ w = false := by decide

private theorem fits_stub : ∀ n e s w, Fits stub n e s w ↔
    n.toNat + e.toNat + s.toNat + w.toNat = 1 := by decide

private theorem fits_line : ∀ n e s w, Fits line n e s w ↔ s = n ∧ e = w ∧ w = !n := by decide

private theorem fits_bend : ∀ n e s w, Fits bend n e s w ↔ s = !n ∧ e = !w := by decide

/-- The tiles of the row `ρ` can be rotated to fit each other and the signals `v` above and `v'`
below them, with no pipe end at the two ends of the row. The signal of an edge of the grid is `true`
when a pipe end lies on it. -/
private def Row (ρ : List Tile) (v v' : ℕ → Bool) : Prop :=
  ∃ h : ℕ → Bool, h 0 = false ∧ h ρ.length = false ∧
    ∀ c < ρ.length, Fits (ρ.getD c blank) (v c) (h (c + 1)) (v' c) (h c)

/-- The rows of `L`, from top to bottom, can be rotated to fit each other and the signals `v` above
and `v'` below them. -/
private def Rows : List (List Tile) → (ℕ → Bool) → (ℕ → Bool) → Prop
  | [], v, v' => v = v'
  | ρ :: L, v, v' => ∃ u, Row ρ v u ∧ Rows L u v'

private theorem rows_append (L M : List (List Tile)) (v v' : ℕ → Bool) :
    Rows (L ++ M) v v' ↔ ∃ u, Rows L v u ∧ Rows M u v' := by
  induction L generalizing v with
  | nil => simp [Rows]
  | cons ρ L ih =>
    simp only [List.cons_append, Rows, ih]
    exact ⟨fun ⟨u, hu, t, ht, h⟩ => ⟨t, ⟨u, hu, ht⟩, h⟩,
      fun ⟨t, ⟨u, hu, ht⟩, h⟩ => ⟨u, hu, t, ht, h⟩⟩

private theorem rows_iff {w : ℕ} {L : List (List Tile)} (hL : ∀ ρ ∈ L, ρ.length = w)
    (v v' : ℕ → Bool) : Rows L v v' ↔ ∃ V H : ℕ → ℕ → Bool, V 0 = v ∧ V L.length = v' ∧
      ∀ r < L.length, H r 0 = false ∧ H r w = false ∧ ∀ c < w,
        Fits (L.flatten.getD (r * w + c) blank) (V r c) (H r (c + 1)) (V (r + 1) c) (H r c) := by
  induction L generalizing v with
  | nil =>
    refine ⟨fun h => ⟨fun _ => v, fun _ _ => false, rfl, h, by simp⟩, ?_⟩
    rintro ⟨V, H, rfl, rfl, -⟩
    rfl
  | cons ρ L ih =>
    obtain ⟨hρ, hL⟩ := List.forall_mem_cons.mp hL
    have h₀ (c : ℕ) (hc : c < w) : (ρ :: L).flatten.getD (0 * w + c) blank = ρ.getD c blank := by
      rw [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by omega)]
    have h₁ (r c : ℕ) : (ρ :: L).flatten.getD ((r + 1) * w + c) blank =
        L.flatten.getD (r * w + c) blank := by
      rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by rw [hρ, Nat.succ_mul]; omega), hρ,
        Nat.succ_mul]
      congr 1
      omega
    constructor
    · rintro ⟨u, ⟨h, h0, hw, hf⟩, hu⟩
      obtain ⟨V, H, rfl, hV, hH⟩ := (ih hL u).mp hu
      refine ⟨fun r => Nat.casesOn r v V, fun r => Nat.casesOn r h H, rfl, hV, fun r hr => ?_⟩
      cases r with
      | zero =>
        refine ⟨h0, hρ ▸ hw, fun c hc => ?_⟩
        rw [h₀ c hc]
        exact hf c (hρ ▸ hc)
      | succ r =>
        obtain ⟨a, b, hc⟩ := hH r (by simpa using hr)
        exact ⟨a, b, fun c hc' => by rw [h₁]; exact hc c hc'⟩
    · rintro ⟨V, H, rfl, hV, hH⟩
      refine ⟨V 1, ⟨H 0, (hH 0 (by simp)).1, hρ ▸ (hH 0 (by simp)).2.1, fun c hc => ?_⟩, ?_⟩
      · rw [← h₀ c (hρ ▸ hc)]
        exact (hH 0 (by simp)).2.2 c (hρ ▸ hc)
      · refine (ih hL _).mpr ⟨fun r => V (r + 1), fun r => H (r + 1), rfl, hV, fun r hr => ?_⟩
        obtain ⟨a, b, hc⟩ := hH (r + 1) (by simpa using hr)
        exact ⟨a, b, fun c hc' => by rw [← h₁]; exact hc c hc'⟩

private theorem feasible_iff {w : ℕ} {L : List (List Tile)} (hL : ∀ ρ ∈ L, ρ.length = w) :
    KPlumberFeasible (L.length, w, L.flatten) ↔
      ∃ v, Rows L (fun _ => false) v ∧ ∀ c < w, v c = false := by
  simp only [rows_iff hL]
  constructor
  · rintro ⟨rot, hrot⟩
    let i : KPlumberInstance := (L.length, w, L.flatten)
    let side (r c : ℕ) (s : Fin 4) := rotatedSide (tileAt i r c) (rot r c) s
    have hr (r c : ℕ) (hr : r + 1 < L.length) (hc : c < w) : side r c 2 = side (r + 1) c 0 :=
      Bool.eq_iff_iff.mpr ⟨fun h => ((hrot r (by simp; omega) c hc).2.2.1 h).2,
        fun h => ((hrot (r + 1) hr c hc).1 h).2⟩
    have hc (r c : ℕ) (hr : r < L.length) (hc : c + 1 < w) : side r c 1 = side r (c + 1) 3 :=
      Bool.eq_iff_iff.mpr ⟨fun h => ((hrot r hr c (by simp; omega)).2.1 h).2,
        fun h => ((hrot r hr (c + 1) hc).2.2.2 h).2⟩
    refine ⟨fun c => false, ⟨fun r c => decide (r < L.length ∧ c < w) && side r c 0,
      fun r c => decide (c < w) && side r c 3, ?_, ?_, fun r hr' => ⟨?_, ?_, fun c hc' => ?_⟩⟩,
      fun _ _ => rfl⟩
    · funext c
      refine Bool.eq_false_iff.mpr fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd ((hrot 0 h.1.1 c h.1.2).1 h.2).1 (lt_irrefl _)
    · simp
    · refine Bool.eq_false_iff.mpr fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd ((hrot r hr' 0 h.1).2.2.2 h.2).1 (lt_irrefl _)
    · simp
    · obtain ⟨-, he, hs, -⟩ := hrot r hr' c hc'
      refine ⟨rot r c, ?_, ?_, ?_, ?_⟩
      · simp only [hr', hc', and_self, decide_true, Bool.true_and]
        rfl
      · by_cases h : c + 1 < w
        · simp only [h, decide_true, Bool.true_and]
          exact hc r c hr' h
        · simp only [h, decide_false, Bool.false_and]
          exact Bool.eq_false_iff.mpr fun h' => h (he h').1
      · by_cases h : r + 1 < L.length
        · simp only [h, hc', and_self, decide_true, Bool.true_and]
          exact hr r c h hc'
        · simp only [h, false_and, decide_false, Bool.false_and]
          exact Bool.eq_false_iff.mpr fun h' => h (hs h').1
      · simp only [hc', decide_true, Bool.true_and]
        rfl
  · rintro ⟨v, ⟨V, H, hV, rfl, h⟩, hv⟩
    have hk (r c : ℕ) : ∃ k, r < L.length → c < w →
        rotatedSide (tileAt (L.length, w, L.flatten) r c) k 0 = V r c ∧
        rotatedSide (tileAt (L.length, w, L.flatten) r c) k 1 = H r (c + 1) ∧
        rotatedSide (tileAt (L.length, w, L.flatten) r c) k 2 = V (r + 1) c ∧
        rotatedSide (tileAt (L.length, w, L.flatten) r c) k 3 = H r c := by
      by_cases hrc : r < L.length ∧ c < w
      · obtain ⟨k, hk⟩ := (h r hrc.1).2.2 c hrc.2
        exact ⟨k, fun _ _ => hk⟩
      · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hrc⟩
    choose rot hrot using hk
    refine ⟨rot, fun r hr c hc => ?_⟩
    change r < L.length at hr
    change c < w at hc
    obtain ⟨h0, h1, h2, h3⟩ := hrot r c hr hc
    rw [h0, h1, h2, h3]
    refine ⟨fun hn => ?_, fun he => ?_, fun hs => ?_, fun hw => ?_⟩
    · obtain _ | r := r
      · simp [hV] at hn
      · exact ⟨by omega, (hrot r c (by omega) hc).2.2.1.trans hn⟩
    · have hne : c + 1 ≠ w := fun h' => by simp [h', (h r hr).2.1] at he
      have hlt : c + 1 < w := by omega
      exact ⟨hlt, (hrot r (c + 1) hr hlt).2.2.2.trans he⟩
    · have hne : r + 1 ≠ L.length := fun h' => by simp [h', hv c hc] at hs
      have hlt : r + 1 < L.length := by omega
      exact ⟨hlt, (hrot (r + 1) c hlt hc).1.trans hs⟩
    · obtain _ | c := c
      · simp [(h r hr).1] at hw
      · exact ⟨by omega, (hrot r c hr (by omega)).2.1.trans hw⟩

/-! ### The board -/

/-- The row with the tile `e` at its two ends and, between them, two tiles `p i` for each
`i < n`. -/
private def strip (n : ℕ) (e : Tile) (p : ℕ → Tile) : List Tile :=
  e :: ((List.range n).flatMap fun i => [p i, p i]) ++ [e]

/-- The row with the tile `e` at its two ends that reads the variable `a`, or no variable when
`n ≤ a`. -/
private def reader (n : ℕ) (e : Tile) (a : ℕ) : List Tile :=
  strip n e fun i => if i = a then line else bend

/-- The first and the last row of the board. -/
private def border (n : ℕ) : List Tile := strip n blank fun _ => stub

/-- A constraint on three variables. -/
private abbrev Constraint := ℕ × ℕ × ℕ

/-- The five rows for one constraint. -/
private def block (n : ℕ) (q : Constraint) : List (List Tile) :=
  [reader n stub q.1, reader n stub q.2.1, reader n stub q.2.2, reader n blank n, reader n blank n]

/-- The rows of the board for the constraints of `C` on `n` variables: ten rows for each constraint,
between two border rows. -/
private def board (n : ℕ) (C : List Constraint) : List (List Tile) :=
  border n :: (C.flatMap fun q => block n q ++ block n q) ++ [border n]

/-- The KPLUMBER instance for the constraints of `C` on `n` variables. -/
private def grid (n : ℕ) (C : List Constraint) : KPlumberInstance :=
  ((board n C).length, 2 * n + 2, (board n C).flatten)

/-- The values `X` make exactly one variable of `q` true, where a second variable `n` or above may
take any value. -/
private def Holds (n : ℕ) (X : ℕ → Bool) (q : Constraint) : Prop :=
  ∃ B : Bool, (q.2.1 < n → B = X q.2.1) ∧ (X q.1).toNat + B.toNat + (X q.2.2).toNat = 1

/-- The three variables of `q` are different and the first and the third are below `n`. -/
private def Proper (n : ℕ) (q : Constraint) : Prop :=
  q.1 < n ∧ q.2.2 < n ∧ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2

/-- The signals above or below a row: `s` in the two end columns and `X i` in the two columns of the
variable `i`. -/
private def signals (n : ℕ) (s : Bool) (X : ℕ → Bool) (c : ℕ) : Bool :=
  if c = 0 ∨ c = 2 * n + 1 then s else X ((c - 1) / 2)

/-- The signals of the variables below a row that reads `a`, when `X` are those above it. -/
private def pass (a : ℕ) (X : ℕ → Bool) (i : ℕ) : Bool := if i = a then X i else !X i

private theorem pairs_get (n : ℕ) (p : ℕ → Tile) (c : ℕ) :
    ((List.range n).flatMap fun i => [p i, p i])[c]? =
      if c < 2 * n then some (p (c / 2)) else none := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : ((List.range n).flatMap fun i => [p i, p i]).length = 2 * n := by
      simp [List.length_flatMap, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases h : c < 2 * n
    · rw [List.getElem?_append_left (by omega), ih, ite_eq_left h, ite_eq_left (by omega)]
    · rw [List.getElem?_append_right (by omega), hl]
      obtain h | h | h : c = 2 * n ∨ c = 2 * n + 1 ∨ 2 * n + 2 ≤ c := by omega
      · subst h
        simp
      · subst h
        simp [show (2 * n + 1) / 2 = n by omega, show 2 * n + 1 < 2 * (n + 1) by omega]
      · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]

private theorem strip_length (n : ℕ) (e : Tile) (p : ℕ → Tile) :
    (strip n e p).length = 2 * n + 2 := by
  simp [strip, List.length_flatMap, Nat.mul_comm]

private theorem strip_get {n c : ℕ} (e : Tile) (p : ℕ → Tile) (hc : c < 2 * n + 2) :
    (strip n e p).getD c blank = if c = 0 ∨ c = 2 * n + 1 then e else p ((c - 1) / 2) := by
  have hl : ((List.range n).flatMap fun i => [p i, p i]).length = 2 * n := by
    simp [List.length_flatMap, Nat.mul_comm]
  rw [strip, List.getD_eq_getElem?_getD]
  obtain _ | c := c
  · simp
  · by_cases h : c < 2 * n
    · rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by omega),
        pairs_get, ite_eq_left h, ite_eq_right (by omega)]
      rfl
    · obtain rfl : c = 2 * n := by omega
      rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by omega), hl]
      simp

/-- A row fits if and only if its two ends and its two tiles for each `i < n` do. -/
private theorem row_strip {n : ℕ} {e : Tile} {p : ℕ → Tile} {v v' : ℕ → Bool} :
    Row (strip n e p) v v' ↔ ∃ h : ℕ → Bool, h 0 = false ∧ h (2 * n + 2) = false ∧
      Fits e (v 0) (h 1) (v' 0) (h 0) ∧
      Fits e (v (2 * n + 1)) (h (2 * n + 2)) (v' (2 * n + 1)) (h (2 * n + 1)) ∧
      ∀ i < n, Fits (p i) (v (2 * i + 1)) (h (2 * i + 2)) (v' (2 * i + 1)) (h (2 * i + 1)) ∧
        Fits (p i) (v (2 * i + 2)) (h (2 * i + 3)) (v' (2 * i + 2)) (h (2 * i + 2)) := by
  unfold Row
  rw [strip_length]
  have h₀ : (strip n e p).getD 0 blank = e := by rw [strip_get e p (by omega)]; simp
  have h₁ : (strip n e p).getD (2 * n + 1) blank = e := by rw [strip_get e p (by omega)]; simp
  have hp (i : ℕ) (hi : i < n) : (strip n e p).getD (2 * i + 1) blank = p i ∧
      (strip n e p).getD (2 * i + 2) blank = p i := by
    rw [strip_get e p (by omega), strip_get e p (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact ⟨congrArg p (by omega), congrArg p (by omega)⟩
  constructor
  · rintro ⟨h, h0, hw, hf⟩
    refine ⟨h, h0, hw, ?_, ?_, fun i hi => ⟨?_, ?_⟩⟩
    · simpa only [h₀] using hf 0 (by omega)
    · simpa only [h₁] using hf (2 * n + 1) (by omega)
    · simpa only [(hp i hi).1] using hf (2 * i + 1) (by omega)
    · simpa only [(hp i hi).2] using hf (2 * i + 2) (by omega)
  · rintro ⟨h, h0, hw, hl, hr, hf⟩
    refine ⟨h, h0, hw, fun c hc => ?_⟩
    obtain rfl | rfl | ⟨i, hi, rfl | rfl⟩ : c = 0 ∨ c = 2 * n + 1 ∨
        ∃ i < n, c = 2 * i + 1 ∨ c = 2 * i + 2 := by
      by_cases h₁ : c = 0
      · exact .inl h₁
      by_cases h₂ : c = 2 * n + 1
      · exact .inr (.inl h₂)
      exact .inr (.inr ⟨(c - 1) / 2, by omega, by omega⟩)
    · rwa [h₀]
    · rwa [h₁]
    · rw [(hp i hi).1]
      exact (hf i hi).1
    · rw [(hp i hi).2]
      exact (hf i hi).2

private theorem signals_left (n : ℕ) (s : Bool) (X : ℕ → Bool) : signals n s X 0 = s := by
  simp [signals]

private theorem signals_right (n : ℕ) (s : Bool) (X : ℕ → Bool) :
    signals n s X (2 * n + 1) = s := by
  simp [signals]

private theorem signals_pair {n i : ℕ} (hi : i < n) (s : Bool) (X : ℕ → Bool) :
    signals n s X (2 * i + 1) = X i ∧ signals n s X (2 * i + 2) = X i := by
  rw [signals, signals, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨congrArg X (by omega), congrArg X (by omega)⟩

private theorem row_reader {n a : ℕ} {e : Tile} {s s' y : Bool} {X : ℕ → Bool}
    (he : Fits e s y s' false) (he' : Fits e s false s' y) (ha : a < n → y = !X a) :
    Row (reader n e a) (signals n s X) (signals n s' (pass a X)) := by
  let h (c : ℕ) : Bool := if c % 2 = 1 then y else if c = 0 ∨ c = 2 * n + 2 then false else
    if c = 2 * a + 2 then y else !y
  have hodd (i : ℕ) : h (2 * i + 1) = y := by simp [h, Nat.add_mod]
  have heven {i : ℕ} (hi : i < n) : h (2 * i + 2) = if i = a then y else !y := by
    simp only [h, show ¬(2 * i + 2) % 2 = 1 by omega, show ¬(2 * i + 2 = 0 ∨ 2 * i + 2 = 2 * n + 2)
      by omega, show (2 * i + 2 = 2 * a + 2) = (i = a) by simp, ite_false]
  refine row_strip.mpr ⟨h, by simp [h], by simp [h], ?_, ?_, fun i hi => ?_⟩
  · rw [signals_left, signals_left]
    simpa [h] using he
  · rw [signals_right, signals_right, hodd]
    simpa [h] using he'
  · rw [(signals_pair hi _ _).1, (signals_pair hi _ _).1, (signals_pair hi _ _).2,
      (signals_pair hi _ _).2, hodd, heven hi, show 2 * i + 3 = 2 * (i + 1) + 1 by omega, hodd]
    by_cases hia : i = a
    · subst hia
      simp only [ite_true, fits_line, pass, and_self]
      exact ⟨trivial, trivial, ha hi⟩
    · simp [hia, fits_bend, pass]

private theorem of_row_reader {n a : ℕ} {e : Tile} {v v' : ℕ → Bool}
    (h : Row (reader n e a) v v') :
    ∃ y, Fits e (v 0) y (v' 0) false ∧ (a < n → y = !v (2 * a + 1)) ∧
      ∀ i < n, v' (2 * i + 1) = pass a (fun i => v (2 * i + 1)) i := by
  obtain ⟨h, h0, -, hl, -, hp⟩ := row_strip.mp h
  have hw (i : ℕ) (hi : i ≤ n) (ha : i ≤ a) : h (2 * i + 1) = h 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨h₁, h₂⟩ := hp i (by omega)
      rw [ite_eq_right (by omega), fits_bend] at h₁ h₂
      rw [← ih (by omega) (by omega), show 2 * (i + 1) + 1 = 2 * i + 3 by omega, h₂.2, h₁.2,
        Bool.not_not]
  refine ⟨h 1, h0 ▸ hl, fun ha => ?_, fun i hi => ?_⟩
  · have h₁ := (hp a ha).1
    rw [ite_eq_left rfl, fits_line] at h₁
    rw [← hw a ha.le le_rfl, h₁.2.2]
  · have h₁ := (hp i hi).1
    unfold pass
    split_ifs at h₁ ⊢
    · exact ((fits_line _ _ _ _).mp h₁).1
    · exact ((fits_bend _ _ _ _).mp h₁).1

private theorem row_border (n : ℕ) (X : ℕ → Bool) :
    Row (border n) (fun _ => false) (signals n false X) ∧
      Row (border n) (signals n false X) (fun _ => false) := by
  let h (c : ℕ) : Bool := if c % 2 = 1 ∨ c = 0 ∨ c = 2 * n + 2 then false else !X (c / 2 - 1)
  have hodd (i : ℕ) : h (2 * i + 1) = false := by simp [h, Nat.add_mod]
  have heven {i : ℕ} (hi : i < n) : h (2 * i + 2) = !X i := by
    simp only [h, show ¬((2 * i + 2) % 2 = 1 ∨ 2 * i + 2 = 0 ∨ 2 * i + 2 = 2 * n + 2) by omega,
      ite_false]
    rw [show (2 * i + 2) / 2 - 1 = i by omega]
  have h0 : h 0 = false := by simp [h]
  have hw : h (2 * n + 2) = false := by simp [h]
  have hb : Fits blank false false false false := by decide
  constructor <;> refine row_strip.mpr ⟨h, h0, hw, ?_, ?_, fun i hi => ?_⟩
  all_goals first
    | rw [signals_left, h0, show h 1 = false from hodd 0]; exact hb
    | rw [signals_right, hw, hodd]; exact hb
    | rw [(signals_pair hi _ _).1, (signals_pair hi _ _).2, hodd, heven hi,
        show 2 * i + 3 = 2 * (i + 1) + 1 by omega, hodd]
      cases X i <;> decide

/-! ### Constraints -/

/-- The signals of the variables below the five rows of `q`, when `X` are those above them. -/
private def after (n : ℕ) (q : Constraint) (X : ℕ → Bool) : ℕ → Bool :=
  pass n (pass n (pass q.2.2 (pass q.2.1 (pass q.1 X))))

private theorem after_congr {n : ℕ} {q : Constraint} {X Y : ℕ → Bool} {i : ℕ} (h : X i = Y i) :
    after n q X i = after n q Y i := by
  simp only [after, pass, h]

private theorem after_after (n : ℕ) (q : Constraint) (X : ℕ → Bool) :
    after n q (after n q X) = X := by
  funext i
  simp only [after, pass]
  split_ifs <;> simp

private theorem Holds.congr {n : ℕ} {q : Constraint} {X Y : ℕ → Bool} (hq : Proper n q)
    (h : Holds n X q) (hXY : ∀ i < n, i = q.1 ∨ i = q.2.1 ∨ i = q.2.2 → Y i = X i) :
    Holds n Y q := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, fun hb => (hB hb).trans (hXY _ hb (.inr (.inl rfl))).symm, ?_⟩
  rwa [hXY _ hq.1 (.inl rfl), hXY _ hq.2.1 (.inr (.inr rfl))]

private theorem holds_after {n : ℕ} {q : Constraint} {X : ℕ → Bool} (hq : Proper n q)
    (h : Holds n X q) : Holds n (after n q X) q := by
  obtain ⟨ha, hc, hab, hac, hbc⟩ := hq
  refine h.congr ⟨ha, hc, hab, hac, hbc⟩ fun i hi hiq => ?_
  rcases hiq with rfl | rfl | rfl
  · simp [after, pass, hab, hac, hi.ne]
  · simp [after, pass, hab.symm, hbc, hi.ne]
  · simp [after, pass, hac.symm, hbc.symm, hi.ne]

private theorem rows_block {n : ℕ} {q : Constraint} {X : ℕ → Bool} (hq : Proper n q)
    (h : Holds n X q) : Rows (block n q) (signals n false X) (signals n false (after n q X)) := by
  obtain ⟨ha, hc, hab, hac, hbc⟩ := hq
  obtain ⟨B, hB, h⟩ := h
  have hb : Fits blank false false false false := by decide
  refine ⟨_, row_reader (s' := X q.1) (y := !X q.1) ?_ ?_ fun _ => rfl,
    _, row_reader (s' := X q.2.2) (y := B) ?_ ?_ fun hb => ?_,
    _, row_reader (s' := false) (y := !X q.2.2) ?_ ?_ fun _ => ?_,
    _, row_reader hb hb fun h => absurd h (lt_irrefl n),
    _, row_reader hb hb fun h => absurd h (lt_irrefl n), rfl⟩
  · cases X q.1 <;> decide
  · cases X q.1 <;> decide
  · rw [fits_stub]
    simpa using h
  · rw [fits_stub]
    simp only [Bool.toNat_false]
    omega
  · simp [pass, hab.symm, hB hb]
  · cases X q.2.2 <;> decide
  · cases X q.2.2 <;> decide
  · simp [pass, hac.symm, hbc.symm]

private theorem holds_of_block {n : ℕ} {q : Constraint} {v v' : ℕ → Bool} (hq : Proper n q)
    (h : Rows (block n q) v v') (hv : v 0 = false) :
    v' 0 = false ∧ Holds n (fun i => v (2 * i + 1)) q ∧
      ∀ i < n, v' (2 * i + 1) = after n q (fun i => v (2 * i + 1)) i := by
  obtain ⟨ha, hc, hab, hac, hbc⟩ := hq
  obtain ⟨u₁, h₁, u₂, h₂, u₃, h₃, u₄, h₄, u₅, h₅, rfl⟩ := h
  obtain ⟨y₁, f₁, g₁, e₁⟩ := of_row_reader h₁
  obtain ⟨y₂, f₂, g₂, e₂⟩ := of_row_reader h₂
  obtain ⟨y₃, f₃, g₃, e₃⟩ := of_row_reader h₃
  obtain ⟨y₄, f₄, -, e₄⟩ := of_row_reader h₄
  obtain ⟨y₅, f₅, -, e₅⟩ := of_row_reader h₅
  refine ⟨(fits_blank _ _ _ _ f₅).2.2.1, ⟨y₂, fun hb => ?_, ?_⟩, fun i hi => ?_⟩
  · rw [g₂ hb, e₁ _ hb]
    simp [pass, hab.symm]
  · have g₃' : y₃ = !v (2 * q.2.2 + 1) := by
      rw [g₃ hc, e₂ _ hc]
      simp [pass, hbc.symm, e₁ _ hc, hac.symm]
    rw [fits_stub] at f₁ f₂ f₃
    rw [hv, g₁ ha] at f₁
    rw [(fits_blank _ _ _ _ f₄).1, g₃'] at f₃
    dsimp only
    generalize v (2 * q.1 + 1) = a at *
    generalize v (2 * q.2.2 + 1) = c at *
    generalize u₁ 0 = s at *
    generalize u₂ 0 = t at *
    clear * - f₁ f₂ f₃
    revert a c s t y₂
    decide
  · rw [e₅ i hi]
    simp only [after, pass, e₁ i hi, e₂ i hi, e₃ i hi, e₄ i hi]

private theorem board_width {n : ℕ} {C : List Constraint} :
    ∀ ρ ∈ board n C, ρ.length = 2 * n + 2 := by
  intro ρ hρ
  simp only [board, block, border, reader, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.not_mem_nil, or_false] at hρ
  obtain (rfl | ⟨q, -, h⟩) | rfl := hρ
  · exact strip_length ..
  · obtain (h | h | h | h | h) | h | h | h | h | h := h <;> rw [h, strip_length]
  · exact strip_length ..

private theorem rows_of_holds {n : ℕ} {C : List Constraint} {X : ℕ → Bool}
    (hC : ∀ q ∈ C, Proper n q) (hX : ∀ q ∈ C, Holds n X q) :
    Rows (C.flatMap fun q => block n q ++ block n q) (signals n false X) (signals n false X) := by
  induction C with
  | nil => rfl
  | cons q C ih =>
    obtain ⟨hq, hC⟩ := List.forall_mem_cons.mp hC
    obtain ⟨hXq, hX⟩ := List.forall_mem_cons.mp hX
    have h := rows_block hq (holds_after hq hXq)
    rw [after_after] at h
    simp only [List.flatMap_cons, rows_append]
    exact ⟨_, ⟨_, rows_block hq hXq, h⟩, ih hC hX⟩

private theorem holds_of_rows {n : ℕ} {C : List Constraint} {v v' : ℕ → Bool}
    (hC : ∀ q ∈ C, Proper n q) (h : Rows (C.flatMap fun q => block n q ++ block n q) v v')
    (hv : v 0 = false) :
    ∀ q ∈ C, Holds n (fun i => v (2 * i + 1)) q := by
  induction C generalizing v with
  | nil => simp
  | cons q C ih =>
    obtain ⟨hq, hC⟩ := List.forall_mem_cons.mp hC
    simp only [List.flatMap_cons, rows_append] at h
    obtain ⟨u, ⟨w, h₁, h₂⟩, h₃⟩ := h
    obtain ⟨hw, hok, e₁⟩ := holds_of_block hq h₁ hv
    obtain ⟨hu, -, e₂⟩ := holds_of_block hq h₂ hw
    refine List.forall_mem_cons.mpr ⟨hok, fun q' hq' => (ih hC h₃ hu q' hq').congr (hC q' hq')
      fun i hi _ => ?_⟩
    rw [e₂ i hi, after_congr (e₁ i hi), after_after]

private theorem feasible_grid {n : ℕ} {C : List Constraint} (hC : ∀ q ∈ C, Proper n q) :
    KPlumberFeasible (grid n C) ↔ ∃ X, ∀ q ∈ C, Holds n X q := by
  rw [grid, feasible_iff board_width]
  constructor
  · rintro ⟨v, ⟨u, h, h'⟩, -⟩
    obtain ⟨w, hw, -⟩ := (rows_append _ _ _ _).mp h'
    obtain ⟨_, -, -, hl, -⟩ := row_strip.mp h
    exact ⟨_, holds_of_rows hC hw (fits_blank _ _ _ _ hl).2.2.1⟩
  · rintro ⟨X, hX⟩
    exact ⟨_, ⟨_, (row_border n X).1, (rows_append _ _ _ _).mpr
      ⟨_, rows_of_holds hC hX, _, (row_border n X).2, rfl⟩⟩, fun _ _ => rfl⟩

private theorem wellFormed_grid (n : ℕ) (C : List Constraint) : WellFormed (grid n C) := by
  refine ⟨by simp [grid, board], by simp [grid], ?_⟩
  simp only [grid, List.length_flatten]
  rw [List.map_congr_left board_width, List.map_const', List.sum_replicate, smul_eq_mul]

/-! ### Three-coloring -/

/-- The constraints for proper colorings of the ends of the edges in `E` with three colors: the
variable `3 * v + k` says that the vertex `v` has the color `k`. -/
private def constraints (n : ℕ) (E : List (ℕ × ℕ)) : List Constraint :=
  E.flatMap fun e => [(3 * e.1, 3 * e.1 + 1, 3 * e.1 + 2), (3 * e.2, 3 * e.2 + 1, 3 * e.2 + 2),
    (3 * e.1, n, 3 * e.2), (3 * e.1 + 1, n, 3 * e.2 + 1), (3 * e.1 + 2, n, 3 * e.2 + 2)]

private theorem exists_holds_iff {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, 3 * e.1 + 2 < n ∧ 3 * e.2 + 2 < n) :
    (∃ X, ∀ q ∈ constraints n E, Holds n X q) ↔ ∃ f, ColProper f E := by
  simp only [constraints, List.forall_mem_flatMap, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  constructor
  · rintro ⟨X, hX⟩
    let f (v : ℕ) : Fin 3 := if X (3 * v) then 0 else if X (3 * v + 1) then 1 else 2
    refine ⟨f, fun e he h => ?_⟩
    obtain ⟨⟨B₁, b₁, h₁⟩, ⟨B₂, b₂, h₂⟩, ⟨B₃, -, h₃⟩, ⟨B₄, -, h₄⟩, B₅, -, h₅⟩ := hX e he
    obtain ⟨hu, hv⟩ := hE e he
    rw [b₁ (by simp only; omega)] at h₁
    rw [b₂ (by simp only; omega)] at h₂
    simp only [f] at h h₁ h₂ h₃ h₄ h₅
    generalize X (3 * e.1) = a₀, X (3 * e.1 + 1) = a₁, X (3 * e.1 + 2) = a₂,
      X (3 * e.2) = c₀, X (3 * e.2 + 1) = c₁, X (3 * e.2 + 2) = c₂ at *
    clear * - h h₁ h₂ h₃ h₄ h₅
    revert a₀ a₁ a₂ c₀ c₁ c₂ B₃ B₄ B₅
    decide
  · rintro ⟨f, hf⟩
    let X (i : ℕ) : Bool := decide ((f (i / 3) : ℕ) = i % 3)
    have hX (v k : ℕ) (hk : k < 3) : X (3 * v + k) = decide ((f v : ℕ) = k) := by
      simp only [X, show (3 * v + k) / 3 = v by omega, show (3 * v + k) % 3 = k by omega]
    have h₀ (v : ℕ) : X (3 * v) = decide ((f v : ℕ) = 0) := hX v 0 (by omega)
    refine ⟨X, fun e he => ?_⟩
    have hne := hf e he
    refine ⟨⟨_, fun _ => rfl, ?_⟩, ⟨_, fun _ => rfl, ?_⟩,
      ⟨decide (f e.1 ≠ 0 ∧ f e.2 ≠ 0), fun h => absurd h (lt_irrefl n), ?_⟩,
      ⟨decide (f e.1 ≠ 1 ∧ f e.2 ≠ 1), fun h => absurd h (lt_irrefl n), ?_⟩,
      ⟨decide (f e.1 ≠ 2 ∧ f e.2 ≠ 2), fun h => absurd h (lt_irrefl n), ?_⟩⟩
    all_goals
      simp only [h₀, hX _ 1 (by omega), hX _ 2 (by omega)]
      generalize f e.1 = a, f e.2 = c at *
      clear * - hne
      revert a c
      decide

/-! ### Writing the board in polynomial time -/

section Poly

variable {β : Type} [BitstringEncoding β]

private theorem polyStrip {n : β → ℕ} {e : β → Tile} {p : β → ℕ → Tile}
    (hn : PolyRaw fun b => List.range (n b)) (he : PolyRaw e)
    (hp : PolyRaw fun q : β × ℕ => p q.1 q.2) : PolyRaw fun b => strip (n b) (e b) (p b) :=
  (he.cons (PolyRaw.listFlatMap (f := fun b i => [p b i, p b i]) hn (hp.cons hp.singleton))).append
    he.singleton

private theorem polyReader {n a : β → ℕ} (hn : PolyRaw fun b => List.range (n b)) (ha : PolyRaw a)
    (e : Tile) : PolyRaw fun b => reader (n b) e (a b) := by
  refine polyStrip (p := fun b i => if i = a b then line else bend) hn (PolyRaw.const e) ?_
  exact (((PolyRaw.snd.pair (PolyRaw.fst.comp ha)).comp PolyRaw.natEq).ite (PolyRaw.const line)
    (PolyRaw.const bend)).congr fun _ => by simp only [decide_eq_true_eq]

private theorem polyBlock {n : β → ℕ} {q : β → Constraint} (hr : PolyRaw fun b => List.range (n b))
    (hn : PolyRaw n) (hq : PolyRaw q) : PolyRaw fun b => block (n b) (q b) :=
  (polyReader hr (hq.comp PolyRaw.fst) stub).cons <|
    (polyReader hr (hq.comp (PolyRaw.snd.comp PolyRaw.fst)) stub).cons <|
      (polyReader hr (hq.comp (PolyRaw.snd.comp PolyRaw.snd)) stub).cons <|
        (polyReader hr hn blank).cons (polyReader hr hn blank).singleton

private theorem polyBoard {n : β → ℕ} {C : β → List Constraint}
    (hr : PolyRaw fun b => List.range (n b)) (hn : PolyRaw n) (hC : PolyRaw C) :
    PolyRaw fun b => board (n b) (C b) := by
  have hborder : PolyRaw fun b => border (n b) :=
    polyStrip (p := fun _ _ => stub) hr (PolyRaw.const blank) (PolyRaw.const stub)
  have hq := polyBlock (β := β × Constraint) (PolyRaw.fst.comp hr) (PolyRaw.fst.comp hn) PolyRaw.snd
  exact (hborder.cons (PolyRaw.listFlatMap (f := fun b q => block (n b) q ++ block (n b) q) hC
    (hq.append hq))).append hborder.singleton

private theorem polyConstraints {n : β → ℕ} {E : β → List (ℕ × ℕ)} (hn : PolyRaw n)
    (hE : PolyRaw E) : PolyRaw fun b => constraints (n b) (E b) := by
  have hn' : PolyRaw fun p : β × (ℕ × ℕ) => n p.1 := PolyRaw.fst.comp hn
  have hu : PolyRaw fun p : β × (ℕ × ℕ) => 3 * p.2.1 :=
    (PolyRaw.const 3).natMul (PolyRaw.snd.comp PolyRaw.fst)
  have hv : PolyRaw fun p : β × (ℕ × ℕ) => 3 * p.2.2 :=
    (PolyRaw.const 3).natMul (PolyRaw.snd.comp PolyRaw.snd)
  have add {g : β × (ℕ × ℕ) → ℕ} (hg : PolyRaw g) (k : ℕ) : PolyRaw fun p => g p + k :=
    hg.natAdd (PolyRaw.const k)
  exact PolyRaw.listFlatMap (f := fun b e => _) hE <|
    (hu.pair ((add hu 1).pair (add hu 2))).cons <| (hv.pair ((add hv 1).pair (add hv 2))).cons <|
      (hu.pair (hn'.pair hv)).cons <| ((add hu 1).pair (hn'.pair (add hv 1))).cons
        ((add hu 2).pair (hn'.pair (add hv 2))).singleton

end Poly

/-- The KPLUMBER instance for a coloring instance, on nine variables for each bit of a bit string
that encodes the graph in unary. -/
private def reduction (p : List Bool × GraphColoring.GraphColoringInstance) : KPlumberInstance :=
  grid (9 * p.1.length) (constraints (9 * p.1.length) p.2.2.1)

private theorem polyReduction : PolyRaw reduction := by
  have hn : PolyRaw fun p : List Bool × GraphColoring.GraphColoringInstance => 9 * p.1.length :=
    (PolyRaw.const 9).natMul (PolyRaw.fst.comp PolyRaw.length)
  have hr := hn.range (Polynomial.C 9 * Polynomial.X) fun p => by
    have := length_le_encode_list p.1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, encode_prod,
      List.length_append, length_delimit]
    omega
  have hb := polyBoard hr hn (polyConstraints hn
    (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))
  exact (hb.comp PolyRaw.length).pair
    ((((PolyRaw.const 2).natMul hn).natAdd (PolyRaw.const 2)).pair (hb.comp PolyRaw.flatten))

open GraphColoring.Hardness GraphColoring.Transducer

private theorem proper_constraints {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, 3 * e.1 + 2 < n ∧ 3 * e.2 + 2 < n ∧ e.1 ≠ e.2) :
    ∀ q ∈ constraints n E, Proper n q := by
  simp only [constraints, List.forall_mem_flatMap, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, Proper]
  intro e he
  have := hE e he
  omega

private theorem correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = kPlumberDec (bitEncode (reduction (encodeE n es, target n es))) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hsize : 3 * (n + 3 * es.length) ≤ 9 * (encodeE n es).length := by
    have h := (es.map fun e => e.1 + (e.2 + (0 + 1) + 1)).length_le_sum_of_one_le
      (by simp only [List.mem_map]; omega)
    simp only [encodeE, List.length_append, List.length_replicate, List.length_cons,
      List.length_flatMap, List.length_nil, List.length_map] at h ⊢
    omega
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => by
      obtain ⟨-, hu, hv, hne, -⟩ := (gad_good n es n le_rfl hb').2 e he
      exact ⟨hu, hv, hne⟩
  have hE : ∀ e ∈ gad n es, 3 * e.1 + 2 < 9 * (encodeE n es).length ∧
      3 * e.2 + 2 < 9 * (encodeE n es).length ∧ e.1 ≠ e.2 := fun e he => by
    have := hg e he
    omega
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hg]
  simp only [kPlumberDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ((and_iff_right (wellFormed_grid _ _)).trans ((feasible_grid (proper_constraints hE)).trans
    (exists_holds_iff fun e he => ⟨(hE e he).1, (hE e he).2.1⟩))).symm

/-- **SAT reduces to KPLUMBER.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Král', Majerech, Sgall, Tichý and Woeginger (2004). -/
public theorem satDec_polyManyOneRed_kPlumber :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kPlumberDec := by
  obtain ⟨write, hw, hwrites⟩ := polyReduction
  let pack := fun x => delimit (bitEncode x) ++ convF x
  have hpack : IsPolyTime pack := StreamScan.polyAppend
    (Complexity.KeyTheorems.PHCollapse.polyEncode.comp StreamScan.polyDelimit) isPolyTime_convF
  refine ⟨fun x => write (pack (reduceCol x)), (isPolyTime_reduceCol.comp hpack).comp hw, ?_⟩
  intro x
  obtain ⟨n, es, heq, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol]
  dsimp only [pack]
  rw [heq, convF_encodeE, ← encode_pair, hwrites]
  exact correct hb

end MetaMathlibExt.Complexity.NPComplete.KPlumber
