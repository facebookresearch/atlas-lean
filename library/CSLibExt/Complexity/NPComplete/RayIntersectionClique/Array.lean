/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Seams
import Mathlib.Tactic.Choose

/-!
# Saturation of the array of five-position sites

For now select whole sites: an edge between two positions prohibits selecting both sites.
Each tile contributes at most 229 internal choices and one additional relay choice. At full
score the selected terminals encode consistent signals, and conversely a consistent array
selects exactly 230 sites in each block.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book

open Grid

/-- The number of positions selected by `f` among the first `n`. -/
def score (n : ℕ) (f : ℕ → Bool) := (List.range n).countP f

/-- Read `f` starting at index `w * b`, with the first `w` indices representing block `b`. -/
def part (w b : ℕ) (f : ℕ → Bool) := fun x => f (w * b + x)

/-- Splitting a score into a prefix and a suffix. -/
theorem score_add (a b : ℕ) (f : ℕ → Bool) :
    score (a + b) f = score a f + score b (fun i => f (a + i)) := by
  rw [score, List.range_add, List.countP_append, List.countP_map]
  rfl

/-- If each of `t` blocks of width `w` has score at most `k`, the total is at most `k * t`. It
reaches this bound exactly when every block reaches `k`. -/
theorem saturated {w t k : ℕ} {f : ℕ → Bool}
    (h : ∀ b < t, score w (part w b f) ≤ k) :
    score (w * t) f ≤ k * t ∧
      (k * t ≤ score (w * t) f ↔ ∀ b < t, k ≤ score w (part w b f)) := by
  induction t with
  | zero => simp [score]
  | succ t ih =>
    obtain ⟨hb, he⟩ := ih (fun b h' => h b (by omega))
    have ht := h t (by omega)
    rw [Nat.mul_succ, score_add, Nat.mul_succ]
    change score (w * t) f + score w (part w t f) ≤ _ ∧
      (_ ≤ score (w * t) f + score w (part w t f) ↔ _)
    refine ⟨by omega, fun hs b h' => ?_, fun hs => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h') with h' | rfl
      · exact he.mp (by omega) _ h'
      · omega
    · exact Nat.add_le_add (he.mpr fun b h' => hs _ (by omega)) (hs _ (by omega))

/-- Independence on sites, ignoring the particular split positions used by edges. -/
def Whole (es : List Edge) (f : ℕ → Bool) :=
  ∀ e ∈ es, f (e.x / 5) = true → f (e.y / 5) = false

private theorem whole_append (es fs : List Edge) (f : ℕ → Bool) :
    Whole (es ++ fs) f ↔ Whole es f ∧ Whole fs f := by
  simp only [Whole, List.forall_mem_append]

private theorem whole_inside (o : Bool) (m : Mode) (f : ℕ → Bool) :
    (Whole (inside o false m) f ∧ Whole (inside o true m) f) ↔ Free o m f := by
  have h (p : Bool) : Whole (inside o p m) f ↔
      ∀ e ∈ active o p m, f e.1 = true → f e.2.1 = false := by
    have hr := congrArg (fun es => Safe es f) (project o p m)
    simpa only [Safe, Whole, List.forall_mem_map] using iff_of_eq hr
  rw [h, h, Free]
  exact ⟨fun ⟨a, b⟩ p => by cases p <;> assumption, fun a => ⟨a false, a true⟩⟩

private def Match (f : ℕ → Bool) (x : ℕ) (g : ℕ → Bool) (y : ℕ) :=
  (f x = true → g (y + 1) = false) ∧ (f (x + 1) = true → g y = false)

private theorem tie_match (p : Bool) (x y : ℕ) (f : ℕ → Bool) :
    Whole (tie p x y) f ↔ Match f (x / 5) f (y / 5) := by
  simp [Whole, tie, Match, Nat.add_div_right]

private theorem tile_iff (o : Bool) (m : Mode) (f : ℕ → Bool) :
    Whole (tileEdges o m) f ↔
      Free o m f ∧ Match f 6 f 469 ∧ (f 469 = true → f 470 = false) := by
  rw [tileEdges, whole_append, whole_append, whole_inside]
  simp [Whole, relay, Match, and_assoc]

private theorem whole_shift (b : ℕ) (es : List Edge) (f : ℕ → Bool) :
    Whole (es.map (shift b)) f ↔ Whole es (part 471 b f) := by
  have h (x : ℕ) : (2355 * b + x) / 5 = 471 * b + x / 5 := by omega
  simp [Whole, shift, h, part]

private def Faces (o : Bool) (f : ℕ → Bool) (w v e : Bool) :=
  Tap f 0 (if o then e else w) ∧ Tap f 2 v ∧ Tap f 4 (if o then w else e) ∧ Tap f 469 v

private def Has (o : Bool) (f : ℕ → Bool) (w v e : Bool) :=
  f (if o then e.toNat else w.toNat) = true ∧ f (2 + v.toNat) = true ∧
    f (4 + if o then w.toNat else e.toNat) = true ∧ f (469 + v.toNat) = true

private theorem from_tile {o : Bool} {m : Mode} {f : ℕ → Bool} (h : Whole (tileEdges o m) f) :
    score 471 f ≤ 230 ∧ (230 ≤ score 471 f → ∃ w v,
      Has o f w v (east m w v) ∧ (m.left → w = false) ∧ (m.right → east m w v = true)) := by
  obtain ⟨hf, hr, hp⟩ := (tile_iff o m f).mp h
  obtain ⟨hb, he⟩ := free_bound hf
  have hc : score 471 f = (List.range 469).countP f +
      ((f 469).toNat + (f 470).toNat) := by
    rw [show 471 = 469 + 2 by rfl, score_add]
    change _ + ([0, 1] : List ℕ).countP (fun i => f (469 + i)) = _
    simp [List.countP_cons, score, Bool.toNat, Nat.add_comm]
  have hs : (f 469).toNat + (f 470).toNat ≤ 1 := by
    cases h₁ : f 469 <;> cases h₂ : f 470 <;> simp_all only [Bool.toNat] <;> grind
  refine ⟨by omega, fun ht => ?_⟩
  obtain ⟨w, v, g, ⟨hw, hv, hz, ht'⟩, hg, hl, hu⟩ := he (by omega)
  have get {i b} (hi : i < 7) (h : Tap g i b) : f (i + b.toNat) = true := by
    apply hg _ (by cases b <;> simp <;> omega)
    cases b <;> simp [Tap] at h ⊢ <;> tauto
  have chosen := get (by decide) ht'
  have hr' : f (469 + v.toNat) = true := by
    have full : (f 469).toNat + (f 470).toNat = 1 := by omega
    cases v <;> simp [Match] at chosen hr ⊢ <;>
      cases h₁ : f 469 <;> cases h₂ : f 470 <;> simp [h₁, h₂] at full hr <;> grind
  refine ⟨w, v, ⟨?_, get (by decide) hv, ?_, hr'⟩, hl, hu⟩
  · simpa [apply_ite Bool.toNat] using get (by decide) hw
  · simpa [apply_ite Bool.toNat] using get (by decide) hz

private theorem to_tile (o : Bool) (m : Mode) (w v : Bool)
    (hl : m.left → w = false) (hu : m.right → east m w v = true) :
    ∃ f, Whole (tileEdges o m) f ∧ 230 ≤ score 471 f ∧ Faces o f w v (east m w v) := by
  obtain ⟨g, hg, hs, hw, hv, hz, ht⟩ := free_exists o m w v hl hu
  let f := fun i => if i < 469 then g i else if i = 469 then !v else v
  refine ⟨f, (tile_iff o m f).mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p e he
    have h : e ∈ localPage o p := by
      cases p
      · exact (List.mem_filter.mp (List.mem_filter.mp he).1).1
      · exact he
    have hb := (valid_localPage o p).1 e h
    simpa [f, hb.2.2.1, show e.1 < 469 by omega] using hg p e he
  · cases v <;> simp [Match, f, Tap] at ht ⊢ <;> grind
  · cases v <;> simp [f]
  · rw [show 471 = 469 + 2 by rfl, score_add]
    have he : score 469 f = 229 := by
      rw [score, ← hs]
      exact List.countP_congr fun i hi => by simp [f, List.mem_range.mp hi]
    rw [he]
    change 230 ≤ 229 + ([0, 1] : List ℕ).countP (fun i => f (469 + i))
    cases v <;> simp [f]
  · simpa [Faces, Tap, f] using And.intro hw (And.intro hv hz)

private def region (n : ℕ) (f : ℕ → Bool) (i j : ℕ) := part 471 (block n i j) f

private theorem up_to_symm {f g : ℕ → Bool} {x y : ℕ} : Match f x g y ↔ Match g y f x := by
  unfold Match
  grind

private theorem horizontal {n i j : ℕ} (hj : j + 1 < n) (f : ℕ → Bool) :
    Whole (across (firstBlock n i j)) f ↔
    Match (region n f i j) (if backward i then 0 else 4)
      (region n f i (j + 1)) (if backward i then 4 else 0) := by
  obtain ⟨ha, hb⟩ := neighbors i hj
  rw [across, tie_match]
  have hx (a : ℕ) : (2355 * a + 24) / 5 = 471 * a + 4 := by omega
  have hy (a : ℕ) : (2355 * a + 4) / 5 = 471 * a := by omega
  rw [hx, hy]
  cases h : backward i
  · simp [region, Match, part, ha, hb, h, Nat.add_assoc]
  · rw [up_to_symm]
    simp [region, Match, part, ha, hb, h, Nat.add_assoc]

private theorem vertical (n i j : ℕ) (f : ℕ → Bool) :
    Whole (down n i j) f ↔
    Match (region n f i j) (if backward i then 469 else 2)
      (region n f (i + 1) j) (if backward i then 469 else 2) := by
  have hx (a : ℕ) : (2355 * a + 2345) / 5 = 471 * a + 469 := by omega
  have hy (a : ℕ) : (2355 * a + 14) / 5 = 471 * a + 2 := by omega
  cases h : backward i <;>
    simp [down, h, tie_match, hx, hy, region, part, Match, Nat.add_assoc]

private theorem whole_board (m n : ℕ) (bits : List Bool) (f : ℕ → Bool) :
    Whole (board m n bits) f ↔ ∀ i < m, ∀ j < n,
      Whole (tileEdges (backward i) (mode n bits i j)) (region n f i j) ∧
      (j + 1 < n → Match (region n f i j) (if backward i then 0 else 4)
        (region n f i (j + 1)) (if backward i then 4 else 0)) ∧
      (i + 1 < m → Match (region n f i j) (if backward i then 469 else 2)
        (region n f (i + 1) j) (if backward i then 469 else 2)) := by
  have flat (k : ℕ) (g : ℕ → List Edge) :
      Whole ((List.range k).flatMap g) f ↔ ∀ a < k, Whole (g a) f := by
    simp only [Whole, List.mem_flatMap, List.mem_range, forall_exists_index, and_imp]
    exact ⟨fun h a ha e he => h e a ha he, fun h e a ha => h a ha e⟩
  simp only [board, flat]
  apply forall_congr'; intro i; apply forall_congr'; intro hi
  apply forall_congr'; intro j; apply forall_congr'; intro hj
  rw [cell, whole_append, whole_append, whole_shift, and_assoc]
  have none : Whole [] f := by simp [Whole]
  by_cases h₁ : j + 1 < n
  · rw [ite_eq_left h₁, horizontal h₁]
    by_cases h₂ : i + 1 < m <;> simp [region, h₁, h₂, vertical, none]
  · by_cases h₂ : i + 1 < m <;> simp [region, h₁, h₂, vertical, none]

private theorem agree {x y : ℕ} {f g : ℕ → Bool} {b c : Bool}
    (h : Match f x g y) (hf : f (x + b.toNat) = true) (hg : g (y + c.toNat) = true) :
    b = c := by
  cases b <;> cases c <;> simp [Match] at * <;> grind

private theorem match_of {x y : ℕ} {f g : ℕ → Bool} {b : Bool}
    (hf : Tap f x b) (hg : Tap g y b) : Match f x g y := by
  cases b <;> simp [Tap, Match] at * <;> grind

private theorem has_out {o : Bool} {f} {w v e} (h : Has o f w v e) :
    f ((if o then 0 else 4) + e.toNat) = true := by
  cases o <;> simp [Has] at h ⊢ <;> tauto

private theorem has_in {o : Bool} {f} {w v e} (h : Has o f w v e) :
    f ((if o then 4 else 0) + w.toNat) = true := by
  cases o <;> simp [Has] at h ⊢ <;> tauto

private theorem has_vert {o : Bool} {f} {w v e} (h : Has o f w v e) (p : Bool) :
    f ((if p then 469 else 2) + v.toNat) = true := by
  cases p
  · exact h.2.1
  · exact h.2.2.2

private theorem face_out {o : Bool} {f} {w v e} (h : Faces o f w v e) :
    Tap f (if o then 0 else 4) e := by
  cases o <;> simp [Faces] at h ⊢ <;> tauto

private theorem face_in {o : Bool} {f} {w v e} (h : Faces o f w v e) :
    Tap f (if o then 4 else 0) w := by
  cases o <;> simp [Faces] at h ⊢ <;> tauto

private theorem face_vert {o : Bool} {f} {w v e} (h : Faces o f w v e) (p : Bool) :
    Tap f (if p then 469 else 2) v := by
  cases p
  · exact h.2.1
  · exact h.2.2.2

private theorem all_blocks {n m : ℕ} (hn : 0 < n) (P : ℕ → Prop) :
    (∀ b < m * n, P b) ↔ ∀ i < m, ∀ j < n, P (block n i j) := by
  constructor
  · intro h i hi j hj
    exact h _ ((block_spec i hj).2.trans_le (Nat.mul_le_mul_right _ hi))
  · intro h b hb
    obtain ⟨hj, he, _⟩ := column_spec (b / n) (Nat.mod_lt b hn)
    have hh := h (b / n) ((Nat.div_lt_iff_lt_mul hn).mpr hb) _ hj
    rwa [block, he, Nat.mul_comm, Nat.div_add_mod] at hh

private theorem assemble (n : ℕ) (g : ℕ → ℕ → ℕ → Bool) :
    ∃ f, ∀ i, ∀ j < n, ∀ x < 471, region n f i j x = g i j x := by
  refine ⟨fun a => g (a / 471 / n) (column n (a / 471 / n) (a / 471 % n)) (a % 471), ?_⟩
  intro i j hj x hx
  obtain ⟨hc, he, _⟩ := column_spec i hj
  have hn : 0 < n := by omega
  simp only [region, part, Nat.mul_add_div (by decide : 0 < 471), Nat.div_eq_of_lt hx,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, block, Nat.mul_comm i n,
    Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, he]

private theorem tile_congr {f g : ℕ → Bool} {o : Bool} {m : Mode}
    (h : ∀ x < 471, f x = g x) (hf : Whole (tileEdges o m) g) : Whole (tileEdges o m) f := by
  intro e he
  have hb : Bounded 471 e := by
    simp only [tileEdges, List.mem_append] at he
    rcases he with (he | he) | he
    · have := (inside_bounds he).2.1
      unfold Bounded at this ⊢
      omega
    · have := (inside_bounds he).2.1
      unfold Bounded at this ⊢
      omega
    · simp only [relay, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> unfold Bounded <;> decide
  unfold Bounded at hb
  rw [h _ (by omega), h _ (by omega)]
  exact hf e he

/-- For `m` rows of positive width `n`, an independent selection of at least `230 * (m * n)`
whole sites exists exactly when the array has consistent signals. -/
theorem board_iff (m n : ℕ) (hn : 0 < n) (bits : List Bool) :
    (∃ f, Whole (board m n bits) f ∧ 230 * (m * n) ≤ score (471 * (m * n)) f) ↔
      ∃ w v, Signals m n bits w v := by
  classical
  have full (f) (h : Whole (board m n bits) f) :
      230 * (m * n) ≤ score (471 * (m * n)) f ↔
        ∀ i < m, ∀ j < n, 230 ≤ score 471 (region n f i j) := by
    have bound : ∀ b < m * n, score 471 (part 471 b f) ≤ 230 :=
      (all_blocks hn _).mpr fun i hi j hj =>
        (from_tile (((whole_board _ _ _ _).mp h) i hi j hj).1).1
    rw [(saturated bound).2, all_blocks hn]
    rfl
  constructor
  · rintro ⟨f, hf, hs⟩
    have h := (whole_board _ _ _ _).mp hf
    have hl := (full f hf).mp hs
    have aux (i) (hi : i < m) (j) (hj : j < n) :=
      (from_tile (h i hi j hj).1).2 (hl i hi j hj)
    choose! w v hv using aux
    refine ⟨w, v, ?_⟩
    intro i hi j hj
    obtain ⟨hp, hw, he⟩ := hv i hi j hj
    refine ⟨fun h' => hw (by simp [mode, h']), fun h' => he (by simp [mode, h']), ?_, ?_⟩
    · intro hj'
      exact agree ((h i hi j hj).2.1 hj') (has_out hp) (has_in (hv i hi _ hj').1)
    · intro hi'
      exact agree ((h i hi j hj).2.2 hi') (has_vert hp _) (has_vert (hv _ hi' j hj).1 _)
  · rintro ⟨w, v, h⟩
    have aux (i) (hi : i < m) (j) (hj : j < n) :=
      to_tile (backward i) (mode n bits i j) (w i j) (v i j)
        (by simpa [mode] using (h i hi j hj).1)
        (fun h' => (h i hi j hj).2.1 (by simpa [mode] using h'))
    choose! g hg using aux
    obtain ⟨f, hf⟩ := assemble n g
    have faces (i) (hi : i < m) (j) (hj : j < n) : Faces (backward i) (region n f i j)
        (w i j) (v i j) (east (mode n bits i j) (w i j) (v i j)) := by
      have h' := hf i j hj
      simp only [Faces, Tap]
      rw [h' 0 (by decide), h' 1 (by decide), h' 2 (by decide), h' 3 (by decide),
        h' 4 (by decide), h' 5 (by decide), h' 469 (by decide), h' 470 (by decide)]
      exact (hg i hi j hj).2.2
    have free : Whole (board m n bits) f := by
      apply (whole_board _ _ _ _).mpr
      intro i hi j hj
      refine ⟨tile_congr (hf i j hj) (hg i hi j hj).1, ?_, ?_⟩
      · intro hj'
        have out := face_out (faces i hi j hj)
        rw [(h i hi j hj).2.2.1 hj'] at out
        exact match_of out (face_in (faces i hi _ hj'))
      · intro hi'
        have out := face_vert (faces i hi j hj) (backward i)
        rw [(h i hi j hj).2.2.2 hi'] at out
        exact match_of out (face_vert (faces _ hi' j hj) _)
    refine ⟨f, free, (full f free).mpr ?_⟩
    intro i hi j hj
    have he : score 471 (region n f i j) = score 471 (g i j) :=
      List.countP_congr fun x hx => by rw [hf i j hj x (List.mem_range.mp hx)]
    exact he.symm ▸ (hg i hi j hj).2.1

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book
