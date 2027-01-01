/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Tiles

/-!
# Sweeping clause rows over a common assignment

For a correct family of blocks and a table whose rows all have length `n`, the sheet has width
`7 * (n + 1)` and accepts exactly when there exists one length-`n` assignment hitting every row.
Free pairs choose that assignment. Each clause starts with a false accumulator, updates it as it
crosses the lanes, and tests it on return.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic

/-- A list of clause rows, each containing a list of occurrence flags. -/
abbrev Table := List (List Flag)

/-- A choice of a gate sheet for each pair of occurrence flags. -/
abbrev Blocks := Flag → Sheet

/-- Each block has width fourteen and sends every encoded pair of accumulator and variable bits
to the unique encoding of the variable followed by the updated accumulator. -/
structure Correct (T : Blocks) : Prop where
  width : ∀ f, Rect 14 (T f)
  eval : ∀ f a x, sweep (T f) (encode [a, x]) = [encode [x, update f a x]]

/-- There exists a family of blocks of width fourteen such that, for every flag pair and every
two input bits, the only output on the encoded pair is the encoding of the variable bit followed
by the updated accumulator. -/
theorem blocks : ∃ T, Correct T := by
  choose T hw he using exists_tile
  exact ⟨T, hw, he⟩

/-- Test whether any paired flag and assignment bit makes a false accumulator true, stopping at
the end of the shorter list. -/
def hit (fs : List Flag) (xs : Word) : Bool :=
  (fs.zip xs).any fun p => update p.1 false p.2

/-- Concatenate the flag blocks starting at lane `k`, with left and right relays determined by
each index and `n`. -/
def forward (T : Blocks) (n k : ℕ) (fs : List Flag) : Sheet :=
  (fs.zipIdx k).flatMap fun p => stage p.2 (n - p.2 - 1) (T p.1)

/-- Concatenate `k` swap blocks with increasing right padding and left padding computed from
`n`. -/
def backward (T : Blocks) (n k : ℕ) : Sheet :=
  (List.range k).flatMap fun j => stage (n - j - 1) j (T (false, false))

/-- Append five blank gates to a row. -/
def block (r : Row) : Row := r ++ List.replicate 5 blank

/-- The seven-column row starting a doubled false accumulator. -/
def beginAcc : Row := block [⟨6, true, 2⟩, ⟨6, true, 2⟩]

/-- The seven-column row testing and consuming a doubled true accumulator. -/
def endAcc : Row := block [⟨7, true, 8⟩, ⟨7, true, 8⟩]

/-- A seven-column row generating an equal pair of freely chosen bits. -/
def free : Row := block Op.cup.gates

/-- A seven-column row consuming an equal pair of bits. -/
def consume : Row := block Op.cap.gates

/-- Initialize the accumulator, sweep the flags forward, return through `n` swaps and test the
result. -/
def clause (T : Blocks) (n : ℕ) (fs : List Flag) : Sheet :=
  stage 0 n [beginAcc] ++ forward T n 0 fs ++ backward T n n ++ stage 0 n [endAcc]

/-- Reserve seven blank columns before `n` copies of the specified row. -/
def boundary (n : ℕ) (r : Row) := List.replicate 7 blank ++ (List.replicate n r).flatten

/-- Surround the clause sheets with rows for choosing and consuming `n` variable lanes. -/
def sheet (T : Blocks) (n : ℕ) (M : Table) : Sheet :=
  [boundary n free] ++ M.flatMap (clause T n) ++ [boundary n consume]

/-- A sweep from the all-absent stripe of width `w` can return that same stripe. -/
def Accepts (w : ℕ) (S : Sheet) := blanks w ∈ sweep S (blanks w)

/-- Seven columns for each variable lane and seven for the accumulator. -/
def width (n : ℕ) := 7 * (n + 1)

private def state (x : Word) := blanks 7 ++ encode x

variable {T : Blocks}

private theorem move_acc (h : Correct T) (f : Flag) (l r : Word) (a x : Bool) :
    sweep (stage l.length r.length (T f)) (encode (l ++ a :: x :: r)) =
      [encode (l ++ x :: update f a x :: r)] := by
  have he := stage_sweep (h.width f) l r (encode [a, x]) rfl
  rw [h.eval, List.map_singleton] at he
  rw [show l ++ a :: x :: r = (l ++ [a, x]) ++ r by simp,
    show l ++ x :: update f a x :: r = (l ++ [x, update f a x]) ++ r by simp]
  simp only [encode, List.flatMap_append]
  exact he

private theorem forward_eq (h : Correct T) (n : ℕ) (l r : Word) (a : Bool)
    (fs : List Flag) (hf : fs.length = r.length) (hn : l.length + r.length = n) :
    sweep (forward T n l.length fs) (encode (l ++ a :: r)) =
      [encode (l ++ r ++ [a || hit fs r])] := by
  induction fs generalizing l r a with
  | nil =>
    have he : r = [] := List.length_eq_zero_iff.mp hf.symm
    subst r
    simp [forward, sweep, hit]
  | cons f fs ih =>
    cases r with
    | nil => simp at hf
    | cons x r =>
      have hm : n - l.length - 1 = r.length := by rw [List.length_cons] at hn; omega
      have ht := ih (l ++ [x]) r (update f a x) (Nat.succ.inj hf) (by
        simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega)
      have he : update f a x = (a || update f false x) := by simp [update]
      rw [forward, List.zipIdx_cons, List.flatMap_cons]
      dsimp only
      rw [hm, sweep_append, move_acc h f, List.flatMap_singleton]
      simp only [forward, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append, he, hit, List.zip_cons_cons, List.any_cons, Bool.or_assoc] at ht ⊢
      exact ht

private theorem backward_eq (h : Correct T) (n : ℕ) (l r : Word) (a : Bool)
    (hn : l.length + r.length = n) :
    sweep (backward T n r.length) (encode (l ++ r ++ [a])) = [encode (l ++ a :: r)] := by
  induction r generalizing l with
  | nil => simp [backward, sweep]
  | cons x r ih =>
    have hm : n - r.length - 1 = l.length := by rw [List.length_cons] at hn; omega
    have ht := ih (l ++ [x]) (by
      simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega)
    rw [List.append_assoc l [x] r, List.singleton_append] at ht
    rw [backward, List.length_cons, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      hm, sweep_append, ← backward, ht, List.flatMap_singleton, List.append_assoc,
      List.singleton_append, move_acc h (false, false)]
    simp [update]

private theorem clause_eq (h : Correct T) (fs : List Flag) (x : Word) (hf : fs.length = x.length) :
    sweep (clause T x.length fs) (state x) = if hit fs x then [state x] else [] := by
  have hstart : sweep [beginAcc] (blanks 7) = [line false] := by decide +kernel
  have hstop : ∀ a, sweep [endAcc] (line a) = if a then [blanks 7] else [] := by decide +kernel
  have he := stage_sweep (S := [beginAcc]) (w := 7) (by simp [Rect]; rfl) [] x (blanks 7) rfl
  rw [hstart, List.map_singleton] at he
  have hfwd := forward_eq h x.length [] x false fs hf (by simp)
  have hb := backward_eq h x.length [] x (hit fs x) (by simp)
  have ht := stage_sweep (S := [endAcc]) (w := 7) (by simp [Rect]; rfl) [] x
    (line (hit fs x)) rfl
  rw [hstop] at ht
  simp only [List.nil_append, List.length_nil, Bool.false_or, encode, List.flatMap_cons,
    List.flatMap_nil] at he hfwd hb ht
  rw [clause, state, encode, sweep_append, sweep_append, sweep_append, he, List.flatMap_singleton,
    hfwd, List.flatMap_singleton, hb, List.flatMap_singleton, ht]
  split <;> rfl

private theorem clauses_eq (h : Correct T) (M : Table) (x : Word)
    (hm : ∀ fs ∈ M, fs.length = x.length) :
    sweep (M.flatMap (clause T x.length)) (state x) =
      if M.all (fun fs => hit fs x) then [state x] else [] := by
  induction M with
  | nil => rfl
  | cons fs M ih =>
    rw [List.flatMap_cons, sweep_append, clause_eq h _ _ (hm _ List.mem_cons_self), List.all_cons]
    cases hc : hit fs x
    · rfl
    · simp only [↓reduceIte, List.flatMap_singleton, Bool.true_and]
      exact ih fun a ha => hm a (List.mem_cons_of_mem _ ha)

private theorem start_iff (n : ℕ) (y : Stripe) : y ∈ closed (boundary n free) (blanks (width n)) ↔
    ∃ x : Word, x.length = n ∧ y = state x := by
  have hb : row (List.replicate 7 blank) none (blanks 7) = [(none, blanks 7)] := by
    decide +kernel
  have hc : row free none (blanks 7) = [(none, line true), (none, line false)] := by
    decide +kernel
  have he (k : ℕ) (e : Port) (b : Stripe) :
      (e, b) ∈ row (List.replicate k free).flatten none (blanks (7 * k)) ↔
      e = none ∧ ∃ x : Word, x.length = k ∧ b = encode x := by
    induction k generalizing b with
    | zero => simp [blanks, row, encode]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, show 7 * (k + 1) = 7 + 7 * k by omega,
        blanks, List.replicate_add, row_append _ _ _ _ _ rfl]
      change (e, b) ∈ (row free none (blanks 7)).flatMap _ ↔ _
      rw [hc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        List.mem_map, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro (⟨z, v, hv, rfl, rfl⟩ | ⟨z, v, hv, rfl, rfl⟩)
        · obtain ⟨hz, x, hx, rfl⟩ := (ih _).mp hv
          exact ⟨hz, true :: x, by simp [hx], rfl⟩
        · obtain ⟨hz, x, hx, rfl⟩ := (ih _).mp hv
          exact ⟨hz, false :: x, by simp [hx], rfl⟩
      · rintro ⟨he, x, hx, rfl⟩
        rcases x with _ | ⟨_ | _, x⟩
        · contradiction
        · exact .inr ⟨e, encode x, (ih _).mpr ⟨he, x, Nat.succ.inj hx, rfl⟩, rfl, rfl⟩
        · exact .inl ⟨e, encode x, (ih _).mpr ⟨he, x, Nat.succ.inj hx, rfl⟩, rfl, rfl⟩
  rw [closed, boundary, width, show 7 * (n + 1) = 7 + 7 * n by omega, blanks,
    List.replicate_add, row_append _ _ _ _ _ rfl]
  change y ∈ ((row _ none (blanks 7)).flatMap _).flatMap _ ↔ _
  rw [hb, List.flatMap_singleton, List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨⟨e, v⟩, hv, he'⟩
    obtain ⟨rfl, x, hx, rfl⟩ := (he n e v).mp hv
    exact ⟨x, hx, List.mem_singleton.mp he'⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(none, encode x), (he n _ _).mpr ⟨rfl, x, hx, rfl⟩, List.mem_cons_self⟩

private theorem finish (x : Word) :
    closed (boundary x.length consume) (state x) = [blanks (width x.length)] := by
  have hc : ∀ a, row consume none (line a) = [(none, blanks 7)] := by decide +kernel
  have he : row (List.replicate x.length consume).flatten none (encode x) =
      [(none, blanks (7 * x.length))] := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      rw [List.length_cons, List.replicate_succ, List.flatten_cons, encode, List.flatMap_cons,
        ← encode, row_append _ _ _ _ _ rfl, hc, List.flatMap_singleton]
      simp only [ih, List.map_singleton, show 7 * (x.length + 1) = 7 + 7 * x.length by omega,
        blanks, List.replicate_add]
  have hb : row (List.replicate 7 blank) none (blanks 7) = [(none, blanks 7)] := by
    decide +kernel
  rw [closed, boundary, state, row_append _ _ _ _ _ rfl, hb, List.flatMap_singleton]
  simp only [he, List.map_singleton, List.flatMap_singleton, Option.isNone_none, ↓reduceIte,
    width, show 7 * (x.length + 1) = 7 + 7 * x.length by omega, blanks, List.replicate_add]

/-- For correct blocks and rows of length `n`, the sheet accepts at width `7 * (n + 1)` exactly
when there exists one word of length `n` hitting every row. -/
theorem sheet_iff (h : Correct T) (n : ℕ) (M : Table) (hm : ∀ fs ∈ M, fs.length = n) :
    Accepts (width n) (sheet T n M) ↔ ∃ x : Word, x.length = n ∧ ∀ fs ∈ M, hit fs x = true := by
  have single (r : Row) (a : Stripe) : sweep [r] a = closed r a := by
    rw [sweep]
    change ((closed r a).flatMap fun x => [id x]) = _
    rw [← List.map_eq_flatMap, List.map_id]
  rw [Accepts, sheet, List.append_assoc, sweep_append, single, List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, hv⟩
    obtain ⟨x, rfl, rfl⟩ := (start_iff n y).mp hy
    rw [sweep_append, clauses_eq h M x hm] at hv
    split at hv
    · exact ⟨x, rfl, List.all_eq_true.mp (by assumption)⟩
    · exact False.elim (List.not_mem_nil hv)
  · rintro ⟨x, rfl, hsat⟩
    refine ⟨state x, (start_iff _ _).mpr ⟨x, rfl, rfl⟩, ?_⟩
    rw [sweep_append, clauses_eq h M x hm, ite_eq_left (List.all_eq_true.mpr hsat),
      List.flatMap_singleton, single, finish]
    exact List.mem_cons_self

/-- For correct blocks and a table with every row of length `n`, each row of the generated sheet
has width `7 * (n + 1)`. -/
theorem sheet_width (h : Correct T) (n : ℕ) (M : Table) (hm : ∀ fs ∈ M, fs.length = n) :
    Rect (width n) (sheet T n M) := by
  have hbound (r : Row) (hr : r.length = 7) : (boundary n r).length = width n := by
    have hr' (k : ℕ) : (List.replicate k r).flatten.length = 7 * k := by
      rw [List.length_flatten, List.map_replicate, hr, List.sum_replicate_nat, Nat.mul_comm]
    rw [boundary, List.length_append, List.length_replicate, hr', width]
    omega
  intro r hr
  simp only [sheet, List.mem_append, List.mem_singleton, List.mem_flatMap] at hr
  rcases hr with (rfl | ⟨fs, hf, hu⟩) | rfl
  · exact hbound free rfl
  · simp only [clause, List.mem_append, forward, backward, List.mem_flatMap] at hu
    rcases hu with ((hb | ⟨⟨f, i⟩, hi, he⟩) | ⟨j, hj, he⟩) | hb
    · have := stage_width (S := [beginAcc]) (w := 7) (by simp [Rect]; rfl) 0 n r hb
      unfold width; omega
    · have hi' := (List.mem_zipIdx hi).2.1
      have he' := stage_width (h.width f) i (n - i - 1) _ he
      have := hm fs hf
      unfold width; omega
    · have hj' := List.mem_range.mp hj
      have he' := stage_width (h.width (false, false)) (n - j - 1) j _ he
      unfold width; omega
    · have := stage_width (S := [endAcc]) (w := 7) (by simp [Rect]; rfl) 0 n r hb
      unfold width; omega
  · exact hbound consume rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic
