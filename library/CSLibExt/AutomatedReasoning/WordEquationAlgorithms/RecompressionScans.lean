/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.RecompressionViews
import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.WordDisequations

/-!
# Recompression scans

Use the input length as fuel and suppose the substitution is nonerasing on the
variables of the word. The pair scan commutes with evaluation if every table entry
is a two-letter word with no crossing occurrence. The block scan commutes with
evaluation if no pair of equal letters has a crossing occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted

/-- Scan a syntactic word from left to right. If the first matching prefix in `table` has
index `i`, emit the letter `Sum.inr (offset + i)` and skip that prefix. Otherwise copy the
next symbol. The replacement index `offset + i` need not be fresh. The scan never revisits
its output and takes at most the given number of steps. -/
def PairScan {α V : Type*} [DecidableEq α] [DecidableEq V]
    (table : List (List (Letter α))) (offset : ℕ) :
    ℕ → List (Letter α ⊕ V) → List (Letter α ⊕ V)
  | 0, w => w
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
    match table.findIdx? (fun r => (r.map Sum.inl).isPrefixOf (x :: xs)) with
    | some i => Sum.inl (Sum.inr (offset + i)) ::
        PairScan table offset fuel ((x :: xs).drop (table[i]?.getD []).length)
    | none => x :: PairScan table offset fuel xs

/-- The letter and length of each maximal run of at least two equal letters in a syntactic word,
from left to right; variables separate runs, and the natural-number argument bounds the number of
steps. -/
def BlockKeys {α V : Type*} [DecidableEq α] [DecidableEq V] :
    ℕ → List (Letter α ⊕ V) → List (Letter α × ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, Sum.inr _ :: xs => BlockKeys fuel xs
  | fuel + 1, Sum.inl a :: xs =>
    let same := xs.takeWhile (· == Sum.inl a)
    let rest := xs.drop same.length
    (if same.isEmpty then [] else [(a, same.length + 1)]) ++ BlockKeys fuel rest

def BlockScan {α V : Type*} [DecidableEq α] [DecidableEq V]
    (keys : List (Letter α × ℕ)) (offset : ℕ) :
    ℕ → List (Letter α ⊕ V) → List (Letter α ⊕ V)
  | 0, w => w
  | _ + 1, [] => []
  | fuel + 1, Sum.inr v :: xs => Sum.inr v :: BlockScan keys offset fuel xs
  | fuel + 1, Sum.inl a :: xs =>
    let same := xs.takeWhile (· == Sum.inl a)
    let rest := xs.drop same.length
    let head := match keys.findIdx? (· == (a, same.length + 1)) with
      | some i => [Sum.inl (Sum.inr (offset + i))]
      | none => Sum.inl a :: same
    head ++ BlockScan keys offset fuel rest

def Compress {α V : Type*} (s : State α V) (table : List (List (Letter α)))
    (f : List (Letter α ⊕ V) → List (Letter α ⊕ V)) : State α V :=
  ⟨⟨f s.equation.lhs, f s.equation.rhs⟩,
    fun v => (f ((s.subst v).map Sum.inl)).filterMap (Sum.elim some (fun _ => none)),
    s.rules ++ table⟩

def PairComp {α V : Type*} [DecidableEq α] [DecidableEq V]
    (a b : Letter α) (s : State α V) : State α V :=
  Compress s [[a, b]] (fun w => PairScan [[a, b]] s.rules.length w.length w)

noncomputable def Keys {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]
    (s : State α V) : List (Letter α × ℕ) :=
  (BlockKeys s.equation.lhs.length s.equation.lhs ++
    BlockKeys s.equation.rhs.length s.equation.rhs ++
    (Finset.univ.toList.flatMap (fun v =>
      BlockKeys (V := V) (s.subst v).length ((s.subst v).map Sum.inl)))).dedup

noncomputable def BlockComp {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]
    (s : State α V) : State α V :=
  Compress s ((Keys s).map (fun k => List.replicate k.2 k.1))
    (fun w => BlockScan (Keys s) s.rules.length w.length w)

variable {α V : Type*}

/-- Each step copies a symbol or replaces a literal prefix at index `i` in the table
by the letter `Sum.inr (offset + i)`. -/
inductive Scanned (table : List (List (Letter α))) (offset : ℕ) :
    List (Letter α ⊕ V) → List (Letter α ⊕ V) → Prop
  | nil : Scanned table offset [] []
  | copy {x u w} : Scanned table offset u w → Scanned table offset (x :: u) (x :: w)
  | hit {i r u w} : table[i]? = some r → Scanned table offset u w →
      Scanned table offset (r.map Sum.inl ++ u) (Sum.inl (Sum.inr (offset + i)) :: w)

variable {tab : List (List (Letter α))} {k : ℕ} {u w : List (Letter α ⊕ V)}

private theorem Scanned.prepend (h : Scanned tab k u w) (l : List (Letter α ⊕ V)) :
    Scanned tab k (l ++ u) (l ++ w) := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih.copy

/-- A variable occurs in the scanned word exactly when it occurs in the input. -/
theorem Scanned.mem_var (h : Scanned tab k u w) (v : V) :
    Sum.inr v ∈ w ↔ Sum.inr v ∈ u := by
  induction h with
  | nil => rfl
  | copy _ ih => simp only [List.mem_cons, ih]
  | hit _ _ ih => simp [ih]

/-- If every table entry has length at least two, the scan output is empty exactly
when the input is empty. -/
theorem Scanned.nil_iff (h : Scanned tab k u w) (ht : ∀ r ∈ tab, 2 ≤ r.length) :
    w = [] ↔ u = [] := by
  cases h with
  | nil => rfl
  | copy => simp
  | @hit i r u w hi _ =>
    have hn := List.length_pos_iff.mp (show 0 < r.length from lt_of_lt_of_le (by decide)
      (ht _ (List.mem_of_getElem? hi)))
    simp [hn]

private def Apart (P : Letter α → Letter α → Prop) (u w : List (Letter α ⊕ V)) : Prop :=
  ∀ a b, P a b → u.getLast? = some (.inl a) → w.head? ≠ some (.inl b)

private theorem Apart.suffix {P : Letter α → Letter α → Prop} {l : List (Letter α ⊕ V)}
    (h : Apart P (l ++ u) w) : Apart P u w := by
  intro a b hp ha
  exact h a b hp (by simp [ha])

private theorem Apart.drop {P : Letter α → Letter α → Prop} (h : Apart P u w) (i : ℕ) :
    Apart P (u.drop i) w := by
  apply Apart.suffix (l := u.take i)
  rwa [List.take_append_drop]

section

variable [DecidableEq α] [DecidableEq V]

private def pairsOnly (tab : List (List (Letter α))) : Prop :=
  ∀ r ∈ tab, ∃ a b, r = [a, b]

private theorem pair_found {i : ℕ} (ht : pairsOnly tab)
    (hi : tab.findIdx? (fun r => (r.map Sum.inl).isPrefixOf w) = some i) :
    ∃ a b, tab[i]? = some [a, b] ∧ [Sum.inl a, Sum.inl b] <+: w := by
  obtain ⟨hl, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  obtain ⟨a, b, hab⟩ := ht _ (List.getElem_mem hl)
  rw [hab] at hp
  exact ⟨a, b, by rw [List.getElem?_eq_getElem hl, hab], List.isPrefixOf_iff_prefix.mp hp⟩

private theorem pair_scanned (ht : pairsOnly tab) (n : ℕ) (w : List (Letter α ⊕ V)) :
    Scanned tab k w (PairScan tab k n w) := by
  induction n generalizing w with
  | zero => simpa only [List.append_nil, PairScan] using
      (Scanned.nil (table := tab) (offset := k)).prepend w
  | succ n ih =>
    cases w with
    | nil => exact .nil
    | cons x xs =>
      rw [PairScan]
      split
      next i hi =>
        obtain ⟨a, b, he, t, hw⟩ := pair_found ht hi
        rw [he, ← hw]
        exact Scanned.hit he (ih t)
      next => exact .copy (ih xs)

private theorem block_scanned (keys : List (Letter α × ℕ)) (n : ℕ)
    (w : List (Letter α ⊕ V)) :
    Scanned (keys.map (fun r => List.replicate r.2 r.1)) k w (BlockScan keys k n w) := by
  induction n generalizing w with
  | zero => simpa only [List.append_nil, BlockScan] using
      (Scanned.nil (table := keys.map (fun r => List.replicate r.2 r.1)) (offset := k)).prepend w
  | succ n ih =>
    match w with
    | [] => exact .nil
    | .inr v :: xs => exact .copy (ih xs)
    | .inl a :: xs =>
      rw [BlockScan]
      let t := xs.takeWhile (· == Sum.inl a)
      have he : t ++ xs.drop t.length = xs := by
        obtain ⟨r, hr⟩ := List.takeWhile_prefix (l := xs) (· == Sum.inl a)
        change t ++ r = xs at hr
        conv => lhs; rhs; arg 2; rw [← hr]
        rw [List.drop_left, hr]
      have ht : t = List.replicate t.length (Sum.inl a) :=
        List.eq_replicate_iff.mpr ⟨rfl, fun b hb => beq_iff_eq.mp
          (List.all_eq_true.mp List.all_takeWhile b hb)⟩
      split
      next i hi =>
        obtain ⟨hl, hk, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
        have hk' := beq_iff_eq.mp hk
        have hidx : (keys.map (fun r => List.replicate r.2 r.1))[i]? =
            some (List.replicate (t.length + 1) a) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hl, hk']
          rfl
        have h := Scanned.hit hidx (ih (xs.drop t.length))
        rw [List.map_replicate, List.replicate_succ, ← ht, List.cons_append, he] at h
        exact h
      next =>
        have h := (ih (xs.drop t.length)).prepend (Sum.inl a :: t)
        rw [List.cons_append, he] at h
        exact h

private theorem pair_stable (ht : pairsOnly tab) (n m : ℕ)
    (hn : w.length ≤ n) (hm : w.length ≤ m) :
    PairScan tab k n w = PairScan tab k m w := by
  induction n generalizing m w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero => rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hm)]; rfl
    | succ m =>
      cases w with
      | nil => rfl
      | cons x xs =>
        rw [PairScan, PairScan]
        split
        next i hi =>
          obtain ⟨a, b, he, _⟩ := pair_found ht hi
          rw [he]
          apply congrArg (List.cons _)
          apply ih <;> simp_all only [List.length_cons, List.length_drop, Option.getD_some,
            List.length_nil] <;> omega
        next =>
          exact congrArg (List.cons x) (ih m (Nat.le_of_succ_le_succ hn)
            (Nat.le_of_succ_le_succ hm))

private theorem block_stable (keys : List (Letter α × ℕ)) (n m : ℕ)
    (hn : w.length ≤ n) (hm : w.length ≤ m) :
    BlockScan keys k n w = BlockScan keys k m w := by
  induction n generalizing m w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero => rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hm)]; rfl
    | succ m =>
      cases w with
      | nil => rfl
      | cons x xs =>
        cases x with
        | inr v =>
          exact congrArg (List.cons (.inr v)) (ih m (Nat.le_of_succ_le_succ hn)
            (Nat.le_of_succ_le_succ hm))
        | inl a =>
          rw [BlockScan, BlockScan]
          congr 1
          apply ih <;> simp only [List.length_cons, List.length_drop] at * <;> omega

private theorem pair_lookup (ht : pairsOnly tab) (hu : u ≠ [])
    (h : Apart (fun a b => [a, b] ∈ tab) u w) :
    tab.findIdx? (fun r => (r.map Sum.inl).isPrefixOf (u ++ w)) =
      tab.findIdx? (fun r => (r.map Sum.inl).isPrefixOf u) := by
  induction tab with
  | nil => rfl
  | cons r tab ih =>
    obtain ⟨a, b, rfl⟩ := ht r (by simp)
    have ih' := ih (fun r hr => ht r (List.mem_cons_of_mem _ hr))
      (fun c d he => h c d (List.mem_cons_of_mem _ he))
    have he : ([a, b].map Sum.inl).isPrefixOf (u ++ w) =
        ([a, b].map Sum.inl).isPrefixOf u := by
      apply Bool.eq_iff_iff.mpr
      rw [List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
      cases u with
      | nil => contradiction
      | cons x xs =>
        cases xs with
        | nil =>
          cases w with
          | nil => simp
          | cons y ys =>
            have hh := h a b (by simp)
            simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hh
            simp [List.cons_prefix_cons]
            grind
        | cons y ys => simp [List.cons_prefix_cons]
    rw [List.findIdx?_cons, List.findIdx?_cons, he, ih']

private theorem pair_append (ht : pairsOnly tab)
    (h : Apart (fun a b => [a, b] ∈ tab) u w) (n : ℕ) (hn : u.length ≤ n) :
    PairScan tab k (n + w.length) (u ++ w) =
      PairScan tab k n u ++ PairScan tab k w.length w := by
  induction n generalizing u with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    simp [PairScan]
  | succ n ih =>
    cases u with
    | nil => exact pair_stable ht _ _ (by simp) le_rfl
    | cons x xs =>
      rw [List.cons_append, Nat.succ_add, PairScan, PairScan.eq_3 (xs := xs)]
      have he := pair_lookup ht (by simp) h
      rw [List.cons_append] at he
      rw [he]
      split
      next i hi =>
        obtain ⟨a, b, hr, t, ht'⟩ := pair_found ht hi
        have hl : 2 ≤ (x :: xs).length := (show [Sum.inl a, Sum.inl b] <+: x :: xs from
          ⟨t, ht'⟩).length_le
        rw [hr, ← List.cons_append]
        simp only [Option.getD_some, List.length_cons, List.length_nil]
        rw [List.drop_append_of_le_length hl]
        exact congrArg (List.cons _) (ih (h.drop 2) (by rw [List.length_drop]; omega))
      next =>
        exact congrArg (List.cons x) (ih (h.suffix (l := [x])) (Nat.le_of_succ_le_succ hn))

private theorem run_append (a : Letter α)
    (h : Apart Eq (Sum.inl a :: u) w) :
    (u ++ w).takeWhile (· == Sum.inl a) = u.takeWhile (· == Sum.inl a) := by
  induction u with
  | nil =>
    have hw := h a a rfl rfl
    cases w with
    | nil => rfl
    | cons x xs =>
      have hx : x ≠ Sum.inl a := fun e => hw (congrArg some e)
      simp [hx]
  | cons x xs ih =>
    by_cases hx : x = Sum.inl a
    · subst x
      have hs := h.suffix (l := [Sum.inl a]) (u := Sum.inl a :: xs)
      simp [ih hs]
    · simp [hx]

private theorem block_append (keys : List (Letter α × ℕ))
    (h : Apart Eq u w) (n : ℕ) (hn : u.length ≤ n) :
    BlockScan keys k (n + w.length) (u ++ w) =
      BlockScan keys k n u ++ BlockScan keys k w.length w := by
  induction n generalizing u with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    simp [BlockScan]
  | succ n ih =>
    cases u with
    | nil => exact block_stable keys _ _ (by simp) le_rfl
    | cons x xs =>
      have ht : Apart Eq xs w := h.suffix (l := [x])
      rw [List.cons_append, Nat.succ_add]
      cases x with
      | inr v =>
        exact congrArg (List.cons (.inr v)) (ih ht (Nat.le_of_succ_le_succ hn))
      | inl a =>
        have hl := (List.takeWhile_prefix (l := xs) (· == Sum.inl a)).length_le
        rw [BlockScan, BlockScan.eq_4 (xs := xs), run_append a h,
          List.drop_append_of_le_length hl, List.append_assoc]
        exact congrArg (_ ++ ·) (ih (ht.drop _) (by rw [List.length_drop]; simp at hn; omega))

end

/-- The letter word obtained by applying a syntactic scan to a variable image. -/
def scanLetters (f : List (Letter α ⊕ V) → List (Letter α ⊕ V)) (xs : List (Letter α)) :
    List (Letter α) :=
  (f (xs.map Sum.inl)).filterMap (Sum.elim some (fun _ => none))

/-- For a scan of a literal word, extracting the output letters and embedding them
back into the syntactic alphabet recovers the output. -/
theorem Scanned.letters {xs : List (Letter α)} (h : Scanned tab k (xs.map Sum.inl) w) :
    (w.filterMap (Sum.elim some (fun _ => none))).map Sum.inl = w := by
  have hv : ∀ v, Sum.inr v ∉ w := by intro v; rw [h.mem_var]; simp
  clear h
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl a => exact congrArg (List.cons (.inl a)) (ih fun v h => hv v (by simp [h]))
    | inr v => exact (hv v (by simp)).elim

private theorem eval_scan_letters {f : List (Letter α ⊕ V) → List (Letter α ⊕ V)}
    (hf : ∀ u, Scanned tab k u (f u)) (σ : V → List (Letter α)) (xs : List (Letter α)) :
    evalWord σ (f (xs.map Sum.inl)) = scanLetters f xs :=
  (congrArg (evalWord σ) (hf (xs.map Sum.inl)).letters.symm).trans (eval_letters _ _)

private theorem scan_letters_append {f : List (Letter α ⊕ V) → List (Letter α ⊕ V)}
    {P : Letter α → Letter α → Prop}
    (ha : ∀ u w, Apart P u w → f (u ++ w) = f u ++ f w)
    {xs ys : List (Letter α)}
    (h : ∀ a b, P a b → xs.getLast? = some a → ys.head? ≠ some b) :
    scanLetters f (xs ++ ys) = scanLetters f xs ++ scanLetters f ys := by
  unfold scanLetters
  rw [List.map_append, ha, List.filterMap_append]
  intro a b hab hx hy
  apply h a b hab
  · simpa using hx
  · simpa using hy

private theorem scan_eval {f : List (Letter α ⊕ V) → List (Letter α ⊕ V)}
    {P : Letter α → Letter α → Prop}
    (hf : ∀ u, Scanned tab k u (f u))
    (ha : ∀ u w, Apart P u w → f (u ++ w) = f u ++ f w)
    (hv : ∀ v, f [Sum.inr v] = [Sum.inr v])
    (σ : V → List (Letter α)) (w : List (Letter α ⊕ V)) (xs : List (Letter α))
    (hn : ∀ v, Sum.inr v ∈ w → σ v ≠ [])
    (hc : ∀ a b, P a b → ¬ ∃ p, Crossing σ (xs.map Sum.inl ++ w) [a, b] p) :
    evalWord (fun v => scanLetters f (σ v)) (f (xs.map Sum.inl ++ w)) =
      scanLetters f (evalWord σ (xs.map Sum.inl ++ w)) := by
  induction w generalizing xs with
  | nil =>
    rw [List.append_nil, eval_letters, eval_scan_letters hf]
  | cons x w ih =>
    have hn' := fun v h => hn v (List.mem_cons_of_mem x h)
    cases x with
    | inl c =>
      have he : xs.map Sum.inl ++ Sum.inl c :: w = (xs ++ [c]).map Sum.inl ++ w := by simp
      rw [he] at hc ⊢
      exact ih _ hn' hc
    | inr v =>
      have hnz := hn v (by simp)
      have hl : Apart P (xs.map Sum.inl) (Sum.inr v :: w) := by
        intro a b _ _; simp
      have hr : Apart P [Sum.inr v] w := by intro a b _ he; simp at he
      have hb := fun a b h => separated_variable (hc a b h)
      have h₁ : scanLetters f (xs ++ (σ v ++ evalWord σ w)) =
          scanLetters f xs ++ scanLetters f (σ v ++ evalWord σ w) := by
        apply scan_letters_append ha
        intro a b h hx hy
        apply (hb a b h).1 hx
        cases he : σ v with
        | nil => contradiction
        | cons c cs => simpa [he] using hy
      have h₂ := scan_letters_append (xs := σ v) (ys := evalWord σ w) ha
        (fun a b h => (hb a b h).2)
      have hi := ih [] hn' (fun a b h => no_crossing_suffix
        (u := [Sum.inr v]) (no_crossing_suffix (hc a b h)))
      rw [ha _ _ hl, WordEq.evalWord_append, eval_scan_letters hf]
      have hvar : f (Sum.inr v :: w) = [Sum.inr v] ++ f w :=
        (ha _ _ hr).trans (by rw [hv])
      rw [hvar, WordEq.evalWord_append, WordEq.evalWord_append, eval_letters]
      change scanLetters f xs ++ (scanLetters f (σ v) ++ [] ++
          evalWord (fun v => scanLetters f (σ v)) (f w)) =
        scanLetters f (xs ++ (σ v ++ evalWord σ w))
      simp only [List.map_nil, List.nil_append] at hi
      rw [List.append_nil, hi, h₁, h₂]

variable [DecidableEq α] [DecidableEq V]

/-- For a table of two-letter words, scanning with the input length as fuel satisfies
`Scanned`. It commutes with evaluation if the substitution is nonerasing on every variable
in the word and no table entry has a crossing occurrence. -/
theorem pair_scan_spec (table : List (List (Letter α))) (offset : ℕ)
    (ht : ∀ r ∈ table, ∃ a b, r = [a, b]) :
    let f := fun w : List (Letter α ⊕ V) => PairScan table offset w.length w
    (∀ u, Scanned table offset u (f u)) ∧
      ∀ (σ : V → List (Letter α)) w, (∀ v, Sum.inr v ∈ w → σ v ≠ []) →
        (∀ a b, [a, b] ∈ table → ¬ ∃ p, Crossing σ w [a, b] p) →
        evalWord (fun v => scanLetters f (σ v)) (f w) = scanLetters f (evalWord σ w) := by
  let f := fun w : List (Letter α ⊕ V) => PairScan table offset w.length w
  have hf : ∀ u, Scanned table offset u (f u) := fun u => pair_scanned ht _ _
  refine ⟨hf, ?_⟩
  intro σ w hn hc
  have ha : ∀ u w, Apart (fun a b => [a, b] ∈ table) u w → f (u ++ w) = f u ++ f w := by
    intro u w h
    unfold f
    rw [List.length_append]
    exact pair_append ht h _ le_rfl
  have hv (v : V) : f [Sum.inr v] = [Sum.inr v] := by
    unfold f
    rw [List.length_singleton, PairScan]
    split
    next i hi =>
      obtain ⟨a, b, _, hp⟩ := pair_found ht hi
      simp [List.cons_prefix_cons] at hp
    next => rfl
  exact scan_eval hf ha hv σ w [] hn hc

/-- Scanning maximal runs with the input length as fuel satisfies `Scanned` for the
blocks specified by the keys. It commutes with evaluation if the substitution is nonerasing
on every variable in the word and no pair of equal letters has a crossing occurrence. -/
theorem block_scan_spec (keys : List (Letter α × ℕ)) (offset : ℕ) :
    let f := fun w : List (Letter α ⊕ V) => BlockScan keys offset w.length w
    (∀ u, Scanned (keys.map (fun r => List.replicate r.2 r.1)) offset u (f u)) ∧
      ∀ (σ : V → List (Letter α)) w, (∀ v, Sum.inr v ∈ w → σ v ≠ []) →
        (∀ a, ¬ ∃ p, Crossing σ w [a, a] p) →
        evalWord (fun v => scanLetters f (σ v)) (f w) = scanLetters f (evalWord σ w) := by
  let f := fun w : List (Letter α ⊕ V) => BlockScan keys offset w.length w
  have hf : ∀ u, Scanned (keys.map (fun r => List.replicate r.2 r.1)) offset u (f u) :=
    fun u => block_scanned keys _ _
  refine ⟨hf, ?_⟩
  intro σ w hn hc
  have ha : ∀ u w, Apart Eq u w → f (u ++ w) = f u ++ f w := by
    intro u w h
    unfold f
    rw [List.length_append]
    exact block_append keys h _ le_rfl
  exact scan_eval hf ha (fun _ => rfl) σ w [] hn (fun a _ e => e ▸ hc a)

end Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted
