/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.Sudoku
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# SAT reduces to SUDOKU

We reduce exact cover by 3-sets to the possible locations of digit 1. A band chooses between
leaving all local rows fixed and shifting them cyclically. In an element's stack, a selected
set containing that element must put its 1 in local column zero, and no other set may do so.

To realize forbidden locations as clues, enlarge each coordinate by a high part. At each fixed
low cell we can permute the high symbols independently. This gives every forbidden cell its own
symbol without disturbing the placement of 1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Sudoku

open BitstringEncoding ComplexityTheory
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance
  ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open Cslib.Complexity.PolynomialEncoding

private abbrev Input := ExactCoverBy3SetsInstance

/-! ### Indexed exact covers -/

private def width (x : Input) := 3 * x.2.length + 2

private def hit (x : Input) (a b : ℕ) : Bool :=
  x.2.zipIdx.any fun p => decide (p.2 = a) && p.1.any fun y => decide (y = b)

private theorem hit_iff {x : Input} {a b : ℕ} :
    hit x a b = true ↔ ∃ s, x.2[a]? = some s ∧ b ∈ s := by
  simp [hit, List.any_eq_true, Prod.exists, List.mem_zipIdx_iff_getElem?]

private theorem hit_lt {x : Input} {a b : ℕ} (h : hit x a b) : a < width x := by
  obtain ⟨s, hs, -⟩ := hit_iff.mp h
  have := (List.getElem?_eq_some_iff.mp hs).choose
  unfold width
  omega

private def Indexed (x : Input) :=
  ∃ take : ℕ → Prop, ∀ b < 3 * x.1, ∃! a, take a ∧ hit x a b

private theorem indexed_iff (x : Input) : Indexed x ↔ ExactCoverBy3SetsFeasible x := by
  classical
  constructor
  · rintro ⟨take, h⟩
    let chosen := x.2.zipIdx.filter fun p => decide (take p.2)
    refine ⟨chosen.map Prod.fst, ?_, fun b hb => ?_⟩
    · have hs : chosen.Sublist x.2.zipIdx := List.filter_sublist
      simpa using hs.map Prod.fst
    obtain ⟨a, ⟨ha, hi⟩, hu⟩ := h b hb
    obtain ⟨s, hs, hbs⟩ := hit_iff.mp hi
    refine ⟨s, ⟨List.mem_map.mpr ⟨(s, a), List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr hs, decide_eq_true ha⟩, rfl⟩, hbs⟩, ?_⟩
    rintro t ⟨ht, hbt⟩
    obtain ⟨⟨l, k⟩, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hm
    have he : x.2[k]? = some l := List.mem_zipIdx_iff_getElem?.mp hm
    have := hu k ⟨of_decide_eq_true hk, hit_iff.mpr ⟨l, he, hbt⟩⟩
    subst k
    exact Option.some.inj (he.symm.trans hs)
  · rintro ⟨sub, hsub, h⟩
    refine ⟨fun a => ∃ s ∈ sub, x.2.idxOf s = a, fun b hb => ?_⟩
    obtain ⟨s, ⟨hs, hbs⟩, hu⟩ := h b hb
    refine ⟨x.2.idxOf s, ⟨⟨s, hs, rfl⟩, hit_iff.mpr
      ⟨s, List.getElem?_idxOf (hsub.subset hs), hbs⟩⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, hi⟩
    obtain ⟨l, hl, hbl⟩ := hit_iff.mp hi
    rw [List.getElem?_idxOf (hsub.subset ht)] at hl
    cases Option.some.inj hl
    rw [hu t ⟨ht, hbl⟩]

private theorem universe_bound {x : Input} (hw : ExactCoverBy3Sets.WellFormed x)
    (hf : ExactCoverBy3SetsFeasible x) : 3 * x.1 ≤ width x := by
  obtain ⟨sub, hs, h⟩ := hf
  have hle : List.range (3 * x.1) ⊆ x.2.flatten := by
    intro b hb
    obtain ⟨s, ⟨hm, he⟩, -⟩ := h b (List.mem_range.mp hb)
    exact List.mem_flatten.mpr ⟨s, hs.subset hm, he⟩
  have len : ∀ l : List (List ℕ), (∀ s ∈ l, s.length = 3) → l.flatten.length = 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      rw [List.forall_mem_cons] at hl
      simp [hl.1, ih hl.2, Nat.mul_succ, Nat.add_comm]
  have := List.nodup_range.length_le_of_subset hle
  rw [List.length_range, len _ (fun s h => (hw s h).1)] at this
  exact this.trans (Nat.le_add_right _ _)

/-! ### Clues -/

private def side (t : ℕ) := (t * t + 1) * t

private def tag (t a b i j : ℕ) :=
  (a * t + i + 1) * t * side t + (b * t + j + 1) * t + 1

private def allowed (x : Input) (a b i j : ℕ) : Bool :=
  (decide (i = b) || decide (i = (b + 1) % width x)) &&
    (if b < 3 * x.1 then decide (j = 0) == (!decide (i = b) && hit x a b) else true)

private def clue (x : Input) (a b i j : ℕ) :=
  if a < width x ∧ b < width x then
    if i < width x ∧ j < width x then
      if allowed x a b i j then 0 else tag (width x) a b i j
    else 0
  else if i = b ∧ j = a then 1 else 0

private abbrev Board := ℕ → ℕ → ℕ → ℕ → ℕ

private def grid (n : ℕ) (f : Board) :=
  (List.range (n * n)).map fun r => (List.range (n * n)).map fun c =>
    f (r / n) (c / n) (r % n) (c % n)

private def puzzle (x : Input) : SudokuInstance :=
  (side (width x), grid (side (width x)) (clue x))

private theorem side_le (t : ℕ) : t ≤ side t := Nat.le_mul_of_pos_left t (Nat.succ_pos _)

private theorem join_lt {n a b : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have := Nat.mul_le_mul_right n ha
  rw [Nat.succ_mul] at this
  omega

private theorem split_join {n j : ℕ} (a : ℕ) (hj : j < n) :
    (a * n + j) / n = a ∧ (a * n + j) % n = j := by
  rw [Nat.mul_comm a, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact ⟨rfl, rfl⟩

private theorem get_map {α : Type} {n k : ℕ} (f : ℕ → α) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

private theorem grid_entry {n a b i j : ℕ} (f : Board) (ha : a < n) (hb : b < n)
    (hi : i < n) (hj : j < n) :
    ((grid n f).getD (a * n + i) []).getD (b * n + j) 0 = f a b i j := by
  rw [grid, get_map _ _ (join_lt ha hi), get_map _ _ (join_lt hb hj),
    (split_join a hi).1, (split_join a hi).2, (split_join b hj).1, (split_join b hj).2]

/-! ### Reading the choices from a completion -/

private theorem allowed_iff {x : Input} {a b i j : ℕ} :
    allowed x a b i j = true ↔ (i = b ∨ i = (b + 1) % width x) ∧
      (b < 3 * x.1 → (j = 0 ↔ i ≠ b ∧ hit x a b)) := by
  by_cases h : b < 3 * x.1
  · simp only [allowed, h, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, true_implies]
    exact and_congr_right' (Bool.eq_iff_iff.trans (by simp))
  · simp [allowed, h]

private def InjBelow (n : ℕ) (f : ℕ → ℕ) := ∀ a < n, ∀ b < n, f a = f b → a = b

private theorem index_perm {n : ℕ} {f : ℕ → ℕ} (hf : InjBelow n f)
    (hr : ∀ a < n, f a < n) : ((List.range n).map f).Perm (List.range n) := by
  have nd : ((List.range n).map f).Nodup :=
    List.nodup_range.map_on (by simpa only [InjBelow, List.mem_range] using hf)
  apply (nd.subperm ?_).perm_of_length_le (by simp)
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact List.mem_range.mpr (hr _ (List.mem_range.mp ha))

-- A permutation using just the identity and successor edges of a cycle must choose uniformly.
private theorem uniform {t : ℕ} (ht : 0 < t) {f : ℕ → ℕ} (hf : InjBelow t f)
    (hc : ∀ b < t, f b = b ∨ f b = (b + 1) % t) {b : ℕ} (hb : b < t) (hne : f b ≠ b) :
    ∀ c < t, f c ≠ c := by
  have step (i : ℕ) (hi : i < t) (h : f i ≠ i) : f ((i + 1) % t) ≠ (i + 1) % t := by
    intro e
    have ei := (hc i hi).resolve_left h
    exact h (ei.trans (hf i hi _ (Nat.mod_lt _ ht) (ei.trans e.symm)).symm)
  have iter (k : ℕ) : f ((b + k) % t) ≠ (b + k) % t := by
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt hb]
    | succ k ih => simpa [← Nat.add_assoc, Nat.mod_add_mod] using step _ (Nat.mod_lt _ ht) ih
  intro c hc'
  have e : b + (t + c - b) = t + c := by omega
  simpa [e, Nat.add_mod_left, Nat.mod_eq_of_lt hc'] using iter (t + c - b)

private theorem read_cover {x : Input} (hu : 3 * x.1 ≤ width x) (r c : ℕ → ℕ → ℕ)
    (hr : ∀ a < width x, InjBelow (width x) (r a))
    (hc : ∀ b < width x, InjBelow (width x) (c b))
    (h : ∀ a < width x, ∀ b < width x, c b a < width x ∧ allowed x a b (r a b) (c b a)) :
    Indexed x := by
  let take (a : ℕ) := ∃ b < width x, r a b ≠ b
  refine ⟨take, fun b hb => ?_⟩
  have hb' := hb.trans_le hu
  have eq (a : ℕ) (ha : a < width x) : c b a = 0 ↔ take a ∧ hit x a b := by
    rw [((allowed_iff.mp (h a ha b hb').2).2 hb)]
    refine and_congr_left' ⟨fun e => ⟨b, hb', e⟩, ?_⟩
    rintro ⟨d, hd, he⟩
    exact uniform (by unfold width; omega) (hr a ha)
      (fun k hk => (allowed_iff.mp (h a ha k hk).2).1) hd he b hb'
  have perm := index_perm (hc b hb') fun a ha => (h a ha b hb').1
  have mem := perm.mem_iff.mpr (List.mem_range.mpr (show 0 < width x by unfold width; omega))
  obtain ⟨a, ha, he⟩ := List.mem_map.mp mem
  have ha' := List.mem_range.mp ha
  exact ⟨a, (eq a ha').mp he, fun d hd => hc b hb' d (hit_lt hd.2) a ha'
    (((eq d (hit_lt hd.2)).mpr hd).trans he.symm)⟩

private def digitsOf (n : ℕ) := (List.range (n * n)).map (· + 1)

private theorem digits_nodup (n : ℕ) : (digitsOf n).Nodup :=
  List.nodup_range.map Nat.succ_injective

private theorem line_inj {n : ℕ} {l : List ℕ} (h : l.Perm (digitsOf n)) :
    InjBelow (n * n) (fun i => l.getD i 0) := by
  have len : l.length = n * n := by simpa [digitsOf] using h.length_eq
  intro a ha b hb he
  dsimp only at he
  rw [List.getD_eq_getElem _ _ (ha.trans_eq len.symm),
    List.getD_eq_getElem _ _ (hb.trans_eq len.symm)] at he
  exact (h.symm.nodup (digits_nodup n)).getElem_inj_iff.mp he

private theorem read_ones {n : ℕ} (hn : 0 < n) (f : Board)
    (feas : SudokuFeasible (n, grid n f)) :
    ∃ r c : ℕ → ℕ → ℕ, (∀ a < n, InjBelow n (r a)) ∧ (∀ b < n, InjBelow n (c b)) ∧
      ∀ a < n, ∀ b < n, r a b < n ∧ c b a < n ∧
        (f a b (r a b) (c b a) = 0 ∨ f a b (r a b) (c b a) = 1) ∧
        ∀ i < n, ∀ j < n, f a b i j = 1 → r a b = i ∧ c b a = j := by
  obtain ⟨g, -, -, agree, rows, cols, blocks⟩ := feas
  let e (a b i j : ℕ) := (g.getD (a * n + i) []).getD (b * n + j) 0
  have one (a : ℕ) (ha : a < n) (b : ℕ) (hb : b < n) :
      ∃ i j, i < n ∧ j < n ∧ e a b i j = 1 := by
    have hm : 1 ∈ digitsOf n := List.mem_map.mpr
      ⟨0, List.mem_range.mpr (Nat.mul_pos hn hn), rfl⟩
    obtain ⟨k, hk, he⟩ := List.mem_map.mp ((blocks a ha b hb).mem_iff.mpr hm)
    exact ⟨k / n, k % n, (Nat.div_lt_iff_lt_mul hn).mpr (List.mem_range.mp hk),
      Nat.mod_lt _ hn, he⟩
  choose! r j h using one
  have matchClue (a : ℕ) (ha : a < n) (b : ℕ) (hb : b < n) (i k : ℕ) (hi : i < n)
      (hk : k < n) : f a b i k = 0 ∨ f a b i k = e a b i k := by
    have he := agree _ (join_lt ha hi) _ (join_lt hb hk)
    rwa [grid_entry f ha hb hi hk] at he
  refine ⟨r, fun b a => j a b, ?_, ?_, ?_⟩
  · intro a ha b hb d hd eq
    obtain ⟨hi, hj, he⟩ := h a ha b hb
    obtain ⟨-, hk, he'⟩ := h a ha d hd
    rw [← eq] at he'
    have p := line_inj (rows _ (join_lt ha hi)) _ (join_lt hb hj) _ (join_lt hd hk)
      (he.trans he'.symm)
    exact ((split_join b hj).1.symm.trans (congrArg (· / n) p)).trans (split_join d hk).1
  · intro b hb a ha d hd eq
    obtain ⟨hi, hj, he⟩ := h a ha b hb
    obtain ⟨hk, -, he'⟩ := h d hd b hb
    change j a b = j d b at eq
    rw [← eq] at he'
    have p := line_inj (cols _ (join_lt hb hj)) _ (join_lt ha hi) _ (join_lt hd hk)
    dsimp only at p
    rw [get_map _ _ (join_lt ha hi), get_map _ _ (join_lt hd hk)] at p
    exact ((split_join a hi).1.symm.trans (congrArg (· / n) (p (he.trans he'.symm)))).trans
      (split_join d hk).1
  · intro a ha b hb
    obtain ⟨hi, hj, he⟩ := h a ha b hb
    refine ⟨hi, hj, he ▸ matchClue a ha b hb _ _ hi hj, ?_⟩
    intro i hi' k hk hf
    have he' := (matchClue a ha b hb i k hi' hk).resolve_left (by omega)
    have p := line_inj (blocks a ha b hb) _ (join_lt hi hj) _ (join_lt hi' hk)
    dsimp only at p
    rw [get_map _ _ (join_lt hi hj), get_map _ _ (join_lt hi' hk), (split_join _ hj).1,
      (split_join _ hj).2, (split_join _ hk).1, (split_join _ hk).2] at p
    have pe := p (he.trans (hf.symm.trans he'))
    exact ⟨((split_join _ hj).1.symm.trans (congrArg (· / n) pe)).trans (split_join _ hk).1,
      ((split_join _ hj).2.symm.trans (congrArg (· % n) pe)).trans (split_join _ hk).2⟩

private theorem sound {x : Input} (hu : 3 * x.1 ≤ width x) (hf : SudokuFeasible (puzzle x)) :
    ExactCoverBy3SetsFeasible x := by
  have ht : 0 < width x := by unfold width; omega
  have le := side_le (width x)
  obtain ⟨r, c, hr, hc, h⟩ := read_ones (ht.trans_le le) (clue x) hf
  apply (indexed_iff x).mp
  refine read_cover hu r c (fun a ha b hb d hd => hr a (ha.trans_le le) b (hb.trans_le le)
    d (hd.trans_le le)) (fun b hb a ha d hd => hc b (hb.trans_le le) a (ha.trans_le le)
    d (hd.trans_le le)) ?_
  intro a ha b hb
  have ha' := ha.trans_le le
  have hb' := hb.trans_le le
  obtain ⟨hi, hj, he, -⟩ := h a ha' b hb'
  have hi' : r a b < width x := by
    by_contra hn
    have p := ((h a ha' _ hi).2.2.2 _ hi _ ha' (by simp [clue, hn])).1
    exact hn ((hr a ha' b hb' _ hi p.symm) ▸ hb)
  have hj' : c b a < width x := by
    by_contra hn
    have p := ((h _ hj b hb').2.2.2 _ hb' _ hj (by simp [clue, hn])).2
    exact hn ((hc b hb' a ha' _ hj p.symm) ▸ ha)
  refine ⟨hj', ?_⟩
  by_contra hn
  rw [clue, ite_eq_left ⟨ha, hb⟩, ite_eq_left ⟨hi', hj'⟩, ite_eq_right hn] at he
  have htag : 1 < tag (width x) a b (r a b) (c b a) :=
    Nat.succ_lt_succ (Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) ht))
  exact he.elim (fun e => by omega) htag.ne'

/-! ### From pointwise distinct digits to list permutations -/

private def InjSquare (n : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a < n, ∀ i < n, ∀ b < n, ∀ j < n, f a i = f b j → a = b ∧ i = j

private theorem line_perm {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ → ℕ)
    (hi : InjSquare n f) (hl : ∀ a < n, ∀ i < n, f a i < n * n) :
    ((List.range (n * n)).map fun r => f (r / n) (r % n) + 1).Perm (digitsOf n) := by
  let g (r : ℕ) := f (r / n) (r % n)
  have inj : InjBelow (n * n) g := by
    intro r hr s hs he
    obtain ⟨hd, hm⟩ := hi _ ((Nat.div_lt_iff_lt_mul hn).mpr hr) _ (Nat.mod_lt r hn)
      _ ((Nat.div_lt_iff_lt_mul hn).mpr hs) _ (Nat.mod_lt s hn) he
    calc
      r = r / n * n + r % n := (Nat.div_add_mod' r n).symm
      _ = s := by rw [hd, hm, Nat.div_add_mod']
  have hp := index_perm inj (fun r hr => hl _ ((Nat.div_lt_iff_lt_mul hn).mpr hr)
    _ (Nat.mod_lt _ hn))
  simpa only [List.map_map, Function.comp_def, digitsOf, g] using hp.map (· + 1)

private theorem realize {n : ℕ} (hn : 0 < n) (f d : Board)
    (bound : ∀ a b i j, d a b i j < n * n)
    (agree : ∀ a < n, ∀ b < n, ∀ i < n, ∀ j < n,
      f a b i j = 0 ∨ f a b i j = d a b i j + 1)
    (rows : ∀ a i, InjSquare n (fun b j => d a b i j))
    (cols : ∀ b j, InjSquare n (fun a i => d a b i j))
    (boxes : ∀ a b, a < n → b < n → InjSquare n (d a b)) :
    WellFormed (n, grid n f) ∧ SudokuFeasible (n, grid n f) := by
  let g : Board := fun a b i j => d a b i j + 1
  have div {r : ℕ} (hr : r < n * n) := (Nat.div_lt_iff_lt_mul hn).mpr hr
  refine ⟨⟨hn, by simp [grid], by simp [grid], ?_⟩,
    grid n g, by simp [grid], by simp [grid], ?_, ?_, ?_, ?_⟩
  · simp only [grid, List.forall_mem_map, List.mem_range]
    intro r hr c hc
    rcases agree _ (div hr) _ (div hc) _ (Nat.mod_lt r hn) _ (Nat.mod_lt c hn) with h | h
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact bound _ _ _ _
  · intro r hr c hc
    dsimp only [grid]
    rw [get_map _ _ hr, get_map _ _ hr, get_map _ _ hc, get_map _ _ hc]
    exact agree _ (div hr) _ (div hc) _ (Nat.mod_lt r hn) _ (Nat.mod_lt c hn)
  · intro r hr
    dsimp only [grid]
    rw [get_map _ _ hr]
    exact line_perm hn _ (rows _ _) (fun _ _ _ _ => bound _ _ _ _)
  · intro c hc
    refine Eq.mp (congrArg (fun l : List ℕ => l.Perm (digitsOf n)) ?_)
      (line_perm hn _ (cols (c / n) (c % n)) (fun _ _ _ _ => bound _ _ _ _))
    apply List.map_congr_left
    intro r hr
    dsimp only [grid]
    rw [get_map _ _ (List.mem_range.mp hr), get_map _ _ hc]
  · intro a ha b hb
    refine Eq.mp (congrArg (fun l : List ℕ => l.Perm (digitsOf n)) ?_)
      (line_perm hn _ (boxes a b ha hb) (fun _ _ _ _ => bound _ _ _ _))
    apply List.map_congr_left
    intro k hk
    exact (grid_entry g ha hb (div (List.mem_range.mp hk)) (Nat.mod_lt k hn)).symm

/-! ### A two-level Sudoku -/

private abbrev High (t : ℕ) := ZMod (t * t + 1)
private abbrev Axis (t : ℕ) := High t × ZMod t
private abbrev Shifts (t : ℕ) := ZMod t → Equiv.Perm (ZMod t)

section
variable {t : ℕ} [NeZero t]

private def coord (t : ℕ) (a : ℕ) : Axis t := (↑(a / t), ↑a)

private def serial (u : Axis t) := u.1.val * t + u.2.val

private theorem serial_lt (u : Axis t) : serial u < side t := by
  have h := Nat.mul_le_mul_right t u.1.val_lt
  rw [Nat.succ_mul] at h
  have := u.2.val_lt
  unfold serial side
  omega

private theorem serial_coord {a : ℕ} (ha : a < side t) : serial (coord t a) = a := by
  have h : a / t < t * t + 1 := (Nat.div_lt_iff_lt_mul (NeZero.pos t)).mpr ha
  rw [serial, coord, ZMod.val_natCast_of_lt h, ZMod.val_natCast, Nat.div_add_mod']

private theorem serial_inj : Function.Injective (serial (t := t)) := by
  intro u v h
  unfold serial at h
  have hu := split_join u.1.val u.2.val_lt
  rw [h] at hu
  have hv := split_join v.1.val v.2.val_lt
  exact Prod.ext (ZMod.val_injective _ (hu.1.symm.trans hv.1))
    (ZMod.val_injective _ (hu.2.symm.trans hv.2))

private theorem coord_inj {a b : ℕ} (ha : a < side t) (hb : b < side t)
    (e : coord t a = coord t b) : a = b :=
  ((serial_coord ha).symm.trans (congrArg serial e)).trans (serial_coord hb)

-- At either level, a symbol is a pair of differences from the opposite block indices.
private def diff {G : Type} [Sub G] (u v : G × G) := (u.2 - v.1, v.2 - u.1)

private theorem sameRow {G : Type} [AddCommGroup G] {u v w : G × G}
    (e : diff u v = diff u w) : v = w := by
  simpa [diff, Prod.ext_iff] using e

private theorem sameCol {G : Type} [AddCommGroup G] {u v w : G × G}
    (e : diff u w = diff v w) : u = v := by
  simpa [diff, Prod.ext_iff, and_comm] using e

private theorem sameBox {G : Type} [AddCommGroup G] {u v w z : G × G}
    (e : diff u v = diff w z) (hu : u.1 = w.1) (hv : v.1 = z.1) : u = w ∧ v = z := by
  simp only [diff, Prod.mk.injEq, hu, hv, sub_left_inj] at e
  exact ⟨Prod.ext hu e.1, Prod.ext hv e.2⟩

-- Give a low row (respectively column) a nonzero high label, using its actual index in
-- the active part. Inactive rows and columns do not undergo the initial reindexing.
private def label (p : Shifts t) (u : ZMod t × ZMod t) : High t :=
  ↑(u.1.val * t + (p u.1 u.2).val + 1)

private theorem label_val (p : Shifts t) (u : ZMod t × ZMod t) :
    (label p u).val = u.1.val * t + (p u.1 u.2).val + 1 :=
  ZMod.val_natCast_of_lt (Nat.succ_lt_succ (join_lt u.1.val_lt (p u.1 u.2).val_lt))

private theorem label_inj (p : Shifts t) : Function.Injective (label p) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have he := congrArg ZMod.val h
  simp only [label_val, Nat.succ_inj] at he
  have hu := split_join a.val (p a i).val_lt
  rw [he] at hu
  have hv := split_join b.val (p b j).val_lt
  have e := ZMod.val_injective _ (hu.1.symm.trans hv.1)
  subst b
  exact Prod.ext rfl ((p a).injective (ZMod.val_injective _ (hu.2.symm.trans hv.2)))

private abbrev Pair (G : Type) := G × G

-- First permute high symbols separately for each low cell. Then permute low symbols
-- separately for each resulting high symbol. The label determines which cell to normalize.
private def exchange (p q : Shifts t) (u v : Pair (ZMod t)) : Equiv.Perm (Pair (High t)) :=
  if diff u v = 0 then Equiv.refl _ else Equiv.swap 0 (label p u, label q v)

private noncomputable def normalize (p q : Shifts t) (h : Pair (High t)) :
    Equiv.Perm (Pair (ZMod t)) :=
  if h = 0 then Equiv.refl _ else
    Equiv.swap (diff (Function.invFun (label p) h.1) (Function.invFun (label q) h.2)) 0

private def number (h : Pair (High t)) (l : Pair (ZMod t)) :=
  serial (h.1, l.1) * side t + serial (h.2, l.2)

private theorem number_inj {h k : Pair (High t)} {l m : Pair (ZMod t)}
    (e : number h l = number k m) : h = k ∧ l = m := by
  have hu := split_join (serial (h.1, l.1)) (serial_lt (h.2, l.2))
  unfold number at e
  rw [e] at hu
  have hv := split_join (serial (k.1, m.1)) (serial_lt (k.2, m.2))
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (serial_inj (hu.1.symm.trans hv.1))
  obtain ⟨e₃, e₄⟩ := Prod.mk.inj (serial_inj (hu.2.symm.trans hv.2))
  exact ⟨Prod.ext e₁ e₃, Prod.ext e₂ e₄⟩

private noncomputable def symbol (p q : Shifts t) (u v : Pair (ZMod t)) (s : Pair (High t)) :=
  let h := exchange p q u v s
  number h (normalize p q h (diff u v))

private theorem symbol_eq {p q : Shifts t} {u v w z : Pair (ZMod t)} {s s' : Pair (High t)}
    (e : symbol p q u v s = symbol p q w z s') :
    diff u v = diff w z ∧ (u = w → v = z → s = s') := by
  obtain ⟨eh, el⟩ := number_inj e
  rw [eh] at el
  refine ⟨(normalize p q _).injective el, ?_⟩
  rintro rfl rfl
  exact (exchange p q u v).injective eh

omit [NeZero t] in
private theorem symbol_zero (p q : Shifts t) (u v : Pair (ZMod t)) (e : diff u v = 0) :
    symbol p q u v 0 = 0 := by
  simp [symbol, exchange, normalize, e, number, serial]

private theorem symbol_tag (p q : Shifts t) (u v : Pair (ZMod t)) (e : diff u v ≠ 0) :
    symbol p q u v 0 + 1 = tag t u.1.val v.1.val (p u.1 u.2).val (q v.1 v.2).val := by
  have hn : (label p u, label q v) ≠ (0 : Pair (High t)) := by
    intro he
    have h := congrArg (fun w : Pair (High t) => w.1.val) he
    simp [label_val] at h
  simp [symbol, exchange, e, normalize, hn, Function.leftInverse_invFun (label_inj p) u,
    Function.leftInverse_invFun (label_inj q) v, number, serial, label_val, tag]

private def top (t a i : ℕ) := ((coord t a).1, (coord t i).1)

private def low (p : Shifts t) (a i : ℕ) : Pair (ZMod t) :=
  (↑a, if top t a i = 0 then (p a).symm i else ↑i)

omit [NeZero t] in
private theorem top_zero {a i : ℕ} (ha : a < t) (hi : i < t) : top t a i = 0 := by
  simp [top, coord, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hi]

private theorem top_nonzero {a i : ℕ} (ha : a < side t) (hi : i < side t)
    (h : ¬(a < t ∧ i < t)) : top t a i ≠ 0 := by
  intro he
  have ea := serial_coord ha
  have ei := serial_coord hi
  unfold serial at ea ei
  rw [show (coord t a).1 = 0 from congrArg Prod.fst he, ZMod.val_zero, zero_mul,
    zero_add] at ea
  rw [show (coord t i).1 = 0 from congrArg Prod.snd he, ZMod.val_zero, zero_mul,
    zero_add] at ei
  exact h ⟨ea ▸ (coord t a).2.val_lt, ei ▸ (coord t i).2.val_lt⟩

private theorem recover {p : Shifts t} {a i b j : ℕ} (ha : a < side t) (hi : i < side t)
    (hb : b < side t) (hj : j < side t) (el : low p a i = low p b j)
    (eh : top t a i = top t b j) : a = b ∧ i = j := by
  have ea : (a : ZMod t) = b := congrArg Prod.fst el
  have ei : (i : ZMod t) = j := by
    have e := congrArg Prod.snd el
    simp only [low, ea, eh] at e
    split at e
    · exact (p b).symm.injective e
    · exact e
  have e₁ := congrArg Prod.fst eh
  have e₂ := congrArg Prod.snd eh
  exact ⟨coord_inj ha hb (Prod.ext e₁ ea), coord_inj hi hj (Prod.ext e₂ ei)⟩

private noncomputable def fill (p q : Shifts t) : Board := fun a b i j =>
  symbol p q (low p a i) (low q b j) (diff (top t a i) (top t b j))

private theorem fill_rows (p q : Shifts t) (a i : ℕ) :
    InjSquare (side t) (fun b j => fill p q a b i j) := by
  intro b hb j hj d hd k hk he
  obtain ⟨el, eh⟩ := symbol_eq he
  have h := sameRow el
  exact recover hb hj hd hk h (sameRow (eh rfl h))

private theorem fill_cols (p q : Shifts t) (b j : ℕ) :
    InjSquare (side t) (fun a i => fill p q a b i j) := by
  intro a ha i hi d hd k hk he
  obtain ⟨el, eh⟩ := symbol_eq he
  have h := sameCol el
  exact recover ha hi hd hk h (sameCol (eh h rfl))

private theorem fill_boxes (p q : Shifts t) (a b : ℕ) (ha : a < side t) (hb : b < side t) :
    InjSquare (side t) (fill p q a b) := by
  intro i hi j hj k hk l hl he
  obtain ⟨el, eh⟩ := symbol_eq he
  obtain ⟨h₁, h₂⟩ := sameBox el rfl rfl
  obtain ⟨e₁, e₂⟩ := sameBox (eh h₁ h₂) rfl rfl
  exact ⟨(recover ha hi ha hk h₁ e₁).2, (recover hb hj hb hl h₂ e₂).2⟩

private theorem outside (p q : Shifts t) {a b : ℕ} (ha : a < side t) (hb : b < side t)
    (h : ¬(a < t ∧ b < t)) : fill p q a b b a = 0 := by
  have e₁ := top_nonzero ha hb h
  have e₂ := top_nonzero hb ha (mt And.symm h)
  have eh : diff (top t a b) (top t b a) = 0 := by simp [top, diff]
  rw [fill, eh]
  apply symbol_zero
  simp [diff, low, e₁, e₂]

end

/-! ### Placing 1 from a cover -/

private def Fits (x : Input) (p q : Shifts (width x)) :=
  ∀ a b, allowed x a.val b.val (p a b).val (q b a).val = true

private theorem shifts {x : Input} (h : Indexed x) : ∃ p q, Fits x p q := by
  classical
  let t := width x
  have ht : 1 < t := by unfold t width; omega
  let : NeZero t := ⟨by omega⟩
  obtain ⟨take, h⟩ := h
  choose! owner ho using fun b hb => (h b hb).exists
  let p : Shifts t := fun a => if take a.val then Equiv.addRight 1 else Equiv.refl _
  let q : Shifts t := fun b => Equiv.swap (owner b.val : ZMod t) 0
  refine ⟨p, q, ?_⟩
  intro a b
  have hs : (b + 1 : ZMod t).val = (b.val + 1) % t := by
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have ne : (b + 1 : ZMod t).val ≠ b.val := by
    intro e
    have hz : (1 : ZMod t) = 0 := add_left_cancel
      ((ZMod.val_injective _ e).trans (add_zero b).symm)
    have := congrArg ZMod.val hz
    simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt ht] at this
  have ep : (p a b).val ≠ b.val ↔ take a.val := by
    by_cases ha : take a.val <;> simp [p, ha, ne]
  apply allowed_iff.mpr
  constructor
  · by_cases ha : take a.val
    · exact Or.inr (by simpa [p, ha] using hs)
    · exact Or.inl (by simp [p, ha]; rfl)
  intro hb
  rw [ep]
  have hl : owner b.val < t := hit_lt (ho _ hb).2
  have e : (q b a).val = 0 ↔ a.val = owner b.val := by
    have eq : q b (owner b.val) = 0 := Equiv.swap_apply_left ..
    constructor
    · intro hz
      have ea : a = (owner b.val : ZMod t) := (q b).injective
        (ZMod.val_injective _ (by rw [eq, ZMod.val_zero, hz]))
      rw [ea, ZMod.val_natCast_of_lt hl]
    · intro ea
      have ha : a = (owner b.val : ZMod t) := ZMod.val_injective _
        (ea.trans (ZMod.val_natCast_of_lt hl).symm)
      rw [ha, eq, ZMod.val_zero]
  exact e.trans ⟨fun he => he.symm ▸ ho _ hb, fun he => (h _ hb).unique he (ho _ hb)⟩

private theorem inner {x : Input} {p q : Shifts (width x)} (hp : Fits x p q) {a b i j : ℕ}
    (ha : a < width x) (hb : b < width x) (hi : i < width x) (hj : j < width x)
    (h : allowed x a b i j ≠ true) :
    fill p q a b i j + 1 = tag (width x) a b i j := by
  let : NeZero (width x) := ⟨by unfold width; omega⟩
  have eu : p a (low p a i).2 = i := by simp [low, top_zero ha hi]
  have ev : q b (low q b j).2 = j := by simp [low, top_zero hb hj]
  have ne : diff (low p a i) (low q b j) ≠ 0 := by
    intro e
    have e₁ : (low p a i).2 = b := sub_eq_zero.mp (congrArg Prod.fst e)
    have e₂ : (low q b j).2 = a := sub_eq_zero.mp (congrArg Prod.snd e)
    rw [e₁] at eu
    rw [e₂] at ev
    exact h (by simpa only [eu, ev, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb,
      ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using hp a b)
  rw [fill, top_zero ha hi, top_zero hb hj, show diff (0 : Pair (High (width x))) 0 = 0 by
    simp [diff], symbol_tag p q _ _ ne]
  change tag _ (a : ZMod (width x)).val (b : ZMod (width x)).val (p a (low p a i).2).val
    (q b (low q b j).2).val = _
  rw [eu, ev, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb,
    ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj]

private theorem complete {x : Input} (hf : ExactCoverBy3SetsFeasible x) :
    WellFormed (puzzle x) ∧ SudokuFeasible (puzzle x) := by
  obtain ⟨p, q, hp⟩ := shifts ((indexed_iff x).mpr hf)
  have ht : 0 < width x := by unfold width; omega
  let : NeZero (width x) := ⟨ht.ne'⟩
  refine realize (ht.trans_le (side_le _)) (clue x) (fill p q) ?_ ?_
    (fill_rows p q) (fill_cols p q) (fill_boxes p q)
  · intro a b i j
    unfold fill symbol number
    exact join_lt (serial_lt _) (serial_lt _)
  intro a ha b hb i hi j hj
  unfold clue
  split
  · rename_i h
    split
    · rename_i h'
      split
      · exact Or.inl rfl
      · rename_i hn
        exact Or.inr (inner hp h.1 h.2 h'.1 h'.2 hn).symm
    · exact Or.inl rfl
  · rename_i h
    split
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      exact Or.inr (by rw [outside p q ha hb h])
    · exact Or.inl rfl

/-! ### Rejecting bad inputs before the reduction -/

private def distinct (s : List ℕ) :=
  s.zipIdx.all fun p => s.zipIdx.all fun q =>
    !decide (p.1 = q.1) || decide (p.2 = q.2)

private theorem distinct_iff (s : List ℕ) : distinct s = true ↔ s.Nodup := by
  simp only [distinct, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h
    apply List.nodup_iff_injective_get.mpr
    intro i j he
    exact Fin.ext ((h (s.get i, i.val) (List.getElem?_eq_getElem i.isLt)
      (s.get j, j.val) (List.getElem?_eq_getElem j.isLt)).resolve_left (not_not.mpr he))
  · intro h p hp q hq
    obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp hq
    exact or_iff_not_imp_left.mpr fun he => h.getElem_inj_iff.mp
      (ei.trans ((not_not.mp he).trans ej.symm))

private def validInput (x : Input) :=
  !(decide (width x < 3 * x.1)) && x.2.all fun s =>
    decide (s.length = 3) && distinct s && s.all fun y => decide (y < 3 * x.1)

private theorem validInput_iff (x : Input) : validInput x = true ↔
    3 * x.1 ≤ width x ∧ ExactCoverBy3Sets.WellFormed x := by
  simp [validInput, distinct_iff, ExactCoverBy3Sets.WellFormed, and_assoc]

private def compile (x : Input) : SudokuInstance := if validInput x then puzzle x else (0, [])

private theorem correct (x : Input) :
    (ExactCoverBy3Sets.WellFormed x ∧ ExactCoverBy3SetsFeasible x) ↔
      WellFormed (compile x) ∧ SudokuFeasible (compile x) := by
  constructor
  · rintro ⟨hw, hf⟩
    rw [compile, ite_eq_left ((validInput_iff x).mpr ⟨universe_bound hw hf, hw⟩)]
    exact complete hf
  · unfold compile
    split
    · rename_i h
      have hv := (validInput_iff x).mp h
      exact fun e => ⟨hv.2, sound hv.1 e.2⟩
    · simp [WellFormed]

/-! ### Polynomial time, including the binary input size bound -/

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw (fun a => !p a) :=
  PolyRaw.boolOp (fun b _ => !b) hp (PolyRaw.const false)

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) : PolyRaw (fun a => (l a).any (p a)) := by
  let f (a : α) (b : β) := if p a b then [true] else []
  have h := PolyRaw.listFlatMap (f := f) hl
    (hp.ite (PolyRaw.const [true]) PolyRaw.nil)
  refine (((PolyRaw.const 0).pair (h.comp PolyRaw.length)).comp PolyRaw.natLt).congr fun a => ?_
  change decide (0 < ((l a).flatMap (f a)).length) = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.length_pos_iff, List.any_eq_true]
  rw [Ne, List.flatMap_eq_nil_iff]
  simp [f]

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) : PolyRaw (fun a => (l a).all (p a)) := by
  refine (rawNot (rawAny (p := fun a b => !p a b) hl (rawNot hp))).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a % g a) := (hf.pair hg).comp BinaryNatArith.natMod_raw

end

private theorem rawWidth : PolyRaw width :=
  ((PolyRaw.const 3).natMul (PolyRaw.snd.comp PolyRaw.length)).natAdd (PolyRaw.const 2)

private theorem rawDistinct : PolyRaw distinct := by
  unfold distinct
  apply rawAll PolyRaw.zipIdx
  apply rawAll (PolyRaw.fst.comp PolyRaw.zipIdx)
  exact PolyRaw.boolOp Bool.or
    (rawNot (rawEq (PolyRaw.fst.comp PolyRaw.snd_fst) PolyRaw.snd_fst))
    (rawEq (PolyRaw.fst.comp PolyRaw.snd_snd) PolyRaw.snd_snd)

private theorem rawValid : PolyRaw validInput := by
  have u : PolyRaw (fun x : Input => 3 * x.1) := (PolyRaw.const 3).natMul PolyRaw.fst
  unfold validInput
  apply PolyRaw.boolOp Bool.and (rawNot (rawLt rawWidth u))
  apply rawAll PolyRaw.snd
  apply PolyRaw.boolOp Bool.and
  · exact PolyRaw.boolOp Bool.and
      (rawEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)) (PolyRaw.snd.comp rawDistinct)
  · apply rawAll PolyRaw.snd
    exact rawLt PolyRaw.snd ((PolyRaw.fst.comp PolyRaw.fst).comp u)

private theorem rawHit {α : Type} [BitstringEncoding α] {x : α → Input} {a b : α → ℕ}
    (hx : PolyRaw x) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun z => hit (x z) (a z) (b z)) := by
  unfold hit
  apply rawAny ((hx.comp PolyRaw.snd).comp PolyRaw.zipIdx)
  apply PolyRaw.boolOp Bool.and (rawEq PolyRaw.snd_snd (PolyRaw.fst.comp ha))
  apply rawAny PolyRaw.snd_fst
  exact rawEq PolyRaw.snd ((PolyRaw.fst.comp PolyRaw.fst).comp hb)

private theorem rawSide {α : Type} [BitstringEncoding α] {t : α → ℕ} (ht : PolyRaw t) :
    PolyRaw (fun z => side (t z)) := ((ht.natMul ht).natAdd (PolyRaw.const 1)).natMul ht

private theorem rawClue {α : Type} [BitstringEncoding α] {x : α → Input} {a b i j : α → ℕ}
    (hx : PolyRaw x) (ha : PolyRaw a) (hb : PolyRaw b) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun z => clue (x z) (a z) (b z) (i z) (j z)) := by
  have ht := hx.comp rawWidth
  have one : PolyRaw (fun _ : α => (1 : ℕ)) := PolyRaw.const 1
  have zero : PolyRaw (fun _ : α => (0 : ℕ)) := PolyRaw.const 0
  have r := rawEq hi hb
  have c := PolyRaw.boolOp (· == ·) (rawEq hj zero)
    (PolyRaw.boolOp Bool.and (rawNot r) (rawHit hx ha hb))
  have within := rawLt hb ((PolyRaw.const 3).natMul (hx.comp PolyRaw.fst))
  have h : PolyRaw (fun z => allowed (x z) (a z) (b z) (i z) (j z)) := by
    simpa only [allowed, decide_eq_true_eq] using PolyRaw.boolOp Bool.and
      (PolyRaw.boolOp Bool.or r (rawEq hi (rawMod (hb.natAdd one) ht)))
      (within.ite c (PolyRaw.const true))
  have left := (((ha.natMul ht).natAdd hi).natAdd one).natMul ht
  have right := (((hb.natMul ht).natAdd hj).natAdd one).natMul ht
  have digit := (((left.natMul (rawSide ht)).natAdd right).natAdd one)
  have active := PolyRaw.boolOp Bool.and (rawLt ha ht) (rawLt hb ht)
  have localCell := PolyRaw.boolOp Bool.and (rawLt hi ht) (rawLt hj ht)
  have fixedCell := PolyRaw.boolOp Bool.and r (rawEq hj ha)
  simpa only [clue, tag, Bool.and_eq_true, decide_eq_true_eq] using
    active.ite (localCell.ite (h.ite zero digit) zero) (fixedCell.ite one zero)

-- The range uses the list length, never the value of the binary universe parameter.
private theorem rawIndices :
    PolyRaw (fun x : Input => List.range (side (width x) * side (width x))) := by
  let w : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 2
  let n := (w * w + 1) * w
  have hs := rawSide rawWidth
  refine PolyRaw.range (hs.natMul hs) (n * n) fun x => ?_
  have h : x.2.length ≤ (bitEncode x).length := by
    rw [PolyRaw.encode_prod, List.length_append]
    exact (PolyRaw.length_le_encode_list _).trans (Nat.le_add_left _ _)
  have hw : width x ≤ w.eval (bitEncode x).length := by
    simp [w, width, h]
  have hn : side (width x) ≤ n.eval (bitEncode x).length := by
    simp only [n, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hw hw) _) hw
  rw [Polynomial.eval_mul]
  exact Nat.mul_le_mul hn hn

private theorem rawPuzzle : PolyRaw puzzle := by
  have hs := rawSide rawWidth
  apply PolyRaw.pair hs
  unfold grid
  apply PolyRaw.listMap rawIndices
  apply PolyRaw.listMap (PolyRaw.fst.comp rawIndices)
  have hx : PolyRaw (fun z : (Input × ℕ) × ℕ => z.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hr : PolyRaw (fun z : (Input × ℕ) × ℕ => z.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have n := hx.comp hs
  exact rawClue hx (hr.natDiv n) (PolyRaw.snd.natDiv n) (rawMod hr n) (rawMod PolyRaw.snd n)

open FrameLoop in
private theorem reduction : Cslib.Complexity.PolyManyOneRed exactCoverBy3SetsDec sudokuDec := by
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_list polyDecodable_nat))
  have hg : PolyRaw compile := rawValid.ite rawPuzzle (PolyRaw.const (0, []))
  have hp := PolyRaw.decodeElim hc hd hg (0, [])
  refine ⟨_, IsPolyTime.comp hp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
    fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  cases h : bitDecode (α := Input) w with
  | none => simp [exactCoverBy3SetsDec, sudokuDec, h, WellFormed]
  | some x => simp [exactCoverBy3SetsDec, sudokuDec, h, correct]

/-- **SAT reduces to SUDOKU.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: T. Yato and T. Seta, "Complexity and completeness of
finding another solution and its application to puzzles" (2003). -/
public theorem satDec_polyManyOneRed_sudoku :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sudokuDec :=
  ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans reduction

end MetaMathlibExt.Complexity.NPComplete.Sudoku
