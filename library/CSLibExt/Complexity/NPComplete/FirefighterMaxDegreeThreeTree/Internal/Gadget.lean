/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.DenseSAT
public import Mathlib.Data.Set.Basic
import Mathlib.Tactic.SetLike

/-!
# Binary forests with prescribed subtree sizes
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction

open Cslib.Complexity.DenseSAT

inductive Tree where
  | nil
  | fork (l r : Tree)

open Tree

namespace Tree

@[simp] def wt : Tree → ℕ
  | nil => 0
  | fork l r => l.wt + r.wt + 1

@[simp] def rank : Tree → ℕ
  | nil => 0
  | fork _ r => r.rank + 1

@[simp] def down : Tree → Tree
  | nil => nil
  | fork _ r => r

end Tree

def leaf := fork nil nil

def delay : ℕ → Tree → Tree
  | 0, t => t
  | a + 1, t => fork nil (delay a t)

def path (a : ℕ) := delay a nil

@[simp] theorem wt_delay (a : ℕ) (t : Tree) : (delay a t).wt = t.wt + a := by
  induction a <;> simp [delay, *, Nat.add_assoc]

@[simp] theorem wt_path (a : ℕ) : (path a).wt = a := by simp [path]

-- The right-hand spine of q specifies the successive upper bounds, one per level.
@[simp] def Fits (q : Tree) : Tree → Prop
  | nil => True
  | fork l r => (fork l r).wt ≤ q.wt ∧ Fits q.down l ∧ Fits q.down r

-- The ranks of an antichain of nodes attaining the bounds; repeated ranks are allowed.
@[simp] def Offers (q : Tree) : Tree → Set ℕ → Prop
  | nil, s => s = ∅
  | fork l r, s => ((fork l r).wt = q.wt ∧ s = {q.rank}) ∨
      ∃ u v, Offers q.down l u ∧ Offers q.down r v ∧ s = u ∪ v

@[simp] def Pool (q : Tree) : List Tree → Set ℕ → Prop
  | [], s => s = ∅
  | t :: ts, s => ∃ u v, Offers q t u ∧ Pool q ts v ∧ s = u ∪ v

def Bounded (q : Tree) (ts : List Tree) := ∀ t ∈ ts, Fits q t

def Covers (q : Tree) (ts : List Tree) (e : Set ℕ) :=
  ∃ s, Pool q ts s ∧ ∀ i, 0 < i → i ≤ q.rank → i ∈ s ∨ i ∈ e

@[simp] def Clock : Tree → Prop
  | nil => True
  | fork l r => Clock r ∧ Fits r l ∧ (r = nil ∨ 0 < l.wt)

variable {q l r t : Tree} {s u v e : Set ℕ} {ts : List Tree}

theorem fits_le (h : Fits q t) : t.wt ≤ q.wt := by
  cases t with
  | nil => simp
  | fork a b => exact h.1

theorem Clock.self (h : Clock q) : Fits q q := by
  induction q with
  | nil => trivial
  | fork l r _ ih => exact ⟨le_rfl, h.2.1, ih h.1⟩

theorem Clock.down (h : Clock q) : Clock q.down := by
  cases q with
  | nil => trivial
  | fork a b => exact h.1

theorem Clock.rank_le (h : Clock q) : q.rank ≤ q.wt := by
  induction q with
  | nil => simp
  | fork a b _ ih => have := ih h.1; simp only [rank, wt]; omega

theorem Clock.rank_lt (h : Clock q) (hr : 1 < q.rank) : q.rank < q.wt := by
  cases q with
  | nil => simp at hr
  | fork a b =>
    have := Clock.rank_le (q := b) h.1
    rcases h.2.2 with hb | ha
    · subst b; simp at hr
    · simp only [rank, wt]; omega

theorem offers_empty (q t : Tree) : Offers q t ∅ := by
  induction t generalizing q with
  | nil => rfl
  | fork a b ia ib => exact .inr ⟨_, _, ia q.down, ib q.down, by simp⟩

theorem offers_own (hq : q ≠ nil) : Offers q q {q.rank} := by
  cases q with
  | nil => contradiction
  | fork a b => exact .inl ⟨rfl, rfl⟩

theorem offers_le (h : Offers q t s) {i : ℕ} (hi : i ∈ s) : i ≤ q.rank := by
  induction t generalizing q s with
  | nil => simp_all
  | fork a b ia ib =>
    rcases h with ⟨-, rfl⟩ | ⟨u, v, hu, hv, rfl⟩
    · exact le_of_eq hi
    have he : q.down.rank ≤ q.rank := by cases q <;> simp
    rcases hi with hi | hi
    · exact (ia hu hi).trans he
    · exact (ib hv hi).trans he

theorem pool_le (h : Pool q ts s) {i : ℕ} (hi : i ∈ s) : i ≤ q.rank := by
  induction ts generalizing s with
  | nil => simp_all
  | cons a b ih =>
    obtain ⟨u, v, hu, hv, rfl⟩ := h
    exact hi.elim (offers_le hu) (ih hv)

theorem offers_top (hq : q ≠ nil) (h : Offers q t s) (hi : q.rank ∈ s) :
    t.wt = q.wt ∧ s = {q.rank} := by
  have hl : q.down.rank < q.rank := by cases q <;> simp_all
  cases t with
  | nil => simp_all
  | fork a b =>
    rcases h with h | ⟨u, v, hu, hv, rfl⟩
    · exact h
    exact absurd (hi.elim (offers_le hu) (offers_le hv)) (not_le.mpr hl)

theorem prepend (h : t.wt + 1 < q.wt) : Offers q (fork nil t) s ↔ Offers q.down t s := by
  simp only [Offers, wt, zero_add, ne_of_lt h, false_and, false_or]
  simp

theorem short_pool (h : ∀ t ∈ ts, t.wt + 1 < q.wt) :
    Pool q (ts.map (fork nil)) s ↔ Pool q.down ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons a b ih =>
    simp only [List.map_cons, Pool, prepend (h a (by simp)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem Bounded.lift (h : Bounded r ts) (hl : 0 < l.wt) :
    Bounded (fork l r) (ts.map (fork nil)) := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have := fits_le (h t ht)
  exact ⟨by simp only [wt]; omega, trivial, h t ht⟩

theorem lift_iff (h : Bounded r ts) (hl : 0 < l.wt) :
    Pool (fork l r) (ts.map (fork nil)) s ↔ Pool r ts s := by
  apply short_pool (q := fork l r)
  intro t ht
  have := fits_le (h t ht)
  simp only [wt]; omega

-- A subtree with one maximal set of offered ranks, disregarding the very last slot.
structure Profile (q t : Tree) (s : Set ℕ) : Prop where
  fits : Fits q t
  can : Offers q t s
  only : ∀ v, Offers q t v → ∀ i ∈ v, i ∈ s ∨ i = 1

theorem empty_profile (q : Tree) : Profile q nil ∅ := by
  exact ⟨trivial, rfl, fun v hv i hi => by simp_all⟩

theorem Profile.fork_of (hl : Profile q.down l u) (hr : Profile q.down r v)
    (h : (fork l r).wt ≤ q.wt) (he : (fork l r).wt = q.wt → q.rank = 1) :
    Profile q (fork l r) (u ∪ v) := by
  refine ⟨⟨h, hl.fits, hr.fits⟩, .inr ⟨_, _, hl.can, hr.can, rfl⟩, ?_⟩
  rintro _ (⟨hw, rfl⟩ | ⟨x, y, hx, hy, rfl⟩) i hi
  · exact .inr ((show i = q.rank from hi).trans (he hw))
  rcases hi with hi | hi
  · exact (hl.only x hx i hi).imp_left Or.inl
  · exact (hr.only y hy i hi).imp_left Or.inr

theorem Profile.pad (h : Profile q.down t s) (hw : t.wt + 1 < q.wt) :
    Profile q (fork nil t) s := by
  have lt : (fork nil t).wt < q.wt := by simpa using hw
  simpa only [Set.empty_union] using Profile.fork_of (q := q) (empty_profile _) h lt.le
    (fun he => absurd he (ne_of_lt lt))

theorem path_profile (h : Clock q) {a : ℕ} (ha : a ≤ q.rank) : Profile q (path a) ∅ := by
  induction a generalizing q with
  | zero => exact empty_profile _
  | succ a ih =>
    have hd : a ≤ q.down.rank := by cases q <;> simp_all
    have hp := ih h.down hd
    have le : (fork nil (path a)).wt ≤ q.wt := by simpa using ha.trans h.rank_le
    have he : (fork nil (path a)).wt = q.wt → q.rank = 1 := by
      intro he
      simp only [wt, wt_path] at he
      by_contra hn
      have := h.rank_lt (by omega)
      omega
    change Profile q (fork nil (path a)) ∅
    simpa only [Set.empty_union] using Profile.fork_of (q := q) (empty_profile _) hp le he

def skip : ℕ → Tree → Tree
  | 0, q => q
  | a + 1, q => skip a q.down

theorem skip_add (a b : ℕ) (q : Tree) : skip (a + b) q = skip b (skip a q) := by
  induction a generalizing q with
  | zero => simp [skip]
  | succ a ih => rw [Nat.succ_add, skip, skip, ih]

theorem delayed {a : ℕ} (hq : Clock q) (hne : skip a q ≠ nil)
    (hp : Profile (skip a q) t s) : Profile q (delay a t) s := by
  induction a generalizing q with
  | zero => exact hp
  | succ a ih =>
    have hp' := ih hq.down hne hp
    have hr : q.down ≠ nil := by
      intro he
      rw [skip, he] at hne
      have hz : skip a nil = nil := by clear hne hp' hp ih; induction a <;> simp [skip, *]
      exact hne hz
    have := fits_le hp'.fits
    rw [delay]
    apply hp'.pad
    cases q with
    | nil => contradiction
    | fork x y =>
      have : 0 < x.wt := hq.2.2.resolve_left hr
      simp only [down, wt] at *; omega

/-! ### Clause slots -/

def low : ℕ → Tree
  | 0 => leaf
  | k + 1 => fork leaf (low k)

@[simp] theorem low_rank (k : ℕ) : (low k).rank = k + 1 := by
  induction k <;> simp [low, leaf, *]

@[simp] theorem low_wt (k : ℕ) : (low k).wt = 2 * k + 1 := by
  induction k <;> simp [low, leaf, *]; omega

theorem low_ne (k : ℕ) : low k ≠ nil := by cases k <;> simp [low, leaf]

theorem low_clock (k : ℕ) : Clock (low k) := by
  induction k with
  | zero => simp [low, leaf]
  | succ k ih => exact ⟨ih, by simp [leaf], .inr (by simp [leaf])⟩

def marker (k : ℕ) (b : Bool) := fork (path (k + 1)) (path (if b then k + 1 else k))

def trigger (k : ℕ) (b : Bool) := fork (marker k b) (if b then nil else leaf)

def mark (k : ℕ) (b : Bool) : Set ℕ := if b then {k + 2} else ∅

@[simp] theorem trigger_wt (k : ℕ) (b : Bool) : (trigger k b).wt = 2 * k + 4 := by
  cases b <;> simp [trigger, marker, leaf] <;> omega

theorem marker_profile (k : ℕ) (b : Bool) :
    Profile (low (k + 1)) (marker k b) (mark k b) := by
  have hp : Profile (low k) (path (k + 1)) ∅ := path_profile (low_clock k) (by simp)
  cases b with
  | false =>
    have hr : Profile (low k) (path k) ∅ := path_profile (low_clock k) (by simp)
    have lt : (marker k false).wt < (low (k + 1)).wt := by simp [marker]; omega
    have h := Profile.fork_of (q := low (k + 1)) hp hr lt.le (fun e => absurd e (ne_of_lt lt))
    simpa [mark, marker] using h
  | true =>
    have eq : (marker k true).wt = (low (k + 1)).wt := by simp [marker]; omega
    have mk : mark k true = {(low (k + 1)).rank} := by simp [mark]
    refine ⟨⟨eq.le, hp.fits, hp.fits⟩, .inl ⟨eq, mk⟩, ?_⟩
    rintro _ (⟨-, rfl⟩ | ⟨u, v, hu, hv, rfl⟩) i hi
    · exact .inl (mk.symm ▸ hi)
    rcases hi with hi | hi
    · exact .inr ((hp.only u hu i hi).resolve_left (by simp))
    · exact .inr ((hp.only v hv i hi).resolve_left (by simp))

theorem trigger_profile (k : ℕ) (b : Bool) :
    Profile (low (k + 2)) (trigger k b) (mark k b) := by
  have h : Profile (low (k + 1)) (if b then nil else leaf) ∅ := by
    split
    · exact empty_profile _
    · exact path_profile (a := 1) (low_clock _) (by simp)
  have hw : (trigger k b).wt < (low (k + 2)).wt := by simp; omega
  have ht := Profile.fork_of (q := low (k + 2)) (marker_profile k b) h hw.le
    (fun e => absurd e (ne_of_lt hw))
  simpa only [Set.union_empty, trigger] using ht

/-! ### The fan-out before the clause slots -/

def top (m : ℕ) : ℕ → Tree
  | 0 => low (m + 2)
  | k + 1 => fork (delay m (trigger k true)) (top m k)

@[simp] theorem top_rank (m k : ℕ) : (top m k).rank = m + 3 + k := by
  induction k <;> simp [top, *, Nat.add_assoc]

theorem skip_low (a b : ℕ) : skip a (low (b + a)) = low b := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem skip_top (m k : ℕ) : skip k (top m k) = low (m + 2) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [top, skip, down, ih]

theorem payload_profile {m k : ℕ} (hk : k ≤ m) (hc : Clock (top m k)) (b : Bool) :
    Profile (top m k) (delay m (trigger k b)) (mark k b) := by
  have hs : skip m (top m k) = low (k + 2) := by
    calc skip m (top m k) = skip (k + (m - k)) (top m k) := by rw [Nat.add_sub_of_le hk]
         _ = skip (m - k) (low (k + 2 + (m - k))) := by
           rw [skip_add, skip_top, show k + 2 + (m - k) = m + 2 by omega]
         _ = _ := skip_low _ _
  apply delayed hc
  · rw [hs]; exact low_ne _
  · rw [hs]; exact trigger_profile _ _

theorem top_clock {m k : ℕ} (hk : k ≤ m) : Clock (top m k) := by
  induction k with
  | zero => exact low_clock _
  | succ k ih =>
    have h := ih (by omega)
    exact ⟨h, (payload_profile (by omega) h true).fits, .inr (by simp)⟩

def occ (c : Clause) (i : ℕ) (b : Bool) := decide (c[i]? = some (some b))

def hits (i : ℕ) (b : Bool) : CNF → Set ℕ
  | [] => ∅
  | c :: cs => mark cs.length (occ c i b) ∪ hits i b cs

def arms (m i : ℕ) (b : Bool) : CNF → Tree
  | [] => fork (path (m + 1)) (path (m + 1))
  | c :: cs => fork (delay m (trigger cs.length (occ c i b))) (arms m i b cs)

theorem arms_wt (m i : ℕ) (b : Bool) (cs : CNF) :
    (arms m i b cs).wt + 2 = (top m cs.length).wt := by
  induction cs with
  | nil => simp [arms, top]; omega
  | cons c cs ih => simp [arms, top]; omega

theorem arms_profile (m i : ℕ) (b : Bool) (cs : CNF) (h : cs.length ≤ m) :
    Profile (top m cs.length) (arms m i b cs) (hits i b cs) := by
  have lt : (arms m i b cs).wt < (top m cs.length).wt := by
    have := arms_wt m i b cs; omega
  induction cs with
  | nil =>
    have hp : Profile (low (m + 1)) (path (m + 1)) ∅ := path_profile (low_clock _) (by simp)
    have hh := Profile.fork_of (q := top m 0) hp hp lt.le (fun e => absurd e (ne_of_lt lt))
    simpa only [Set.empty_union, arms, hits, List.length_nil] using hh
  | cons c cs ih =>
    have hh : cs.length ≤ m := by simp at h; omega
    have hl := payload_profile hh (top_clock hh) (occ c i b)
    have hr := ih hh (by have := arms_wt m i b cs; omega)
    exact Profile.fork_of (q := top m (cs.length + 1)) hl hr lt.le
      (fun e => absurd e (ne_of_lt lt))

/-! ### Variable slots -/

def mainClock (m : ℕ) : ℕ → Tree
  | 0 => top m m
  | n + 1 => fork leaf (mainClock m n)

@[simp] theorem main_rank (m n : ℕ) : (mainClock m n).rank = m + 3 + m + n := by
  induction n <;> simp [mainClock, *, Nat.add_assoc]

@[simp] theorem main_wt (m n : ℕ) : (mainClock m n).wt = (top m m).wt + 2 * n := by
  induction n <;> simp [mainClock, leaf, *]; omega

theorem main_ne (m n : ℕ) : mainClock m n ≠ nil := by
  intro h
  have := main_rank m n; rw [h, rank] at this; omega

theorem main_clock (m n : ℕ) : Clock (mainClock m n) := by
  induction n with
  | zero => exact top_clock le_rfl
  | succ n ih =>
    have h := ih.rank_le
    rw [main_rank] at h
    exact ⟨ih, ⟨by simp only [wt]; omega, trivial, trivial⟩, .inr (by simp [leaf])⟩

theorem skip_main (m n : ℕ) : skip n (mainClock m n) = top m m := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def literal (cs : CNF) (i : ℕ) (b : Bool) :=
  fork (delay i (arms cs.length i b cs)) (path (i + 3))

theorem literal_wt (cs : CNF) (i : ℕ) (b : Bool) :
    (literal cs i b).wt = (mainClock cs.length (i + 1)).wt := by
  have := arms_wt cs.length i b cs
  simp only [literal, wt, wt_delay, wt_path, main_wt]; omega

theorem lit_left (cs : CNF) (i : ℕ) (b : Bool) :
    Profile (mainClock cs.length i) (delay i (arms cs.length i b cs)) (hits i b cs) := by
  apply delayed (main_clock _ _)
  · rw [skip_main]; exact main_ne _ 0
  · rw [skip_main]; exact arms_profile _ _ _ _ le_rfl

theorem lit_right (m i : ℕ) : Profile (mainClock m i) (path (i + 3)) ∅ :=
  path_profile (main_clock _ _) (by simp; omega)

theorem lit_fits (cs : CNF) (i : ℕ) (b : Bool) :
    Fits (mainClock cs.length (i + 1)) (literal cs i b) :=
  ⟨(literal_wt _ _ _).le, (lit_left _ _ _).fits, (lit_right _ _).fits⟩

theorem lit_take (cs : CNF) (i : ℕ) (b : Bool) :
    Offers (mainClock cs.length (i + 1)) (literal cs i b) {(mainClock cs.length (i + 1)).rank} :=
  .inl ⟨literal_wt _ _ _, rfl⟩

theorem lit_pass (cs : CNF) (i : ℕ) (b : Bool) :
    Offers (mainClock cs.length (i + 1)) (literal cs i b) (hits i b cs) :=
  .inr ⟨_, _, (lit_left _ _ _).can, (lit_right _ _).can, (Set.union_empty _).symm⟩

theorem lit_only {cs : CNF} {i j : ℕ} {b : Bool}
    (h : Offers (mainClock cs.length (i + 1)) (literal cs i b) s)
    (hj : j ∈ s) (hl : j ≤ (mainClock cs.length i).rank) : j ∈ hits i b cs ∨ j = 1 := by
  rcases h with ⟨-, rfl⟩ | ⟨u, v, hu, hv, rfl⟩
  · have he : j = (mainClock cs.length i).rank + 1 := hj
    omega
  rcases hj with hj | hj
  · exact (lit_left cs i b).only u hu j hj
  · exact .inr (((lit_right cs.length i).only v hv j hj).resolve_left (by simp))

/-! ### The forest of literals and dummies -/

def addSlot (q : Tree) (ts : List Tree) := q :: ts.map (fork nil)

theorem addSlot_bound (hq : Clock (fork l r)) (hr : r ≠ nil) (h : Bounded r ts) :
    Bounded (fork l r) (addSlot (fork l r) ts) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hq.self
  · exact h.lift (hq.2.2.resolve_left hr) x hx

theorem addSlot_iff (h : Bounded r ts) (hl : 0 < l.wt) (he : r.rank + 1 ∉ e) :
    Covers (fork l r) (addSlot (fork l r) ts) e ↔ Covers r ts e := by
  simp only [Covers, addSlot, Pool, lift_iff h hl, rank]
  constructor
  · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, hh⟩
    have hw := (hh _ (Nat.succ_pos _) le_rfl).resolve_right he
    have htop := (offers_top (by simp) hu (hw.resolve_right (fun h => by
      have := pool_le hv h; omega))).2
    refine ⟨v, hv, fun i hi hi' => ?_⟩
    rcases hh i hi (by omega) with (hu | hv) | h
    · rw [htop, rank, Set.mem_singleton_iff] at hu; omega
    · exact .inl hv
    · exact .inr h
  · rintro ⟨v, hv, h⟩
    refine ⟨_, ⟨_, _, offers_own (by simp), hv, rfl⟩, fun i hi hi' => ?_⟩
    rcases Nat.eq_or_lt_of_le hi' with rfl | hl'
    · exact .inl (.inl rfl)
    · exact (h i hi (by omega)).imp_left Or.inr

def dummies (m : ℕ) : ℕ → List Tree
  | 0 => addSlot (low (m + 2)) (addSlot (low (m + 1)) [path (m + 1)])
  | k + 1 => addSlot (top m (k + 1)) (dummies m k)

theorem top_ne (m k : ℕ) : top m k ≠ nil := by
  intro h; have := top_rank m k; rw [h, rank] at this; omega

theorem tail_bound (m : ℕ) : Bounded (low m) [path (m + 1)] := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact (path_profile (low_clock _) (by simp)).fits

theorem first_bound (m : ℕ) : Bounded (low (m + 1)) (addSlot (low (m + 1)) [path (m + 1)]) :=
  addSlot_bound (low_clock (m + 1)) (low_ne m) (tail_bound m)

theorem dummies_bound (m k : ℕ) (hk : k ≤ m) : Bounded (top m k) (dummies m k) := by
  induction k with
  | zero => exact addSlot_bound (low_clock (m + 2)) (low_ne (m + 1)) (first_bound m)
  | succ k ih => exact addSlot_bound (top_clock hk) (top_ne m k) (ih (by omega))

theorem tail_offer (m : ℕ) : Offers (low m) (path (m + 1)) {1} := by
  induction m with
  | zero => exact offers_own (low_ne 0)
  | succ m ih => exact .inr ⟨_, _, rfl, ih, (Set.empty_union _).symm⟩

def Extra (m : ℕ) (e : Set ℕ) := ∀ j ∈ e, j ≤ m + 1

theorem dummies_iff {m k : ℕ} (hk : k ≤ m) (he : Extra m e) :
    Covers (top m k) (dummies m k) e ↔ ∀ j, 1 < j → j ≤ m + 1 → j ∈ e := by
  induction k with
  | zero =>
    have h1 := addSlot_iff (tail_bound m) (l := leaf) (by simp [leaf])
      (e := e) (fun h => by have := he _ h; rw [low_rank] at this; omega)
    have h2 := addSlot_iff (first_bound m) (l := leaf) (by simp [leaf])
      (e := e) (fun h => by have := he _ h; rw [low_rank] at this; omega)
    refine h2.trans (h1.trans ?_)
    constructor
    · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, h⟩ j hj hj'
      rcases h j (by omega) (by simpa using hj') with (h | h) | h
      · have hp : Profile (low m) (path (m + 1)) ∅ := path_profile (low_clock _) (by simp)
        have := (hp.only _ hu j h).resolve_left (by simp); omega
      · simp_all
      · exact h
    · intro h
      refine ⟨{1}, ⟨_, ∅, tail_offer m, rfl, by simp⟩, fun j hj hj' => ?_⟩
      rw [low_rank] at hj'
      by_cases he : j = 1
      · exact .inl he
      · exact .inr (h j (by omega) hj')
  | succ k ih =>
    have hb := dummies_bound m k (by omega)
    exact (addSlot_iff hb (l := delay m (trigger k true)) (by simp)
      (fun h => by have := he _ h; rw [top_rank] at this; omega)).trans (ih (by omega))

def forest (cs : CNF) : ℕ → List Tree
  | 0 => dummies cs.length cs.length
  | n + 1 => literal cs n true :: literal cs n false :: (forest cs n).map (fork nil)

theorem forest_bound (cs : CNF) (n : ℕ) : Bounded (mainClock cs.length n) (forest cs n) := by
  induction n with
  | zero => exact dummies_bound _ _ le_rfl
  | succ n ih =>
    intro t ht
    rw [forest, List.mem_cons, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact lit_fits _ _ _
    · exact lit_fits _ _ _
    · exact ih.lift (l := leaf) (by simp [leaf]) _ ht

theorem hits_bound (cs : CNF) (i : ℕ) (b : Bool) : Extra cs.length (hits i b cs) := by
  induction cs with
  | nil => simp [Extra, hits]
  | cons c cs ih =>
    intro j hj
    rw [hits] at hj
    rcases hj with h | h
    · simp [mark] at h; simp [h.2]
    · have := ih j h; simp only [List.length_cons]; omega

def extend (e : Set ℕ) (cs : CNF) (n : ℕ) (b : Bool) := e ∪ hits n b cs ∪ {1}

theorem extend_bound {cs : CNF} {n : ℕ} {b : Bool} (he : Extra cs.length e) :
    Extra cs.length (extend e cs n b) := by
  rintro j ((h | h) | h)
  · exact he j h
  · exact hits_bound _ _ _ j h
  · have : j = 1 := h; omega

theorem forest_step {cs : CNF} {n : ℕ} (he : Extra cs.length e) :
    (Covers (mainClock cs.length (n + 1)) (forest cs (n + 1)) e →
      ∃ b, Covers (mainClock cs.length n) (forest cs n) (extend e cs n b)) ∧
    ((∃ b, Covers (mainClock cs.length n) (forest cs n) (e ∪ hits n b cs)) →
      Covers (mainClock cs.length (n + 1)) (forest cs (n + 1)) e) := by
  let q := mainClock cs.length n
  have eq : q.rank = (mainClock cs.length n).rank := rfl
  have hm : mainClock cs.length (n + 1) = fork leaf q := rfl
  have lift' (s : Set ℕ) : Pool (fork leaf q) ((forest cs n).map (fork nil)) s ↔
      Pool q (forest cs n) s := lift_iff (forest_bound cs n) (by simp [leaf])
  constructor
  · rintro ⟨s, hs, hc⟩
    rw [forest, hm] at hs
    obtain ⟨u, _, hu, ⟨v, w, hv, hw, rfl⟩, rfl⟩ := hs
    have hpool := (lift' _).mp hw
    have hq : cs.length + 1 < q.rank + 1 := by simp [q]; omega
    have ht : q.rank + 1 ∈ u ∨ q.rank + 1 ∈ v := by
      rcases hc (q.rank + 1) (by omega) le_rfl with (h | h | h) | h
      · exact .inl h
      · exact .inr h
      · have := pool_le hpool h; omega
      · have := he _ h; omega
    rcases ht with ht | ht
    · have hu' := (offers_top (by simp) hu ht).2
      refine ⟨false, w, hpool, fun j hj hj' => ?_⟩
      rcases hc j hj (by rw [hm, rank]; omega) with (h | h | h) | h
      · rw [hu', rank, Set.mem_singleton_iff] at h; omega
      · exact .inr ((lit_only (cs := cs) (i := n) hv h hj').imp_left Or.inr)
      · exact .inl h
      · exact .inr (.inl (.inl h))
    · have hv' := (offers_top (by simp) hv ht).2
      refine ⟨true, w, hpool, fun j hj hj' => ?_⟩
      rcases hc j hj (by rw [hm, rank]; omega) with (h | h | h) | h
      · exact .inr ((lit_only (cs := cs) (i := n) hu h hj').imp_left Or.inr)
      · rw [hv', rank, Set.mem_singleton_iff] at h; omega
      · exact .inl h
      · exact .inr (.inl (.inl h))
  · rintro ⟨b, s, hs, hc⟩
    have hs' := (lift' s).mpr hs
    have hh : Pool (fork leaf q) (forest cs (n + 1)) ({q.rank + 1} ∪ (hits n b cs ∪ s)) := by
      cases b with
      | false => exact ⟨_, _, lit_take cs n true, ⟨_, _, lit_pass cs n false, hs', rfl⟩, rfl⟩
      | true => exact ⟨_, _, lit_pass cs n true, ⟨_, _, lit_take cs n false, hs', rfl⟩,
          Set.union_left_comm _ _ _⟩
    refine ⟨_, hh, fun j hj hj' => ?_⟩
    rw [hm, rank] at hj'
    rcases Nat.eq_or_lt_of_le hj' with rfl | hj'
    · exact .inl (.inl rfl)
    rcases hc j hj (by omega) with h | h | h
    · exact .inl (.inr (.inr h))
    · exact .inr h
    · exact .inl (.inr (.inl h))

theorem forest_iff {cs : CNF} (n : ℕ) (he : Extra cs.length e) :
    Covers (mainClock cs.length n) (forest cs n) e ↔
      ∃ a : ℕ → Bool, ∀ j, 1 < j → j ≤ cs.length + 1 →
        j ∈ e ∨ ∃ i < n, j ∈ hits i (a i) cs := by
  induction n generalizing e with
  | zero =>
    rw [forest, mainClock, dummies_iff le_rfl he]
    simp
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨b, hb⟩ := (forest_step (n := n) he).1 h
      obtain ⟨a, ha⟩ := (ih (extend_bound he)).mp hb
      refine ⟨fun i => if i = n then b else a i, fun j hj hj' => ?_⟩
      rcases ha j hj hj' with (h | h) | ⟨i, hi, h⟩
      · rcases h with h | h
        · exact .inl h
        · exact .inr ⟨n, by omega, by simpa using h⟩
      · exact absurd (show j = 1 from h) (ne_of_gt hj)
      · exact .inr ⟨i, by omega, by simpa [ne_of_lt hi] using h⟩
    · rintro ⟨a, ha⟩
      apply (forest_step he).2
      have hex : Extra cs.length (e ∪ hits n (a n) cs) :=
        fun j hj => hj.elim (he j) (hits_bound _ _ _ j)
      refine ⟨a n, (ih hex).mpr ⟨a, fun j hj hj' => ?_⟩⟩
      rcases ha j hj hj' with h | ⟨i, hi, h⟩
      · exact .inl (.inl h)
      · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hi'
        · exact .inl (.inr h)
        · exact .inr ⟨i, hi', h⟩

theorem hits_head {c : Clause} {cs : CNF} {i : ℕ} {b : Bool} :
    cs.length + 2 ∈ hits i b (c :: cs) ↔ c[i]? = some (some b) := by
  have hn : cs.length + 2 ∉ hits i b cs := fun h => by have := hits_bound cs i b _ h; omega
  simp [hits, mark, hn, occ]

theorem hits_tail {c : Clause} {cs : CNF} {i j : ℕ} {b : Bool} (h : j ≤ cs.length + 1) :
    j ∈ hits i b (c :: cs) ↔ j ∈ hits i b cs := by
  simp [hits, mark, show j ≠ cs.length + 2 by omega]

theorem all_hits_iff (cs : CNF) (n : ℕ) (a : ℕ → Bool) :
    (∀ j, 1 < j → j ≤ cs.length + 1 → ∃ i < n, j ∈ hits i (a i) cs) ↔
      ∀ c ∈ cs, ∃ i < n, c[i]? = some (some (a i)) := by
  induction cs with
  | nil => simp; omega
  | cons c cs ih =>
    rw [List.forall_mem_cons, ← ih, List.length_cons]
    constructor
    · intro h
      obtain ⟨i, hi, hw⟩ := h _ (by omega) le_rfl
      refine ⟨⟨i, hi, hits_head.mp hw⟩, fun j hj hl => ?_⟩
      obtain ⟨i, hi, hw⟩ := h j hj (by omega)
      exact ⟨i, hi, (hits_tail hl).mp hw⟩
    · rintro ⟨⟨i, hi, hw⟩, ht⟩ j hj hl
      rcases Nat.eq_or_lt_of_le hl with rfl | hl'
      · exact ⟨i, hi, hits_head.mpr hw⟩
      · obtain ⟨i, hi, hw⟩ := ht j hj (by omega)
        exact ⟨i, hi, (hits_tail (by omega)).mpr hw⟩

theorem forest_sat (w : List Bool) :
    Covers (mainClock (decodeCNF w).length w.length) (forest (decodeCNF w) w.length) ∅ ↔
      SAT w := by
  rw [forest_iff _ (by simp [Extra])]
  simp only [Set.notMem_empty, false_or, all_hits_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn (fun i : Fin w.length => a i), fun c hc => ?_⟩
    obtain ⟨i, hi, hw⟩ := ha c hc
    exact ⟨i, a i, hw, by simp [hi]⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a[i]?.getD false, fun c hc => ?_⟩
    obtain ⟨i, b, hi, hb⟩ := ha c hc
    have h := length_le_of_mem_decodeAux w [] c hc
    have hic := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨i, by simp at h; omega, by simp [hb, hi]⟩

/-! ### Distribution to an arbitrary number of branches -/

def pairUp : List Tree → List Tree
  | [] => []
  | [a] => [fork a nil]
  | a :: b :: ts => fork a b :: pairUp ts

theorem length_pairUp (ts : List Tree) : (pairUp ts).length = (ts.length + 1)/2 := by
  induction ts using pairUp.induct with
  | case1 | case2 => simp [pairUp]
  | case3 a b ts ih => simp only [pairUp, List.length_cons, ih]; omega

def Light (q : Tree) (ts : List Tree) := ∀ t ∈ ts, Fits q t ∧ t.wt < q.wt

theorem Light.bound (h : Light q ts) : Bounded q ts := fun t ht => (h t ht).1

theorem Light.tail {a : Tree} (h : Light q (a :: ts)) : Light q ts :=
  fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem combine {a b : Tree} (ha : Fits q a) (hb : Fits q b) (hs : a.wt + b.wt < q.wt + q.wt) :
    Fits (fork q q) (fork a b) ∧ (fork a b).wt < (fork q q).wt :=
  ⟨⟨Nat.succ_le_succ hs.le, ha, hb⟩, Nat.succ_lt_succ hs⟩

theorem Light.pair (h : Light q ts) : Light (fork q q) (pairUp ts) := by
  induction ts using pairUp.induct with
  | case1 => simp [Light, pairUp]
  | case2 a =>
    obtain ⟨ha, hlt⟩ := h a (by simp)
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact combine ha trivial (by simp; omega)
  | case3 a b ts ih =>
    obtain ⟨ha, hla⟩ := h a (by simp)
    obtain ⟨hb, hlb⟩ := h b (by simp)
    intro t ht
    rw [pairUp, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact combine ha hb (by omega)
    · exact ih h.tail.tail t ht

theorem pool_combine {a b : Tree} {ys : List Tree} (hs : a.wt + b.wt < q.wt + q.wt)
    (he : ∀ s, Pool (fork q q) ys s ↔ Pool q ts s) :
    Pool (fork q q) (fork a b :: ys) s ↔ Pool q (a :: b :: ts) s := by
  have hn : a.wt + b.wt + 1 ≠ q.wt + q.wt + 1 := by omega
  simp only [Pool, Offers, down, wt, hn, false_and, false_or, he]
  constructor
  · rintro ⟨_, z, ⟨x, y, hx, hy, rfl⟩, hz, rfl⟩
    exact ⟨x, _, hx, ⟨y, z, hy, hz, rfl⟩, Set.union_assoc _ _ _⟩
  · rintro ⟨x, _, hx, ⟨y, z, hy, hz, rfl⟩, rfl⟩
    exact ⟨_, z, ⟨x, y, hx, hy, rfl⟩, hz, (Set.union_assoc _ _ _).symm⟩

theorem pair_iff (h : Light q ts) : Pool (fork q q) (pairUp ts) s ↔ Pool q ts s := by
  induction ts using pairUp.induct generalizing s with
  | case1 => rfl
  | case2 a =>
    have hlt := (h a (by simp)).2
    have hh := pool_combine (q := q) (a := a) (b := nil) (ys := []) (ts := []) (s := s)
      (by simp; omega) (fun _ => Iff.rfl)
    simpa [pairUp] using hh
  | case3 a b ts ih =>
    have ha := (h a (by simp)).2
    have hb := (h b (by simp)).2
    exact pool_combine (by omega) (fun _ => ih h.tail.tail)

theorem attach_pair (hq : Clock q) (hn : ts ≠ []) (h : Light q ts) :
    Light (fork q q) (pairUp (q :: ts)) ∧
    ∀ s, Pool (fork q q) (pairUp (q :: ts)) s ↔ Pool q (q :: ts) s := by
  cases ts with
  | nil => contradiction
  | cons a ts =>
    obtain ⟨ha, hl⟩ := h a (by simp)
    constructor
    · intro t ht
      rw [pairUp, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact combine hq.self ha (by omega)
      · exact h.tail.pair t ht
    · intro s; exact pool_combine (by omega) (fun _ => pair_iff h.tail)

theorem cover_forced (hq : q ≠ nil) (h : Light q ts) :
    Covers q (q :: ts) ∅ ↔ ∃ s, Pool q ts s ∧ ∀ i, 0 < i → i < q.rank → i ∈ s := by
  constructor
  · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, hc⟩
    have pos : 0 < q.rank := by cases q <;> simp_all
    have hin : q.rank ∉ v := by
      clear hu hc
      induction ts generalizing v with
      | nil => simp_all
      | cons a ts ih =>
        obtain ⟨x, y, hx, hy, rfl⟩ := hv
        rintro (hx' | hy')
        · exact (ne_of_lt (h a (by simp)).2) (offers_top hq hx hx').1
        · exact ih h.tail y hy hy'
    have he := (offers_top hq hu (((hc _ pos le_rfl).resolve_right (by simp)).resolve_right hin)).2
    refine ⟨v, hv, fun i hi hi' => ?_⟩
    rcases (hc i hi hi'.le).resolve_right (by simp) with h | h
    · rw [he, Set.mem_singleton_iff] at h; omega
    · exact h
  · rintro ⟨v, hv, h⟩
    refine ⟨_, ⟨_, _, offers_own hq, hv, rfl⟩, fun i hi hi' => .inl ?_⟩
    exact hi'.eq_or_lt.imp id (h i hi)

abbrev Row := Tree × List Tree

def roll (x : Row) : Row :=
  if x.2.length ≤ 2 then x else (fork x.1 x.1, pairUp (x.1 :: x.2))

def initial (q : Tree) (ts : List Tree) : Row := (fork q q, ts.map (fork nil))

def Valid (x : Row) := Clock x.1 ∧ x.1 ≠ nil ∧ Light x.1 x.2 ∧ 2 ≤ x.2.length

def Win (x : Row) := Covers x.1 (x.1 :: x.2) ∅

theorem valid_initial (hc : Clock q) (hn : q ≠ nil) (hb : Bounded q ts) (hl : 2 ≤ ts.length) :
    Valid (initial q ts) ∧ (Win (initial q ts) ↔ Covers q ts ∅) := by
  have hp : 0 < q.wt := by cases q <;> simp_all
  have ht : Light (fork q q) (ts.map (fork nil)) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have hh := fits_le (hb t ht)
    exact combine trivial (hb t ht) (by simp; omega)
  refine ⟨⟨⟨hc, hc.self, .inr hp⟩, by simp [initial], ht, by simpa [initial]⟩, ?_⟩
  rw [Win, initial, cover_forced (by simp) ht]
  simp only [lift_iff hb hp, rank, Nat.lt_succ_iff, Covers, Set.notMem_empty, or_false]

theorem roll_valid {x : Row} (h : Valid x) : Valid (roll x) ∧ (Win (roll x) ↔ Win x) := by
  obtain ⟨q, ts⟩ := x
  change Clock q ∧ q ≠ nil ∧ Light q ts ∧ 2 ≤ ts.length at h
  obtain ⟨hc, hn, ht, hl⟩ := h
  unfold roll
  simp only
  split
  · exact ⟨⟨hc, hn, ht, hl⟩, Iff.rfl⟩
  obtain ⟨hp, he⟩ := attach_pair hc (by intro eq; simp [eq] at hl) ht
  have hw : 0 < q.wt := by cases q <;> simp_all
  refine ⟨⟨⟨hc, hc.self, .inr hw⟩, by simp, hp, ?_⟩, ?_⟩
  · simp only [length_pairUp, List.length_cons]; omega
  · simp only [Win]
    rw [cover_forced (by simp) hp]
    simp only [he, rank, Nat.lt_succ_iff, Covers, Set.notMem_empty, or_false]

def compress (d : ℕ) (x : Row) := roll^[d] x

theorem compress_spec (d : ℕ) (x : Row) (h : Valid x) :
    Valid (compress d x) ∧ (Win (compress d x) ↔ Win x) ∧ (compress d x).2.length ≤
      max 2 (x.2.length - d) := by
  induction d generalizing x with
  | zero => exact ⟨h, Iff.rfl, le_max_right _ _⟩
  | succ d ih =>
    have he : compress (d + 1) x = compress d (roll x) := Function.iterate_succ_apply _ _ _
    obtain ⟨hv, hw⟩ := roll_valid h
    obtain ⟨hv', hw', hl⟩ := ih _ hv
    rw [he]
    refine ⟨hv', hw'.trans hw, hl.trans ?_⟩
    unfold roll
    split
    · omega
    · simp only [length_pairUp, List.length_cons]; omega

def reduceRow (w : List Bool) : Row :=
  let cs := decodeCNF w
  let ts := forest cs w.length
  compress ts.length (initial (mainClock cs.length w.length) ts)

theorem row_spec (w : List Bool) :
    Valid (reduceRow w) ∧ (reduceRow w).2.length = 2 ∧ (Win (reduceRow w) ↔ SAT w) := by
  let cs := decodeCNF w
  have hn (n : ℕ) : 2 ≤ (forest cs n).length := by
    have hd (k : ℕ) : (dummies cs.length k).length = 3 + k := by
      induction k <;> simp [dummies, addSlot, Nat.add_assoc, *]
    cases n <;> simp [forest, hd]; omega
  obtain ⟨hv, hw⟩ := valid_initial (main_clock _ _) (main_ne _ _) (forest_bound cs w.length)
    (hn w.length)
  obtain ⟨hv', hw', hl⟩ := compress_spec (forest cs w.length).length _ hv
  have le : (reduceRow w).2.length ≤ 2 := by
    simpa only [reduceRow, cs, initial, List.length_map, Nat.sub_self, max_eq_left (Nat.zero_le 2)]
      using hl
  exact ⟨hv', le.antisymm hv'.2.2.2, hw'.trans (hw.trans (forest_sat w))⟩

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction
