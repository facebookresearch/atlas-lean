/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Internal.Gadget
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

/-!
# Bounds and equality for antichains with deadlines
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction

open Tree

abbrev Counts := ℕ → ℕ

def tail (f : Counts) : Counts := fun k => f (k + 1)

def later (f : Counts) : Counts := fun k => match k with
  | 0 => 0
  | n + 1 => f n

def unitCount : Counts := fun k => if k = 0 then 1 else 0

def pref (f : Counts) (i : ℕ) := ∑ j ∈ Finset.range i, f j

def charge : Tree → Counts → ℕ
  | nil, _ => 0
  | fork l r, f => (fork l r).wt * f 0 + charge r (tail f)

def budget (q : Tree) := charge q (fun _ => 1)

inductive Cut : Tree → Counts → ℕ → Prop where
  | empty : Cut nil 0 0
  | stop (l r : Tree) : Cut (fork l r) unitCount (fork l r).wt
  | go {l r : Tree} {f g : Counts} {a b : ℕ} : Cut l f a → Cut r g b →
      Cut (fork l r) (later (f + g)) (a + b)

inductive Cuts : List Tree → Counts → ℕ → Prop where
  | empty : Cuts [] 0 0
  | cons {t : Tree} {ts : List Tree} {f g : Counts} {a b : ℕ} : Cut t f a → Cuts ts g b →
      Cuts (t :: ts) (f + g) (a + b)

variable {q t : Tree} {ts : List Tree} {f g : Counts} {a b : ℕ} {s : Set ℕ}

@[simp] theorem pref_zero (f : Counts) : pref f 0 = 0 := by simp [pref]

@[simp] theorem pref_add (f g : Counts) (k : ℕ) : pref (f + g) k = pref f k + pref g k := by
  simp [pref, Finset.sum_add_distrib]

theorem pref_succ (f : Counts) (k : ℕ) : pref f (k + 1) = f 0 + pref (tail f) k := by
  simp [pref, Finset.sum_range_succ', tail, Nat.add_comm]

@[simp] theorem charge_zero (q : Tree) : charge q 0 = 0 := by
  induction q with
  | nil => rfl
  | fork l r _ ih => rw [charge, show tail 0 = 0 by rfl, ih]; simp

theorem charge_add (q : Tree) (f g : Counts) : charge q (f + g) = charge q f + charge q g := by
  induction q generalizing f g with
  | nil => rfl
  | fork l r _ ih =>
    rw [charge, charge, charge, show tail (f + g) = tail f + tail g by rfl, ih, Pi.add_apply,
      Nat.mul_add]; omega

@[simp] theorem charge_later (l r : Tree) (f : Counts) :
    charge (fork l r) (later f) = charge r f := by
  rw [charge, show tail (later f) = f by rfl, show later f 0 = 0 by rfl]; simp

@[simp] theorem charge_unit (q : Tree) : charge q unitCount = q.wt := by
  cases q with
  | nil => rfl
  | fork a b =>
    rw [charge, show tail unitCount = 0 by rfl, charge_zero, show unitCount 0 = 1 by rfl]; simp

@[simp] theorem budget_fork (l r : Tree) : budget (fork l r) = (fork l r).wt + budget r := by
  simp only [budget, charge, Nat.mul_one]; rfl

theorem charge_bound (q : Tree) (f : Counts) (a b : ℕ)
    (h : ∀ i, a + pref f i ≤ b + i) :
    q.wt * a + charge q f ≤ q.wt * b + budget q ∧
    (q.wt * a + charge q f = q.wt * b + budget q →
      ∀ i < q.rank, a + pref f (i + 1) = b + (i + 1)) := by
  induction q generalizing f a b with
  | nil => simp [budget, charge]
  | fork l r _ ih =>
    have hh : ∀ i, a + f 0 + pref (tail f) i ≤ b + 1 + i := by
      intro i
      have he := h (i + 1); rw [pref_succ] at he; omega
    obtain ⟨hl, he⟩ := ih _ _ _ hh
    have hn := hh 0; rw [pref_zero] at hn
    have hm := Nat.mul_le_mul_left (l.wt + 1) (show a + f 0 ≤ b + 1 by omega)
    rw [charge, budget_fork, wt]
    have hcomp : ∀ z w : ℕ, (l.wt + r.wt + 1) * z + (l.wt + r.wt + 1) * w =
        (l.wt + 1) * (z + w) + r.wt * (z + w) := by intros; ring
    have ha := hcomp a (f 0)
    have hb := hcomp b 1; rw [Nat.mul_one] at hb
    constructor
    · omega
    · intro eq i hi
      have hs := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos l.wt)
        (show (l.wt + 1) * (a + f 0) = (l.wt + 1) * (b + 1) by omega)
      rw [pref_succ]
      cases i with
      | zero => rw [pref_zero]; omega
      | succ i =>
        rw [rank] at hi
        have := he (by omega) i (by omega)
        omega

theorem Cut.le (h : Cut t f a) (hb : Fits q t) : a ≤ charge q f := by
  induction h generalizing q with
  | empty => simp
  | stop l r => rw [charge_unit]; exact fits_le hb
  | @go l r f g a b _ _ il ir =>
    cases q with
    | nil => simp at hb
    | fork x y => rw [charge_later, charge_add]; exact Nat.add_le_add (il hb.2.1) (ir hb.2.2)

theorem Cuts.le (h : Cuts ts f a) (hb : Bounded q ts) : a ≤ charge q f := by
  induction h with
  | empty => simp
  | cons ht hs ih =>
    rw [charge_add]
    exact Nat.add_le_add (ht.le (hb _ (by simp))) (ih (fun x hx => hb x (by simp [hx])))

def Detects (q : Tree) (f : Counts) (s : Set ℕ) :=
  ∀ i < q.rank, 0 < f i → q.rank - i ∈ s

theorem Cut.exact_offer (h : Cut t f a) (hb : Fits q t) (he : a = charge q f) :
    ∃ s, Offers q t s ∧ Detects q f s := by
  induction h generalizing q with
  | empty => exact ⟨∅, rfl, by simp [Detects]⟩
  | stop l r =>
    rw [charge_unit] at he
    refine ⟨_, .inl ⟨he, rfl⟩, ?_⟩
    intro i hi h
    cases i <;> simp [unitCount] at *
  | @go l r f g a b hl hr il ir =>
    cases q with
    | nil => simp at hb
    | fork x y =>
      rw [charge_later, charge_add] at he
      have h₁ := hl.le (q := y) hb.2.1
      have h₂ := hr.le (q := y) hb.2.2
      obtain ⟨u, hu, du⟩ := il (q := y) hb.2.1 (by omega)
      obtain ⟨v, hv, dv⟩ := ir (q := y) hb.2.2 (by omega)
      refine ⟨_, .inr ⟨u, v, hu, hv, rfl⟩, ?_⟩
      rintro (_ | i) hi hf
      · simp [later] at hf
      · simp only [later, Pi.add_apply] at hf
        rw [rank] at hi ⊢
        rw [Nat.succ_sub_succ_eq_sub]
        rcases Nat.add_pos_iff_pos_or_pos.mp hf with h | h
        · exact .inl (du _ (by omega) h)
        · exact .inr (dv _ (by omega) h)

theorem Cuts.exact_pool (h : Cuts ts f a) (hb : Bounded q ts) (he : a = charge q f) :
    ∃ s, Pool q ts s ∧ Detects q f s := by
  induction h with
  | empty => exact ⟨∅, rfl, by simp [Detects]⟩
  | @cons t ts f g a b ht hs ih =>
    have bt := hb t (by simp)
    have bs : Bounded q ts := fun x hx => hb x (by simp [hx])
    rw [charge_add] at he
    have := ht.le bt; have := hs.le bs
    obtain ⟨u, hu, du⟩ := ht.exact_offer bt (by omega)
    obtain ⟨v, hv, dv⟩ := ih bs (by omega)
    refine ⟨_, ⟨u, v, hu, hv, rfl⟩, ?_⟩
    intro i hi hi'
    rw [Pi.add_apply] at hi'
    exact (Nat.add_pos_iff_pos_or_pos.mp hi').imp (du i hi) (dv i hi)

theorem cuts_cover (h : Cuts ts f a) (hb : Bounded q ts) (he : budget q ≤ a)
    (hall : ∀ i, pref f i ≤ i) : Covers q ts ∅ := by
  have hle := h.le hb
  obtain ⟨hl, eq⟩ := charge_bound q f 0 0 (by simpa)
  simp only [Nat.mul_zero, Nat.zero_add] at hl eq
  obtain ⟨s, hs, hd⟩ := h.exact_pool hb (by omega)
  specialize eq (by omega)
  refine ⟨s, hs, fun i hi hi' => .inl ?_⟩
  have hm := eq (q.rank - i) (by omega)
  have hn := hall (q.rank - i)
  rw [pref, Finset.sum_range_succ] at hm
  unfold pref at hn
  have hh := hd (q.rank - i) (by omega) (by omega)
  rwa [Nat.sub_sub_self hi'] at hh

-- Thin a covering family of tight cuts to one at each requested level.
def Requests (q : Tree) (s : Set ℕ) (f : Counts) : Prop :=
  ∀ i, f i = 0 ∨ (f i = 1 ∧ i < q.rank ∧ q.rank - i ∈ s)

theorem Requests.split {u v : Set ℕ} (h : Requests q (u ∪ v) f) :
    ∃ g k, Requests q u g ∧ Requests q v k ∧ f = g + k := by
  classical
  refine ⟨fun i => if q.rank - i ∈ u then f i else 0,
    fun i => if q.rank - i ∈ u then 0 else f i, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact (h i).imp_right (fun hh => ⟨hh.1, hh.2.1, by assumption⟩)
    · exact .inl rfl
  · intro i
    dsimp only
    split
    · exact .inl rfl
    · exact (h i).imp_right (fun hh => ⟨hh.1, hh.2.1, hh.2.2.resolve_left (by assumption)⟩)
  · funext i; simp only [Pi.add_apply]; split <;> simp

theorem Requests.empty (h : Requests q ∅ f) : f = 0 := by
  funext i; exact (h i).resolve_right (by simp)

theorem cut_none (t : Tree) : Cut t 0 0 := by
  induction t with
  | nil => exact .empty
  | fork l r hl hr =>
    have hh := Cut.go hl hr
    rwa [add_zero, show later 0 = 0 from funext (by intro i; cases i <;> rfl)] at hh

theorem offers_cut (hb : Fits q t) (h : Offers q t s) (hf : Requests q s f) :
    Cut t f (charge q f) := by
  induction t generalizing q f s with
  | nil =>
    have he : s = ∅ := h
    subst s; rw [hf.empty, charge_zero]
    exact .empty
  | fork l r il ir =>
    cases q with
    | nil => simp at hb
    | fork x y =>
      rcases h with ⟨hw, rfl⟩ | ⟨u, v, hu, hv, rfl⟩
      · have z (i : ℕ) (hi : 0 < i) : f i = 0 := by
          rcases hf i with he | ⟨-, -, h⟩
          · exact he
          · rw [Set.mem_singleton_iff, rank] at h; omega
        rcases hf 0 with h0 | ⟨h0, -⟩
        · have hzero : f = 0 := by funext i; cases i with
                                  | zero => exact h0
                                  | succ i => exact z _ (by omega)
          rw [hzero, charge_zero]; exact cut_none _
        · have hone : f = unitCount := by
            funext i
            cases i with
            | zero => exact h0
            | succ i => exact z _ (by omega)
          rw [hone, charge_unit, ← hw]; exact .stop _ _
      · have hs : (fork x y).rank ∉ u ∪ v := by
          rintro (h | h)
          · exact absurd (offers_le hu h) (Nat.not_succ_le_self _)
          · exact absurd (offers_le hv h) (Nat.not_succ_le_self _)
        have h0 : f 0 = 0 := (hf 0).resolve_right (fun h => hs h.2.2)
        have hh : Requests y (u ∪ v) (tail f) := by
          intro i
          simpa only [rank, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub, tail] using hf (i + 1)
        obtain ⟨g, k, hg, hk, he⟩ := hh.split
        have he' : f = later (g + k) := by
          rw [← he]; funext i; cases i with
          | zero => exact h0
          | succ => rfl
        rw [he', charge_later, charge_add]
        exact .go (il hb.2.1 hu hg) (ir hb.2.2 hv hk)

theorem pool_cuts (hb : Bounded q ts) (h : Pool q ts s) (hf : Requests q s f) :
    Cuts ts f (charge q f) := by
  induction ts generalizing s f with
  | nil =>
    have he : s = ∅ := h
    subst s; rw [hf.empty, charge_zero]; exact .empty
  | cons t ts ih =>
    obtain ⟨u, v, hu, hv, rfl⟩ := h
    obtain ⟨g, k, hg, hk, rfl⟩ := hf.split
    rw [charge_add]
    exact .cons (offers_cut (hb t (by simp)) hu hg) (ih (fun x hx => hb x (by simp [hx])) hv hk)

theorem charge_ones (q : Tree) (f : Counts) (hf : ∀ i < q.rank, f i = 1) :
    charge q f = budget q := by
  induction q generalizing f with
  | nil => rfl
  | fork l r _ ih =>
    rw [budget_fork, charge, hf 0 (by simp), Nat.mul_one,
      ih (tail f) (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))]

theorem cover_cuts (hb : Bounded q ts) (h : Covers q ts ∅) :
    ∃ f, Cuts ts f (budget q) ∧ ∀ i, pref f i ≤ i := by
  obtain ⟨s, hs, hc⟩ := h
  let f : Counts := fun i => if i < q.rank then 1 else 0
  have hr : Requests q s f := by
    intro i
    by_cases hi : i < q.rank
    · exact .inr ⟨ite_eq_left hi, hi, (hc _ (by omega) (by omega)).resolve_right (by simp)⟩
    · exact .inl (ite_eq_right hi)
  refine ⟨f, ?_, fun i => ?_⟩
  · rw [← charge_ones q f (fun i hi => ite_eq_left hi)]
    exact pool_cuts hb hs hr
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [pref, Finset.sum_range_succ]
      unfold pref at ih
      have : f i ≤ 1 := by unfold f; split <;> omega
      omega

theorem priced_iff (hb : Bounded q ts) :
    (∃ f a, Cuts ts f a ∧ budget q ≤ a ∧ ∀ i, pref f i ≤ i) ↔ Covers q ts ∅ := by
  constructor
  · rintro ⟨f, a, hf, ha, hh⟩; exact cuts_cover hf hb ha hh
  · intro h
    obtain ⟨f, hf, hh⟩ := cover_cuts hb h
    exact ⟨f, _, hf, le_rfl, hh⟩

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Construction
