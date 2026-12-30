/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness.CanonicalCuts
import Mathlib.Tactic.Ring

/-!
# The gap in the cut size

The bonus of a link between opposite signals exceeds the number of all possible edges
between links. Hence the latter edges cannot make up for even one missing bonus.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget

open MaxCut (MaxCutFeasible)

/-- Sum of contributions of a colored link across all blocks. -/
private def earnings (q t : ℕ) (s : ℕ → Bool) (l : Colored) :=
  tally (List.range t) fun r => profit q r (s r) l

/-- Best contribution to a cut from a link, ignoring its edges to other links. -/
private def best (q : ℕ) (s : ℕ → Bool) (e : Pair) :=
  q + (pins q + q) * span e + pins q * diff (s e.1) (s e.2)

/-- Threshold that asks for at least `k` links crossing between signals. -/
def bound (q t m d k : ℕ) := t * cost q + (m * q + (pins q + q) * d) + pins q * k

private theorem earnings_formula (q t : ℕ) (s : ℕ → Bool) (a b : ℕ) (w : Bool)
    (h : a < b) (hb : b < t) :
    earnings q t s ((a, b), w) + pins q = q + (pins q + q) * (b - a) +
      pins q * (diff (s a) w + diff (!(s b)) w) := by
  let f := fun r => profit q r (s r) ((a, b), w)
  have last : ∀ t, b < t → tally (List.range t) f = tally (List.range (b + 1)) f := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have hz : f i = 0 := by unfold f profit; dsimp; split_ifs <;> omega
      simp [List.range_succ (n := i), ih, hz]
  have before : tally (List.range a) f = 0 := by
    rw [tally_congr (g := fun _ => 0)]
    · simp
    · intro i hi
      rw [List.mem_range] at hi
      unfold f profit; dsimp; split_ifs <;> omega
  have mid : ∀ i, a + 1 ≤ i → i ≤ b →
      tally (List.range i) f = q + pins q * diff (s a) w + (i - (a + 1)) * (q + pins q) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      simp [List.range_succ, before, show f a = q + pins q * diff (s a) w by simp [f, profit]]
    | succ i hi ih =>
      intro hib
      have hz : f i = q + pins q := by unfold f profit; dsimp; split_ifs <;> omega
      simp only [List.range_succ, tally_append, tally_cons, tally_nil, Nat.add_zero, hz,
        ih (by omega), show i + 1 - (a + 1) = i - (a + 1) + 1 by omega]
      ring
  change tally (List.range t) f + pins q = _
  have hf : f b = q + pins q * diff (!(s b)) w := by simp [f, profit, h.ne']
  rw [last _ hb, List.range_succ, tally_append, tally_cons, tally_nil, hf, mid b h le_rfl,
    show b - a = b - (a + 1) + 1 by omega]
  ring

private theorem earnings_le (q t : ℕ) (s : ℕ → Bool) (l : Colored)
    (h : l.1.1 < l.1.2 ∧ l.1.2 < t) : earnings q t s l ≤ best q s l.1 := by
  obtain ⟨⟨a, b⟩, w⟩ := l
  have he := earnings_formula q t s a b w h.1 h.2
  simp only [best, span]
  cases ha : s a <;> cases hb : s b <;> cases w <;> simp [diff, ha, hb] at he ⊢ <;> omega

private theorem earnings_eq (q t : ℕ) (s : ℕ → Bool) (e : Pair)
    (h : e.1 < e.2 ∧ e.2 < t) : earnings q t s (e, !s e.1) = best q s e := by
  obtain ⟨a, b⟩ := e
  have he := earnings_formula q t s a b (!s a) h.1 h.2
  simp only [best, span]
  cases ha : s a <;> cases hb : s b <;> simp [diff, ha, hb] at he ⊢ <;> omega

private theorem separated {q t : ℕ} {xs ys : List Colored}
    (hx : xs.map Prod.fst = blocks q t) (hy : ys.map Prod.fst = block q t) : mass xs ys = 0 := by
  apply mass_zero
  intro x h y g
  have xh : x.1 ∈ xs.map Prod.fst := List.mem_map_of_mem h
  have yh : y.1 ∈ ys.map Prod.fst := List.mem_map_of_mem g
  rw [hx] at xh
  rw [hy] at yh
  obtain ⟨i, hi, h'⟩ := List.mem_flatMap.mp xh
  have hh := start_mono q (List.mem_range.mp hi)
  have := (in_block h').2.trans_lt (hh.trans_le (in_block yh).1)
  simp [crossing, meet, this.not_ge]

private theorem blocks_succ (q t : ℕ) : blocks q (t + 1) = blocks q t ++ block q t := by
  simp [blocks, List.range_succ]

private theorem extend (q t : ℕ) (s s' : ℕ → Bool) (ls : List Colored)
    (hl : ∀ l ∈ ls, l.1.1 < l.1.2) (hs : ∀ i < t, s' i = s i) :
    tally ls (earnings q (t + 1) s') = tally ls (earnings q t s) +
      mass (polarized q t (s' t)) (bridges q ls) := by
  have hm : mass (polarized q t (s' t)) (bridges q ls) =
      tally ls (fun l => profit q t (s' t) l) := by
    rw [mass_comm]
    simp only [mass, bridges, tally_map]
    apply tally_congr
    intro l h
    rw [← profit_eq q t _ _ (hl l h), mass_comm]
    simp [mass]
  rw [hm, ← tally_add]
  apply tally_congr
  intro l _
  simp only [earnings, List.range_succ, tally_append, tally_cons, tally_nil, Nat.add_zero]
  congr 1
  exact tally_congr fun i hi => by rw [hs i (List.mem_range.mp hi)]

private theorem upper {q t : ℕ} {xs : List Colored} (hx : xs.map Prod.fst = blocks q t)
    (ls : List Colored) (hq : q = scale ls.length) (hl : ∀ l ∈ ls, l.1.1 < l.1.2) :
    ∃ s, mass xs xs + 2 * mass xs (bridges q ls) ≤
      2 * (t * cost q + tally ls (earnings q t s)) := by
  induction t generalizing xs with
  | zero =>
    have hx' : xs = [] := by simpa [blocks] using hx
    subst xs
    exact ⟨fun _ => false, by simp [mass]⟩
  | succ t ih =>
    rw [blocks_succ] at hx
    obtain ⟨u, v, rfl, hu, hv⟩ := List.map_eq_append_iff.mp hx
    obtain ⟨s, hs⟩ := ih hu
    obtain ⟨z, hz⟩ := normalize hv (bridges q ls) (by simpa [bridges])
    let s' := Function.update s t z
    refine ⟨s', ?_⟩
    rw [mass_union, separated hu hv, mass_append, extend q t s s' ls hl
      (fun i hi => Function.update_of_ne hi.ne _ _), show s' t = z by simp [s'], Nat.succ_mul t]
    omega

private theorem lower (q t : ℕ) (s : ℕ → Bool) (ls : List Colored)
    (hl : ∀ l ∈ ls, l.1.1 < l.1.2) :
    ∃ xs : List Colored, xs.map Prod.fst = blocks q t ∧
      mass xs xs + 2 * mass xs (bridges q ls) =
        2 * (t * cost q + tally ls (earnings q t s)) := by
  induction t with
  | zero => exact ⟨[], by simp [blocks], by unfold earnings; simp [mass]⟩
  | succ t ih =>
    obtain ⟨xs, hx, hm⟩ := ih
    refine ⟨xs ++ polarized q t (s t), by rw [List.map_append, hx, polarized_fst, blocks_succ], ?_⟩
    rw [mass_union, polarized_mass, separated hx (polarized_fst _ _ _), mass_append,
      extend q t s s ls hl (fun _ _ => rfl), Nat.succ_mul t]
    omega

private theorem lift_links {q : ℕ} {es : List Pair} {xs : List Colored}
    (h : xs.map Prod.fst = es.map (bridge q)) :
    ∃ ls : List Colored, ls.map Prod.fst = es ∧ bridges q ls = xs := by
  induction es generalizing xs with
  | nil => simp at h; exact ⟨[], rfl, h.symm⟩
  | cons e es ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨ls, hl, he⟩ := ih h.2
      exact ⟨(e, x.2) :: ls, by simp [hl], by simp [bridges, ← h.1, show
        ls.map (fun l => (bridge q l.1, l.2)) = xs from he]⟩

private theorem total (q t : ℕ) (es : List Pair) (s : ℕ → Bool) :
    t * cost q + tally es (best q s) =
      bound q t es.length (tally es span) (signalScore es s) := by
  unfold best
  simp only [bound, signalScore, tally_add, tally_mul, tally_const, Nat.add_assoc]

theorem gap (t k : ℕ) (es : List Pair) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < t) :
    let q := scale es.length
    MaxCutFeasible (instanceOf (arcs q t es) (bound q t es.length (tally es span) k)) ↔
      ∃ s, k ≤ signalScore es s := by
  intro q
  rw [feasible_iff]
  constructor
  · rintro ⟨ys, hy, hcut⟩
    obtain ⟨xs, zs, rfl, hx, hz⟩ := List.map_eq_append_iff.mp hy
    obtain ⟨ls, hl, rfl⟩ := lift_links hz
    have len : ls.length = es.length := by simpa using congrArg List.length hl
    have valid (l : Colored) (h : l ∈ ls) := he l.1 (hl ▸ List.mem_map_of_mem h)
    obtain ⟨s, hu⟩ := upper hx ls (by rw [len]) (fun l h => (valid l h).1)
    have hb : tally ls (earnings q t s) ≤ tally es (best q s) := by
      rw [← hl, tally_map]
      exact tally_le fun l h => earnings_le q t s l (valid l h)
    have hm := mass_le (bridges q ls) (bridges q ls)
    have lz : (bridges q ls).length = es.length := by simp [bridges, len]
    rw [lz] at hm
    rw [mass_union] at hcut
    refine ⟨s, ?_⟩
    by_contra! hlt
    have hmiss := Nat.mul_le_mul_left (pins q) (show signalScore es s + 1 ≤ k from hlt)
    rw [Nat.mul_add, Nat.mul_one] at hmiss
    have hgap : es.length * es.length < pins q := by unfold pins q scale; omega
    have ht := total q t es s
    unfold bound at hcut ht
    omega
  · rintro ⟨s, hs⟩
    let ls : List Colored := es.map fun e => (e, !s e.1)
    have hl : ls.map Prod.fst = es := by simp [ls, Function.comp_def]
    have valid (l : Colored) (h : l ∈ ls) : l.1.1 < l.1.2 :=
      (he l.1 (hl ▸ List.mem_map_of_mem h)).1
    obtain ⟨xs, hx, hmass⟩ := lower q t s ls valid
    have hb : tally ls (earnings q t s) = tally es (best q s) := by
      unfold ls
      rw [tally_map]
      exact tally_congr fun e h => earnings_eq q t s e (he e h)
    refine ⟨xs ++ bridges q ls, ?_, ?_⟩
    · rw [List.map_append, hx, arcs]
      simp [bridges, ls, Function.comp_def]
    rw [mass_union]
    rw [hb, total] at hmass
    have := Nat.mul_le_mul_left (pins q) hs
    unfold bound at hmass ⊢
    omega

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget
