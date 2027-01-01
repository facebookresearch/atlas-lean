/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognitionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# SAT reduces to recognition of comparability graphs of bounded poset dimension

`satDec_polyManyOneRed_comparabilityGraphDimensionRecognition` reduces SAT to recognition of
comparability graphs of posets of dimension at most `d` for each fixed `d ≥ 3`.

The reduction uses 3-colorability and adds a clique to reserve `d - 3` colors. In the
comparability graph, each edge has a block with two pairs, one for each endpoint. The
orders that reverse these pairs encode their colors. A set of `d - 1` additional pairs
per input vertex forces its occurrences to use the same color. Induced paths fix the
relative orientation of the comparisons used to recover a coloring.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

-- The `a` and `b` vertices form a pair per edge endpoint. The `p` and `q` vertices
-- form the additional pairs used to enforce consistent colors at each input vertex.
private inductive Vertex (n m t : ℕ)
  | a (i : Fin m) (s : Fin 2)
  | b (i : Fin m) (s : Fin 2)
  | p (v : Fin n) (r : Fin t)
  | q (v : Fin n) (r : Fin t)

private def vertexCount (n m t : ℕ) := m * 2 + (m * 2 + (n * t + n * t))

private def vertexEquiv (n m t : ℕ) : Vertex n m t ≃ Fin (vertexCount n m t) :=
  let split : Vertex n m t ≃
      (Fin m × Fin 2) ⊕ (Fin m × Fin 2) ⊕ (Fin n × Fin t) ⊕ (Fin n × Fin t) :=
    { toFun := fun
        | .a i s => .inl (i, s)
        | .b i s => .inr (.inl (i, s))
        | .p v r => .inr (.inr (.inl (v, r)))
        | .q v r => .inr (.inr (.inr (v, r)))
      invFun := fun
        | .inl (i, s) => .a i s
        | .inr (.inl (i, s)) => .b i s
        | .inr (.inr (.inl (v, r))) => .p v r
        | .inr (.inr (.inr (v, r))) => .q v r
      left_inv := fun x => by cases x <;> rfl
      right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl }
  split.trans ((Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv)

private def precedes {n m t : ℕ} (endpt : Fin m → Fin 2 → Fin n) :
    Vertex n m t → Vertex n m t → Prop
  | .a i s, .b j z => i < j ∨ i = j ∧ s ≠ z
  | .a i s, .q v _ => endpt i s = v
  | .b i _, .b j _ => i < j
  | .p _ _, .b _ _ => True
  | .p v r, .q w u => v = w ∧ r ≠ u
  | _, _ => False

private def groupKey {n d : ℕ} (f : Fin n → Fin d) (c : Fin d) (v : Fin n) : ℕ :=
  if c.val = (if (f v).val = 0 then 1 else 0) then n - 1 - v.val else n + v.val

private theorem otherColors {d : ℕ} (hd : 3 ≤ d) (a : Fin d) :
    ∃ c c' : Fin d, c ≠ a ∧ c' ≠ a ∧
      c.val = (if a.val = 0 then 1 else 0) ∧ c'.val ≠ (if a.val = 0 then 1 else 0) := by
  have hne {b : Fin d} (h : b.val ≠ a.val) : b ≠ a := mt (congrArg Fin.val) h
  by_cases h : a.val = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, hne (by simp [h]), hne (by simp [h]),
      by simp [h], by simp [h]⟩
  · by_cases h' : a.val = 1
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, hne (by simp [h']), hne (by simp [h']),
        by simp [h], by simp [h]⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hne (Ne.symm h), hne (Ne.symm h'),
        by simp [h], by simp [h]⟩

private theorem groupKey_lt_some {n d : ℕ} (hd : 3 ≤ d) (f : Fin n → Fin d)
    {v w : Fin n} (hvw : v ≠ w) (hc : f v = f w) :
    ∃ c : Fin d, c ≠ f v ∧ c ≠ f w ∧ groupKey f c v < groupKey f c w := by
  obtain ⟨c, c', h₁, h₂, h₃, h₄⟩ := otherColors hd (f v)
  have hv := v.isLt
  have hw := w.isLt
  rcases lt_or_gt_of_ne hvw with h | h
  · refine ⟨c', h₂, hc ▸ h₂, ?_⟩
    simp only [groupKey, ← hc, ite_eq_right h₄]
    exact Nat.add_lt_add_left h _
  · refine ⟨c, h₁, hc ▸ h₁, ?_⟩
    simp only [groupKey, ← hc, ite_eq_left h₃]
    change w.val < v.val at h
    omega

private abbrev Rank := ℕ ×ₗ (ℕ ×ₗ ℕ)

private def key (a b c : ℕ) : Rank := toLex (a, toLex (b, c))

private theorem key_lt {a b c a' b' c' : ℕ} :
    key a b c < key a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c') := by
  simp [key, Prod.Lex.toLex_lt_toLex]

-- For one color, place the inactive vertex groups first, followed by the lower anchor
-- vertices of active groups, the edge blocks, and the remaining upper anchor vertices.
private def rank {n m t : ℕ} (endpt : Fin m → Fin 2 → Fin n)
    (f : Fin n → Fin (t + 1)) (c : Fin (t + 1)) : Vertex n m t → Rank
  | .a i s => if c = f (endpt i s) then key 2 i.val 1
      else key 0 (groupKey f c (endpt i s)) (2 * m - (2 * i.val + s.val))
  | .b i s => key 2 i.val (if c = f (endpt i s) then 0 else 2 + s.val)
  | .p v r => if c = f v then key 1 v.val r.val else
      key 0 (groupKey f c v) (if c = (f v).succAbove r then 2 * m + t + 2
        else 2 * m + 1 + r.val)
  | .q v r => if c = f v then key 3 v.val r.val else
      key 0 (groupKey f c v) (if c = (f v).succAbove r then 2 * m + t + 1
        else 2 * m + t + 3 + r.val)

private theorem endpoint_color_ne {n m t : ℕ} {endpt : Fin m → Fin 2 → Fin n}
    {f : Fin n → Fin (t + 1)} (hf : ∀ i, f (endpt i 0) ≠ f (endpt i 1))
    (i : Fin m) {s z : Fin 2} (hsz : s ≠ z) : f (endpt i s) ≠ f (endpt i z) := by
  have hs : s = 0 ∨ s = 1 := by omega
  have hz : z = 0 ∨ z = 1 := by omega
  rcases hs with rfl | rfl <;> rcases hz with rfl | rfl
  · exact (hsz rfl).elim
  · exact hf i
  · exact (hf i).symm
  · exact (hsz rfl).elim

private theorem rank_of_precedes {n m t : ℕ} {endpt : Fin m → Fin 2 → Fin n}
    {f : Fin n → Fin (t + 1)} (hf : ∀ i, f (endpt i 0) ≠ f (endpt i 1))
    (c : Fin (t + 1)) {u v : Vertex n m t} (h : precedes endpt u v) :
    rank endpt f c u < rank endpt f c v := by
  cases u <;> cases v <;> simp only [precedes] at h
  · rename_i i s j z
    by_cases h₁ : c = f (endpt i s)
    · rcases h with h | ⟨rfl, hz⟩
      · simp [rank, h₁, key_lt, h]
      · subst c
        simp [rank, endpoint_color_ne hf i hz, key_lt]
        omega
    · simp [rank, h₁, key_lt]
  · rename_i i s v r
    subst v
    by_cases h₁ : c = f (endpt i s) <;> simp [rank, h₁, key_lt]
    split <;> omega
  · simp [rank, key_lt, h]
  · rename_i v r i s
    by_cases hc : c = f v <;> simp [rank, hc, key_lt]
  · rename_i v r w u
    obtain ⟨rfl, hru⟩ := h
    have hr := r.isLt
    by_cases h₁ : c = f v
    · simp [rank, h₁, key_lt]
    · simp only [rank, h₁, ite_false, key_lt, Nat.lt_irrefl, true_and, false_or]
      by_cases h₂ : c = (f v).succAbove r
      · simp [h₂, hru]
        omega
      · simp only [h₂, ite_false]; split <;> omega

private def owner {n m t : ℕ} (endpt : Fin m → Fin 2 → Fin n) :
    Vertex n m t → Option (Fin n)
  | .a i s => some (endpt i s)
  | .b _ _ => none
  | .p v _ | .q v _ => some v

private theorem rank_group_lt {n m t : ℕ} (ht : 2 ≤ t)
    {endpt : Fin m → Fin 2 → Fin n} (f : Fin n → Fin (t + 1)) {x y : Vertex n m t}
    {v w : Fin n} (hx : owner endpt x = some v) (hy : owner endpt y = some w)
    (hvw : v ≠ w) : ∃ c, rank endpt f c x < rank endpt f c y := by
  have low {u : Vertex n m t} {a : Fin n} (h : owner endpt u = some a)
      {c : Fin (t + 1)} (hc : c ≠ f a) :
      ∃ j, rank endpt f c u = key 0 (groupKey f c a) j := by
    cases u with
    | a i s =>
      have he : endpt i s = a := Option.some.inj h
      subst a
      exact ⟨2 * m - (2 * i.val + s.val), by simp [rank, hc]⟩
    | b i s => cases h
    | p v r =>
      have he : v = a := Option.some.inj h
      subst a
      exact ⟨if c = (f v).succAbove r then 2 * m + t + 2 else 2 * m + 1 + r.val,
        by simp [rank, hc]⟩
    | q v r =>
      have he : v = a := Option.some.inj h
      subst a
      exact ⟨if c = (f v).succAbove r then 2 * m + t + 1 else 2 * m + t + 3 + r.val,
        by simp [rank, hc]⟩
  have high {u : Vertex n m t} {a : Fin n} (h : owner endpt u = some a) :
      ∃ i j k, 0 < i ∧ rank endpt f (f a) u = key i j k := by
    cases u with
    | a i s =>
      have he : endpt i s = a := Option.some.inj h
      subst a
      exact ⟨2, i.val, 1, by decide, by simp [rank]⟩
    | b i s => cases h
    | p v r =>
      have he : v = a := Option.some.inj h
      subst a
      exact ⟨1, v.val, r.val, by decide, by simp [rank]⟩
    | q v r =>
      have he : v = a := Option.some.inj h
      subst a
      exact ⟨3, v.val, r.val, by decide, by simp [rank]⟩
  by_cases hc : f v = f w
  · obtain ⟨c, hv, hw, hlt⟩ := groupKey_lt_some (by omega) f hvw hc
    obtain ⟨j, hj⟩ := low hx hv
    obtain ⟨k, hk⟩ := low hy hw
    exact ⟨c, by simp [hj, hk, key_lt, hlt]⟩
  · obtain ⟨j, hj⟩ := low hx (Ne.symm hc)
    obtain ⟨i, k, l, hi, he⟩ := high hy
    exact ⟨f w, by simp [hj, he, key_lt, hi]⟩

private theorem rank_of_not_precedes {n m t : ℕ} (ht : 2 ≤ t)
    {endpt : Fin m → Fin 2 → Fin n} {f : Fin n → Fin (t + 1)}
    (hf : ∀ i, f (endpt i 0) ≠ f (endpt i 1)) {x y : Vertex n m t}
    (hne : x ≠ y) (h : ¬ precedes endpt x y) : ∃ c, rank endpt f c y < rank endpt f c x := by
  have other (v : Fin n) := otherColors (by omega : 3 ≤ t + 1) (f v)
  cases x <;> cases y <;> simp only [precedes, not_true_eq_false] at h
  · rename_i i s j z
    by_cases hv : endpt j z = endpt i s
    · have hij : i ≠ j := by
        intro e
        subst j
        by_cases hs : s = z
        · subst z; exact hne rfl
        · exact endpoint_color_ne hf i hs (congrArg f hv.symm)
      rcases lt_or_gt_of_ne hij with hij | hij
      · obtain ⟨c, _, hc, _, _⟩ := other (endpt i s)
        refine ⟨c, ?_⟩
        have hi := i.isLt
        have hj := j.isLt
        have hs := s.isLt
        have hz := z.isLt
        change i.val < j.val at hij
        simp [rank, hv, hc, key_lt]
        omega
      · exact ⟨f (endpt i s), by simp [rank, hv, key_lt, hij]⟩
    · exact rank_group_lt ht f rfl rfl hv
  · rename_i i s j z
    refine ⟨f (endpt i s), ?_⟩
    by_cases he : i = j
    · subst j
      have hs : s = z := by simpa using h
      subst z
      simp [rank, key_lt]
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt fun hlt => h (.inl hlt)) (Ne.symm he)
      simp [rank, key_lt, hji]
  · rename_i i s v r
    by_cases hv : v = endpt i s
    · subst v
      exact ⟨f (endpt i s), by simp [rank, key_lt]⟩
    · exact rank_group_lt ht f rfl rfl hv
  · exact rank_group_lt ht f rfl rfl (Ne.symm h)
  · rename_i i s j z
    obtain ⟨c, _, hc, _, _⟩ := other (endpt j z)
    exact ⟨c, by simp [rank, hc, key_lt]⟩
  · rename_i i s j z
    by_cases he : i = j
    · subst j
      have hs : z ≠ s := fun e => by subst z; exact hne rfl
      have hc := endpoint_color_ne hf i hs
      exact ⟨f (endpt i z), by simp [rank, key_lt, hc]⟩
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
      exact ⟨f (endpt i s), by simp [rank, key_lt, hji]⟩
  · rename_i i s v r
    exact ⟨f v, by simp [rank, key_lt]⟩
  · rename_i i s v r
    obtain ⟨c, _, hc, _, _⟩ := other v
    exact ⟨c, by simp [rank, hc, key_lt]⟩
  · rename_i v r i s
    by_cases hv : endpt i s = v
    · subst v
      obtain ⟨c, _, hc, _, _⟩ := other (endpt i s)
      refine ⟨c, ?_⟩
      simp [rank, hc, key_lt]
      split <;> omega
    · exact rank_group_lt ht f rfl rfl hv
  · rename_i v r w u
    by_cases hv : w = v
    · subst w
      have hru : r ≠ u := fun e => by subst u; exact hne rfl
      have hc : (f v).succAbove r ≠ (f v).succAbove u :=
        (Fin.strictMono_succAbove _).injective.ne hru
      refine ⟨(f v).succAbove r, ?_⟩
      simp [rank, key_lt, Fin.succAbove_ne, hc]
      omega
    · exact rank_group_lt ht f rfl rfl hv
  · rename_i v r w u
    by_cases hv : w = v
    · subst w
      have hru : r = u := by simpa using h
      subst u
      exact ⟨(f v).succAbove r, by simp [rank, key_lt, Fin.succAbove_ne]⟩
    · exact rank_group_lt ht f rfl rfl hv
  · rename_i v r i s
    by_cases hv : endpt i s = v
    · subst v
      exact ⟨f (endpt i s), by simp [rank, key_lt]⟩
    · exact rank_group_lt ht f rfl rfl hv
  · rename_i v r i s
    exact ⟨f v, by simp [rank, key_lt]⟩
  · rename_i v r w u
    by_cases hv : w = v
    · subst w
      exact ⟨f v, by simp [rank, key_lt]⟩
    · exact rank_group_lt ht f rfl rfl hv
  · rename_i v r w u
    by_cases hv : w = v
    · subst w
      have hru : u ≠ r := fun e => by subst u; exact hne rfl
      have hc : (f v).succAbove u ≠ (f v).succAbove r :=
        (Fin.strictMono_succAbove _).injective.ne hru
      exact ⟨(f v).succAbove u, by simp [rank, key_lt, Fin.succAbove_ne, hc]; omega⟩
    · exact rank_group_lt ht f rfl rfl hv

private structure RankedIndex (N : ℕ) where
  val : Fin N

private theorem permutation_of_key {N : ℕ} {α : Type} [LinearOrder α] (p : Fin N → α) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i j, p i < p j → σ i < σ j := by
  let lift : Fin N ≃ RankedIndex N := ⟨RankedIndex.mk, RankedIndex.val, fun _ => rfl, fun _ => rfl⟩
  let priority (x : RankedIndex N) := toLex (p x.val, x.val)
  have hi : Function.Injective priority := fun x y h =>
    lift.symm.injective (congrArg Prod.snd (toLex.injective h))
  let instLocalAuto1 := Fintype.ofEquiv _ lift
  let instLocalAuto2 := LinearOrder.lift' priority hi
  let e : RankedIndex N ≃o Fin N := (Fintype.orderIsoFinOfCardEq _
    ((Fintype.card_congr lift.symm).trans (Fintype.card_fin N))).symm
  refine ⟨lift.trans e.toEquiv, fun i j h => e.strictMono ?_⟩
  change priority (lift i) < priority (lift j)
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)

private theorem dimension_of_coloring {n m t : ℕ} (ht : 2 ≤ t)
    {endpt : Fin m → Fin 2 → Fin n} {H : SimpleGraph (Fin (vertexCount n m t))}
    (hH : ∀ x y, H.Adj (vertexEquiv n m t x) (vertexEquiv n m t y) ↔
      precedes endpt x y ∨ precedes endpt y x)
    {f : Fin n → Fin (t + 1)} (hf : ∀ i, f (endpt i 0) ≠ f (endpt i 1)) :
    IsComparabilityGraphOfDimensionAtMost H (t + 1) := by
  classical
  let e := vertexEquiv n m t
  have hp (c : Fin (t + 1)) := permutation_of_key (N := vertexCount n m t)
    (fun x => rank endpt f c (e.symm x))
  choose σ hσ using hp
  have ranked (c) (x y) (h : rank endpt f c x < rank endpt f c y) : σ c (e x) < σ c (e y) :=
    hσ c (e x) (e y) (by simpa only [Equiv.symm_apply_apply] using h)
  refine ⟨fun x y => ∀ c, σ c x < σ c y,
    { irrefl := fun x h => lt_irrefl _ (h ⟨0, by omega⟩)
      trans := fun x y z h₁ h₂ c => lt_trans (h₁ c) (h₂ c) },
    ?_, t + 1, le_rfl, σ, fun _ _ => Iff.rfl⟩
  have eqv (x y : Vertex n m t) : precedes endpt x y ↔ ∀ c, σ c (e x) < σ c (e y) := by
    refine ⟨fun h c => ranked c x y (rank_of_precedes hf c h), fun h => ?_⟩
    by_contra hnot
    by_cases he : x = y
    · subst y
      exact lt_irrefl _ (h ⟨0, by omega⟩)
    · obtain ⟨c, hc⟩ := rank_of_not_precedes ht hf he hnot
      exact lt_asymm (h c) (ranked c y x hc)
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [hH, eqv, eqv]

private def joined {n m t : ℕ} (endpt : Fin m → Fin 2 → Fin n) (x y : Vertex n m t) : Prop :=
  precedes endpt x y ∨ precedes endpt y x

-- Induced paths force the orientations of the pairs used in extracting a coloring.
private theorem forced_orientation {n m t : ℕ} (ht : 2 ≤ t)
    {endpt : Fin m → Fin 2 → Fin n} {R : Vertex n m t → Vertex n m t → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hR : ∀ x y, joined endpt x y ↔ R x y ∨ R y x)
    (i₀ : Fin m) (v₀ : Fin n) (hbase : R (.p v₀ ⟨0, by omega⟩) (.b i₀ 0))
    {x y : Vertex n m t} (h : precedes endpt x y) (hx : owner endpt x ≠ none) : R x y := by
  have outgoing {a b c} (hab : joined endpt a b) (hac : joined endpt a c)
      (hbc : ¬ joined endpt b c) : R a b ↔ R a c := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases (hR _ _).mp hac with h' | h'
      · exact h'
      · exact (hbc ((hR _ _).mpr (.inr (htrans _ _ _ h' h)))).elim
    · rcases (hR _ _).mp hab with h' | h'
      · exact h'
      · exact (hbc ((hR _ _).mpr (.inl (htrans _ _ _ h' h)))).elim
  have incoming {a b c} (hab : joined endpt a b) (hac : joined endpt a c)
      (hbc : ¬ joined endpt b c) : R b a ↔ R c a := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases (hR _ _).mp hac with h' | h'
      · exact (hbc ((hR _ _).mpr (.inl (htrans _ _ _ h h')))).elim
      · exact h'
    · rcases (hR _ _).mp hab with h' | h'
      · exact (hbc ((hR _ _).mpr (.inr (htrans _ _ _ h h')))).elim
      · exact h'
  have hpB (v : Fin n) (r : Fin t) (i : Fin m) (s : Fin 2) : R (.p v r) (.b i s) := by
    obtain ⟨z, hz⟩ : ∃ z : Fin t, r ≠ z := by
      by_cases hr : r = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [hr]
        intro he
        have hn : (0 : ℕ) = 1 := congrArg (fun x : Fin t => x.val) he
        omega
      · exact ⟨_, hr⟩
    have hb : R (.p v r) (.b i₀ 0) :=
      (incoming (a := .b i₀ 0) (b := .p v₀ ⟨0, by omega⟩) (c := .p v r)
        (by simp [joined, precedes]) (by simp [joined, precedes])
        (by simp [joined, precedes])).mp hbase
    have hq : R (.p v r) (.q v z) :=
      (outgoing (b := .b i₀ 0) (by simp [joined, precedes])
        (by simp [joined, precedes, hz]) (by simp [joined, precedes])).mp hb
    exact (outgoing (b := .q v z) (c := .b i s) (by simp [joined, precedes, hz])
      (by simp [joined, precedes]) (by simp [joined, precedes])).mp hq
  have hpQ (v : Fin n) (r u : Fin t) (hru : r ≠ u) : R (.p v r) (.q v u) :=
    (outgoing (b := .b i₀ 0) (by simp [joined, precedes])
      (by simp [joined, precedes, hru]) (by simp [joined, precedes])).mp (hpB v r i₀ 0)
  cases x <;> cases y <;> simp only [precedes, owner, ne_eq] at h hx <;> try contradiction
  · rename_i i s j z
    exact (incoming (a := .b j z) (b := .p v₀ ⟨0, by omega⟩) (c := .a i s)
      (by simp [joined, precedes]) (Or.inr h) (by simp [joined, precedes])).mp (hpB _ _ _ _)
  · rename_i i s v u
    obtain ⟨r, hru⟩ : ∃ r : Fin t, r ≠ u := by
      by_cases hu : u = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [hu]
        intro he
        have hn : (1 : ℕ) = 0 := congrArg (fun x : Fin t => x.val) he
        omega
      · exact ⟨_, Ne.symm hu⟩
    exact (incoming (a := .q v u) (b := .p v r) (c := .a i s)
      (by simp [joined, precedes, hru]) (Or.inr h) (by simp [joined, precedes])).mp (hpQ v r u hru)
  · exact hpB _ _ _ _
  · obtain ⟨rfl, hne⟩ := h
    exact hpQ _ _ _ hne

private theorem extract_coloring {n m t k : ℕ} {endpt : Fin m → Fin 2 → Fin n}
    {α : Type*} [LinearOrder α] (σ : Fin k → Vertex n m t → α)
    (hpos : ∀ {x y}, precedes endpt x y → owner endpt x ≠ none → ∀ c, σ c x < σ c y)
    (ha : ∀ i s, ∃ c, σ c (.b i s) < σ c (.a i s))
    (hp : ∀ v r, ∃ c, σ c (.q v r) < σ c (.p v r)) (hk : k ≤ t + 1)
    (ht : 2 ≤ t) : ∃ f : Fin n → Fin (t + 1), ∀ i, f (endpt i 0) ≠ f (endpt i 1) := by
  classical
  choose a ha using ha
  choose p hp using hp
  have protect (v : Fin n) (r : Fin t) (i : Fin m) (s : Fin 2) (h : endpt i s = v) :
      p v r ≠ a i s := by
    intro e
    have h₁ := hpos (x := .a i s) (y := .q v r) h (by simp [owner]) (a i s)
    have h₂ := hpos (x := .p v r) (y := .b i s) trivial (by simp [owner]) (a i s)
    have h₃ := hp v r
    rw [e] at h₃
    exact lt_asymm ((ha i s).trans h₁) (h₃.trans h₂)
  have pinj (v : Fin n) : Function.Injective (p v) := by
    intro r u e
    by_contra hru
    have h₁ := hpos (x := .p v r) (y := .q v u) ⟨rfl, hru⟩ (by simp [owner]) (p v u)
    have h₂ := hpos (x := .p v u) (y := .q v r) ⟨rfl, Ne.symm hru⟩ (by simp [owner]) (p v u)
    have h₃ := hp v r
    rw [e] at h₃
    exact lt_asymm ((hp v u).trans h₂) (h₃.trans h₁)
  have consistent (i j : Fin m) (s z : Fin 2) (he : endpt i s = endpt j z) : a i s = a j z := by
    by_contra hne
    let g : Fin t ⊕ Fin 2 → Fin k := fun
      | .inl r => p (endpt i s) r
      | .inr w => if w = 0 then a i s else a j z
    have hzero (w : Fin 2) : w = 0 ∨ w = 1 := by omega
    have h₀ (r : Fin t) := protect (endpt i s) r i s rfl
    have h₁ (r : Fin t) := protect (endpt i s) r j z he.symm
    have hg : Function.Injective g := by
      rintro (r | w) (u | w') e
      · exact congrArg Sum.inl (pinj _ e)
      · rcases hzero w' with rfl | rfl
        · exact (h₀ r e).elim
        · exact (h₁ r e).elim
      · rcases hzero w with rfl | rfl
        · exact (h₀ u e.symm).elim
        · exact (h₁ u e.symm).elim
      · rcases hzero w with rfl | rfl <;> rcases hzero w' with rfl | rfl
        · rfl
        · exact (hne e).elim
        · exact (hne e.symm).elim
        · rfl
    have hc := Fintype.card_le_of_injective g hg
    simp at hc
    omega
  let default : Fin (t + 1) := ⟨0, by omega⟩
  let f (v : Fin n) : Fin (t + 1) := if h : ∃ pair : Fin m × Fin 2, endpt pair.1 pair.2 = v then
    Fin.castLE hk (a h.choose.1 h.choose.2) else default
  have hf (i s) : f (endpt i s) = Fin.castLE hk (a i s) := by
    have h : ∃ pair : Fin m × Fin 2, endpt pair.1 pair.2 = endpt i s := ⟨(i, s), rfl⟩
    simp only [f, dite_eq_left h]
    rw [consistent _ i _ s h.choose_spec]
  refine ⟨f, fun i => ?_⟩
  rw [hf, hf]
  intro e
  have e' : a i 0 = a i 1 := Fin.ext (congrArg (fun x : Fin (t + 1) => x.val) e)
  have hl := hpos (x := .a i 0) (y := .b i 1) (.inr ⟨rfl, by decide⟩)
    (by simp [owner]) (a i 0)
  have hr := hpos (x := .a i 1) (y := .b i 0) (.inr ⟨rfl, by decide⟩)
    (by simp [owner]) (a i 0)
  have h' := ha i 1
  rw [← e'] at h'
  exact lt_asymm ((ha i 0).trans hl) (h'.trans hr)

private theorem coloring_of_dimension {n m t : ℕ} (ht : 2 ≤ t)
    {endpt : Fin m → Fin 2 → Fin n} {H : SimpleGraph (Fin (vertexCount n m t))}
    (hH : ∀ x y, H.Adj (vertexEquiv n m t x) (vertexEquiv n m t y) ↔ joined endpt x y)
    (h : IsComparabilityGraphOfDimensionAtMost H (t + 1)) :
    ∃ f : Fin n → Fin (t + 1), ∀ i, f (endpt i 0) ≠ f (endpt i 1) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ => ⟨0, by omega⟩, fun i => i.elim0⟩
  obtain ⟨r, hr, hadj, k, hk, σ, hσ⟩ := h
  let e := vertexEquiv n m t
  let i₀ : Fin m := ⟨0, hm⟩
  let v₀ := endpt i₀ 0
  let p₀ : Vertex n m t := .p v₀ ⟨0, by omega⟩
  let b₀ : Vertex n m t := .b i₀ 0
  let R (x y : Vertex n m t) := r (e x) (e y)
  have hR (x y) : joined endpt x y ↔ R x y ∨ R y x := (hH x y).symm.trans (hadj _ _)
  have rev {x y : Vertex n m t} (hxy : x ≠ y) (hn : ¬ joined endpt x y) :
      (∃ c, σ c (e x) < σ c (e y)) ∧ (∃ c, σ c (e y) < σ c (e x)) := by
    have hnr : ¬ (R x y ∨ R y x) := mt (hR x y).mpr hn
    have hne (c) : σ c (e x) ≠ σ c (e y) := (σ c).injective.ne (e.injective.ne hxy)
    have h₁ : ¬ ∀ c, σ c (e x) < σ c (e y) := fun h => hnr (.inl ((hσ _ _).mpr h))
    have h₂ : ¬ ∀ c, σ c (e y) < σ c (e x) := fun h => hnr (.inr ((hσ _ _).mpr h))
    obtain ⟨a, ha⟩ := not_forall.mp h₁
    obtain ⟨b, hb⟩ := not_forall.mp h₂
    exact ⟨⟨b, lt_of_le_of_ne (le_of_not_gt hb) (hne b)⟩,
      ⟨a, lt_of_le_of_ne (le_of_not_gt ha) (hne a).symm⟩⟩
  have ra (i : Fin m) (s : Fin 2) := rev (x := .a i s) (y := .b i s)
    (by simp) (by simp [joined, precedes])
  have rp (v : Fin n) (u : Fin t) := rev (x := .p v u) (y := .q v u)
    (by simp) (by simp [joined, precedes])
  have hbase : R p₀ b₀ ∨ R b₀ p₀ := (hR p₀ b₀).mp (.inl trivial)
  rcases hbase with hbase | hbase
  · have hdir {x y} := @forced_orientation n m t ht endpt R
      (fun _ _ _ => hr.trans _ _ _) hR i₀ v₀ hbase x y
    exact extract_coloring (fun c x => σ c (e x))
      (fun h h' => (hσ _ _).mp (hdir h h')) (fun i s => (ra i s).2)
      (fun v u => (rp v u).2) hk ht
  · have hdir {x y} := @forced_orientation n m t ht endpt (fun a b => R b a)
      (fun _ _ _ h₁ h₂ => hr.trans _ _ _ h₂ h₁)
      (fun x y => (hR x y).trans or_comm) i₀ v₀ hbase x y
    exact extract_coloring (α := (Fin (vertexCount n m t))ᵒᵈ)
      (fun c x => σ c (e x)) (fun h h' => (hσ _ _).mp (hdir h h'))
      (fun i s => (ra i s).1) (fun v u => (rp v u).1) hk ht

open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Input := List Bool × List (ℕ × ℕ)
private abbrev UnaryInput := List Bool × List (List Bool × List Bool)

private def original (q : UnaryInput) : Input :=
  (q.1, q.2.map fun e => (e.1.length, e.2.length))

private def pad (s : ℕ) (q : Input) : Input :=
  (q.1 ++ List.replicate s false,
    q.2 ++ (List.range s).flatMap fun p =>
      ((List.range (q.1.length + p)).map fun v => (v, q.1.length + p)))

private def endpointNat (es : List (ℕ × ℕ)) (i s : ℕ) : ℕ :=
  let e := es.getD i (0, 0)
  if s = 0 then e.1 else e.2

private abbrev Label := ℕ × ℕ × ℕ × ℕ

-- Numeric labels record the kind, block index, place within the block, and the owner of A.
private def label (t : ℕ) (q : Input) (x : ℕ) : Label :=
  let m := q.2.length * 2
  let a := q.1.length * t
  if x < m then (0, x / 2, x % 2, endpointNat q.2 (x / 2) (x % 2)) else
  if x < m + m then (1, (x - m) / 2, (x - m) % 2, 0) else
  if x < m + (m + a) then (2, (x - (m + m)) / t, (x - (m + m)) % t, 0) else
    (3, (x - (m + (m + a))) / t, (x - (m + (m + a))) % t, 0)

private def edgeTest : Label → Label → Bool
  | (k, i, s, v), (l, j, r, _) =>
    decide ((k = 0 ∧ l = 1 ∧ (i < j ∨ i = j ∧ s ≠ r)) ∨
      (k = 0 ∧ l = 3 ∧ v = j) ∨ (k = 1 ∧ l = 1 ∧ i < j) ∨
      (k = 2 ∧ l = 1) ∨ (k = 2 ∧ l = 3 ∧ i = j ∧ s ≠ r))

private def enumEdges (N : ℕ) (test : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun i => ((List.range N).filter (test i)).map fun j => (i, j)

private theorem mem_enumEdges {N test i j} : (i, j) ∈ enumEdges N test ↔
    i < N ∧ j < N ∧ test i j = true := by
  simp only [enumEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, hi, _, ⟨hj, h⟩, rfl, rfl⟩
    exact ⟨hi, hj, h⟩
  · rintro ⟨hi, hj, h⟩
    exact ⟨i, hi, j, ⟨hj, h⟩, rfl, rfl⟩

private theorem enumEdges_nodup (N : ℕ) (test : ℕ → ℕ → Bool) :
    (enumEdges N test).Nodup := by
  unfold enumEdges
  refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_range.filter _).map
    (fun _ _ h => congrArg Prod.snd h), List.nodup_range.pairwise_of_forall_ne ?_⟩
  intro i _ j _ hij z h₁ h₂
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 h₁
  obtain ⟨b, _, h⟩ := List.mem_map.1 h₂
  exact hij (congrArg Prod.fst h.symm)

private def target (t : ℕ) (q : Input) : ComparabilityGraphDimensionRecognitionInstance :=
  let N := vertexCount q.1.length q.2.length t
  (N, enumEdges N fun x y => edgeTest (label t q x) (label t q y))

private theorem padding_correct {q : Input} {s : ℕ}
    (hb : ∀ e ∈ q.2, e.1 < q.1.length ∧ e.2 < q.1.length ∧ e.1 ≠ e.2) :
    (∀ e ∈ (pad s q).2, e.1 < (pad s q).1.length ∧ e.2 < (pad s q).1.length ∧ e.1 ≠ e.2) ∧
    ((edgeGraph q.1.length q.2).Colorable 3 ↔
      (edgeGraph (pad s q).1.length (pad s q).2).Colorable (3 + s)) := by
  classical
  let n := q.1.length
  have hsize : (pad s q).1.length = n + s := by simp [pad, n]
  have mem (u v : ℕ) : (u, v) ∈ (pad s q).2 ↔
      (u, v) ∈ q.2 ∨ n ≤ v ∧ v < n + s ∧ u < v := by
    simp only [pad, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    apply or_congr_right
    constructor
    · rintro ⟨p, hp, w, hw, rfl, rfl⟩
      omega
    · rintro ⟨hv, hv', hu⟩
      refine ⟨v - n, by omega, u, by omega, rfl, by omega⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v⟩ he
    rw [mem] at he
    rw [hsize]
    rcases he with he | he
    · obtain ⟨hu, hv, hn⟩ := hb _ he
      exact ⟨by omega, by omega, hn⟩
    · exact ⟨by omega, by omega, by omega⟩
  constructor
  · rintro ⟨C⟩
    let f (i : Fin (pad s q).1.length) : Fin (3 + s) :=
      if h : i.val < n then Fin.castLE (by omega) (C ⟨i.val, h⟩) else
        ⟨3 + (i.val - n), by have := i.isLt; omega⟩
    refine ⟨SimpleGraph.Coloring.mk f fun {i j} h => ?_⟩
    have prop {u v : Fin (pad s q).1.length} (h₁ : u ≠ v)
        (h₂ : (u.val, v.val) ∈ (pad s q).2) : f u ≠ f v := by
      rw [mem] at h₂
      rcases h₂ with he | ⟨hv, hv', hu⟩
      · obtain ⟨hu, hv, _⟩ := hb _ he
        have hc : (edgeGraph n q.2).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ :=
          ⟨fun h => h₁ (Fin.ext (congrArg (fun x : Fin n => x.val) h)), .inl he⟩
        intro e
        apply C.valid hc
        have heq := congrArg (fun x : Fin (3 + s) => x.val) e
        have hu' : u.val < n := hu
        have hv' : v.val < n := hv
        simpa [f, hu', hv', Fin.ext_iff] using heq
      · by_cases hu' : u.val < n
        · intro e
          have h' := congrArg Fin.val e
          have hc := (C ⟨u.val, hu'⟩).isLt
          simp [f, dite_eq_left hu', dite_eq_right (Nat.not_lt_of_ge hv)] at h'
          omega
        · intro e
          have h' := congrArg Fin.val e
          simp [f, dite_eq_right hu', dite_eq_right (Nat.not_lt_of_ge hv)] at h'
          omega
    rcases h with ⟨hne, h | h⟩
    · exact prop hne h
    · exact (prop (Ne.symm hne) h).symm
  · rintro ⟨C⟩
    let old (u : Fin n) : Fin (pad s q).1.length := ⟨u.val, by have := u.isLt; omega⟩
    let extra (p : Fin s) : Fin (pad s q).1.length := ⟨n + p.val, by have := p.isLt; omega⟩
    have mix (u : Fin n) (p : Fin s) : C (old u) ≠ C (extra p) := by
      apply C.valid
      have hu := u.isLt
      have hp := p.isLt
      exact ⟨fun e => by have := congrArg Fin.val e; dsimp [old, extra] at this; omega,
        .inl (mem _ _ |>.mpr (.inr ⟨by dsimp [extra]; omega, by dsimp [extra]; omega,
          by dsimp [old, extra]; omega⟩))⟩
    let g (p : Fin s) := C (extra p)
    have hg : Function.Injective g := by
      have increase {p r : Fin s} (h : p < r) : g p ≠ g r := by
        apply C.valid
        have hr := r.isLt
        change p.val < r.val at h
        exact ⟨fun e => by have := congrArg Fin.val e; dsimp [extra] at this; omega,
          .inl (mem _ _ |>.mpr (.inr ⟨by dsimp [extra]; omega, by dsimp [extra]; omega,
            by dsimp [extra]; omega⟩))⟩
      intro p r e
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact increase h e
      · exact increase h e.symm
    let used : Finset (Fin (3 + s)) := Finset.univ.image g
    have hused : used.card = s := by simp [used, Finset.card_image_of_injective _ hg]
    have hcard : Fintype.card (↥(usedᶜ)) = 3 := by
      rw [Fintype.card_coe, Finset.card_compl, hused, Fintype.card_fin]
      omega
    let e := Fintype.equivFinOfCardEq hcard
    let f (u : Fin n) : Fin 3 := e ⟨C (old u), by
      simp only [Finset.mem_compl, used, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨p, hp⟩
      exact mix u p hp.symm⟩
    refine ⟨SimpleGraph.Coloring.mk f fun {u v} h huv => ?_⟩
    have hadj : (edgeGraph (pad s q).1.length (pad s q).2).Adj (old u) (old v) := by
      refine ⟨fun e => h.1 (Fin.ext (congrArg (fun x : Fin (pad s q).1.length => x.val) e)), ?_⟩
      exact h.2.elim (fun h => .inl ((mem _ _).mpr (.inl h)))
        (fun h => .inr ((mem _ _).mpr (.inl h)))
    exact C.valid hadj (congrArg Subtype.val (e.injective huv))

private def endpoints (q : Input)
    (hb : ∀ e ∈ q.2, e.1 < q.1.length ∧ e.2 < q.1.length ∧ e.1 ≠ e.2)
    (i : Fin q.2.length) (s : Fin 2) : Fin q.1.length :=
  ⟨endpointNat q.2 i.val s.val, by
    have h := hb _ (List.getElem_mem (l := q.2) i.isLt)
    simp only [endpointNat, List.getD_eq_getElem _ _ i.isLt]
    split
    · exact h.1
    · exact h.2.1⟩

private def vertexLabel {n m t : ℕ} (ep : Fin m → Fin 2 → Fin n) : Vertex n m t → Label
  | .a i s => (0, i.val, s.val, (ep i s).val)
  | .b i s => (1, i.val, s.val, 0)
  | .p v r => (2, v.val, r.val, 0)
  | .q v r => (3, v.val, r.val, 0)

private theorem edgeTest_vertex {n m t : ℕ} (ep : Fin m → Fin 2 → Fin n) (x y : Vertex n m t) :
    edgeTest (vertexLabel ep x) (vertexLabel ep y) = true ↔ precedes ep x y := by
  cases x <;> cases y <;>
    simp only [vertexLabel, edgeTest, decide_eq_true_eq, precedes] <;> simp [Fin.ext_iff]

private theorem label_vertex (t : ℕ) (q : Input)
    (hb : ∀ e ∈ q.2, e.1 < q.1.length ∧ e.2 < q.1.length ∧ e.1 ≠ e.2)
    (x : Vertex q.1.length q.2.length t) :
    label t q (vertexEquiv _ _ _ x).val = vertexLabel (endpoints q hb) x := by
  have inside {n k} (i : Fin n) (r : Fin k) : i.val * k + r.val < n * k := by
    have h := Nat.mul_le_mul_right k (show i.val + 1 ≤ n from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h
    have := r.isLt
    omega
  have divmod {n k} (i : Fin n) (r : Fin k) :
      (i.val * k + r.val) / k = i.val ∧ (i.val * k + r.val) % k = r.val := by
    have hk : 0 < k := Nat.zero_lt_of_lt r.isLt
    rw [Nat.mul_comm i.val k, Nat.mul_add_div hk, Nat.mul_add_mod, Nat.div_eq_of_lt r.isLt,
      Nat.mod_eq_of_lt r.isLt, Nat.add_zero]
    exact ⟨rfl, rfl⟩
  cases x with
  | a i s =>
    change label t q (s.val + 2 * i.val) = (0, i.val, s.val, endpointNat q.2 i.val s.val)
    rw [Nat.mul_comm 2 i.val, Nat.add_comm s.val]
    obtain ⟨hd, hm⟩ := divmod i s
    simp [label, inside i s, hd, hm]
  | b i s =>
    let m := q.2.length * 2
    change label t q (m + (s.val + 2 * i.val)) = (1, i.val, s.val, 0)
    rw [Nat.mul_comm 2 i.val, Nat.add_comm s.val]
    obtain ⟨hd, hm⟩ := divmod i s
    have h₁ : ¬ m + (i.val * 2 + s.val) < m := by omega
    have h₂ : m + (i.val * 2 + s.val) < m + m := Nat.add_lt_add_left (inside i s) _
    unfold label
    change (if _ then _ else if _ then _ else _) = _
    rw [ite_eq_right h₁, ite_eq_left h₂, Nat.add_sub_cancel_left, hd, hm]
  | p v r =>
    let m := q.2.length * 2
    let a := q.1.length * t
    let k := v.val * t + r.val
    change label t q (m + (m + (r.val + t * v.val))) = (2, v.val, r.val, 0)
    rw [Nat.mul_comm t v.val, Nat.add_comm r.val]
    obtain ⟨hd, hm⟩ := divmod v r
    have h₁ : ¬ m + (m + k) < m := by omega
    have h₂ : ¬ m + (m + k) < m + m := by omega
    have h₃ : m + (m + k) < m + (m + a) :=
      Nat.add_lt_add_left (Nat.add_lt_add_left (inside v r) _) _
    have hs : m + (m + k) - (m + m) = k := by omega
    unfold label
    rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃, hs, hd, hm]
  | q v r =>
    let m := q.2.length * 2
    let a := q.1.length * t
    let k := v.val * t + r.val
    change label t q (m + (m + (a + (r.val + t * v.val)))) = (3, v.val, r.val, 0)
    rw [Nat.mul_comm t v.val, Nat.add_comm r.val]
    obtain ⟨hd, hm⟩ := divmod v r
    have h₁ : ¬ m + (m + (a + k)) < m := by omega
    have h₂ : ¬ m + (m + (a + k)) < m + m := by omega
    have h₃ : ¬ m + (m + (a + k)) < m + (m + a) := by omega
    have hs : m + (m + (a + k)) - (m + (m + a)) = k := by omega
    unfold label
    rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, hs, hd, hm]

private theorem precedes_asymm {n m t : ℕ} (ep : Fin m → Fin 2 → Fin n) {x y : Vertex n m t}
    (h : precedes ep x y) : ¬ precedes ep y x := by
  cases x <;> cases y <;> simp_all [precedes, lt_asymm]

private theorem target_correct (t : ℕ) (ht : 2 ≤ t) (q : Input)
    (hb : ∀ e ∈ q.2, e.1 < q.1.length ∧ e.2 < q.1.length ∧ e.1 ≠ e.2) :
    (WellFormed (target t q) ∧ ComparabilityGraphDimensionRecognitionFeasible (t + 1) (target t q))
      ↔ (edgeGraph q.1.length q.2).Colorable (t + 1) := by
  let e := vertexEquiv q.1.length q.2.length t
  let ep := endpoints q hb
  have hed (x y : Vertex q.1.length q.2.length t) :
      ((e x).val, (e y).val) ∈ (target t q).2 ↔ precedes ep x y := by
    simp only [target, mem_enumEdges, (e x).isLt, (e y).isLt, true_and, e, ep, label_vertex t q hb,
      edgeTest_vertex]
  have hbound {x y : ℕ} (h : (x, y) ∈ (target t q).2) :
      x < (target t q).1 ∧ y < (target t q).1 := by
    exact ⟨(mem_enumEdges.mp h).1, (mem_enumEdges.mp h).2.1⟩
  have hwell : WellFormed (target t q) := by
    refine ⟨enumEdges_nodup _ _, ?_⟩
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := hbound h
    obtain ⟨u, hu⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨v, hv⟩ := e.surjective ⟨y, hy⟩
    have hx' : (e u).val = x := congrArg Fin.val hu
    have hy' : (e v).val = y := congrArg Fin.val hv
    rw [← hx', ← hy'] at h ⊢
    have h' := (hed _ _).mp h
    refine ⟨(e u).isLt, (e v).isLt, ?_, mt (hed _ _).mp (precedes_asymm ep h')⟩
    intro he
    have euv := e.injective (Fin.ext he)
    subst v
    exact precedes_asymm ep h' h'
  have hg (x y : Vertex q.1.length q.2.length t) :
      (Graph (target t q)).Adj (e x) (e y) ↔ joined ep x y := by
    change (e x ≠ e y ∧ (((e x).val, (e y).val) ∈ (target t q).2 ∨
      ((e y).val, (e x).val) ∈ (target t q).2)) ↔ _
    rw [hed, hed, joined]
    refine and_iff_right_of_imp ?_
    intro h hxy
    have := e.injective hxy
    subst y
    exact h.elim (fun h => precedes_asymm ep h h) (fun h => precedes_asymm ep h h)
  have unpack (i : Fin q.2.length) :
      (ep i 0).val = q.2[i.val].1 ∧ (ep i 1).val = q.2[i.val].2 := by
    simp [ep, endpoints, endpointNat]
  have color_iff : (edgeGraph q.1.length q.2).Colorable (t + 1) ↔
      ∃ f : Fin q.1.length → Fin (t + 1), ∀ i, f (ep i 0) ≠ f (ep i 1) := by
    constructor
    · rintro ⟨C⟩
      refine ⟨C, fun i => C.valid ⟨?_, .inl ?_⟩⟩
      · intro h
        have hn := (hb _ (List.getElem_mem (l := q.2) i.isLt)).2.2
        exact hn ((unpack i).1.symm.trans ((congrArg Fin.val h).trans (unpack i).2))
      · simp [(unpack i).1, (unpack i).2, List.getElem_mem]
    · rintro ⟨f, hf⟩
      have ordered (u v : Fin q.1.length) (h : (u.val, v.val) ∈ q.2) : f u ≠ f v := by
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
        let j : Fin q.2.length := ⟨i, hi⟩
        have hu : ep j 0 = u := Fin.ext ((unpack j).1.trans (congrArg Prod.fst he))
        have hv : ep j 1 = v := Fin.ext ((unpack j).2.trans (congrArg Prod.snd he))
        simpa [hu, hv] using hf j
      exact ⟨SimpleGraph.Coloring.mk f fun {u v} h =>
        h.2.elim (ordered u v) (fun h => (ordered v u h).symm)⟩
  rw [and_iff_right hwell, color_iff]
  exact ⟨coloring_of_dimension ht hg, fun ⟨_, hf⟩ => dimension_of_coloring ht hg hf⟩

/-! ### Polynomial time -/

open PolyRaw (pair const)

private theorem raw_proj₁ {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {g : α → β × γ} (h : PolyRaw g) : PolyRaw (fun x => (g x).1) :=
  h.comp PolyRaw.fst

private theorem raw_proj₂ {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {g : α → β × γ} (h : PolyRaw g) : PolyRaw (fun x => (g x).2) :=
  h.comp PolyRaw.snd

private theorem raw_binary {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {op : ℕ × ℕ → β} (ho : PolyRaw op) {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => op (f x, g x)) := (pair hf hg).comp ho

private theorem raw_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} (hf : PolyRaw f) : PolyRaw (fun x => (f x).length) := hf.comp PolyRaw.length

private theorem raw_getD {α : Type} [BitstringEncoding α] (default : α) :
    PolyRaw (fun p : List α × ℕ => p.1.getD p.2 default) := by
  have hhead : PolyRaw (fun l : List α => l.headD default) := by
    refine ⟨fun x => if x.isEmpty then bitEncode default else FrameLoop.firstFrame x,
      FrameLoop.polyIte FrameLoop.polyIsEmpty (polyConst _) FrameLoop.polyFirstFrame, ?_⟩
    intro l
    cases l with
    | nil => rfl
    | cons a l =>
      have hn : delimit (bitEncode a) ≠ [] := by
        intro h
        have hl := length_delimit (bitEncode a)
        rw [h, List.length_nil] at hl
        omega
      simp [PolyRaw.encode_cons, hn]
  refine (PolyRaw.dropTakeOne.comp hhead).congr fun ⟨l, i⟩ => ?_
  have h (xs : List α) : (xs.take 1).headD default = xs.getD 0 default := by cases xs <;> rfl
  rw [h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem raw_original : PolyRaw original := by
  have hmap : PolyRaw (fun p : UnaryInput × (List Bool × List Bool) =>
      (p.2.1.length, p.2.2.length)) :=
    pair (raw_length (raw_proj₁ PolyRaw.snd)) (raw_length (raw_proj₂ PolyRaw.snd))
  exact pair PolyRaw.fst (PolyRaw.listMap PolyRaw.snd hmap)

private theorem length_le_input (q : Input) : q.1.length ≤ (bitEncode q).length ∧
    q.2.length ≤ (bitEncode q).length := by
  have h₁ := PolyRaw.length_le_encode_list q.1
  have h₂ := PolyRaw.length_le_encode_list q.2
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private theorem raw_pad (s : ℕ) : PolyRaw (pad s) := by
  have added (p : ℕ) : PolyRaw (fun q : Input =>
      (List.range (q.1.length + p)).map fun v => (v, q.1.length + p)) := by
    have hn : PolyRaw (fun q : Input => q.1.length + p) :=
      raw_binary BinaryNatArith.natAdd_raw (raw_length PolyRaw.fst) (const p)
    exact PolyRaw.listMap (PolyRaw.range hn (Polynomial.X + Polynomial.C p) fun q => by
      simpa using Nat.add_le_add_right (length_le_input q).1 p)
      (pair PolyRaw.snd (PolyRaw.fst.comp hn))
  have addAll (l : List ℕ) : PolyRaw (fun q : Input =>
      l.flatMap fun p => (List.range (q.1.length + p)).map fun v => (v, q.1.length + p)) := by
    induction l with
    | nil => exact PolyRaw.nil
    | cons p l ih => exact PolyRaw.append (added p) ih
  exact pair (PolyRaw.append PolyRaw.fst (const _)) (PolyRaw.append PolyRaw.snd (addAll _))

private theorem raw_label (t : ℕ) : PolyRaw (fun p : Input × ℕ => label t p.1 p.2) := by
  have hx : PolyRaw (fun p : Input × ℕ => p.2) := PolyRaw.snd
  have hes : PolyRaw (fun p : Input × ℕ => p.1.2) := raw_proj₂ PolyRaw.fst
  have hv : PolyRaw (fun p : Input × ℕ => p.1.1) := raw_proj₁ PolyRaw.fst
  have hm := raw_binary BinaryNatArith.natMul_raw (raw_length hes) (const 2)
  have ha := raw_binary BinaryNatArith.natMul_raw (raw_length hv) (const t)
  have h₂ := raw_binary BinaryNatArith.natAdd_raw hm hm
  have h₃ := raw_binary BinaryNatArith.natAdd_raw hm (raw_binary BinaryNatArith.natAdd_raw hm ha)
  have pack (a b : ℕ) (g : Input × ℕ → ℕ) (hg : PolyRaw g) :
      PolyRaw (fun p => (a, g p / b, g p % b, (0 : ℕ))) :=
    pair (const a) (pair (raw_binary BinaryNatArith.natDiv_raw hg (const b))
      (pair (raw_binary BinaryNatArith.natMod_raw hg (const b)) (const 0)))
  have hi := raw_binary BinaryNatArith.natDiv_raw hx (const 2)
  have hs := raw_binary BinaryNatArith.natMod_raw hx (const 2)
  have he := (pair hes hi).comp (raw_getD ((0, 0) : ℕ × ℕ))
  have huv := PolyRaw.ite (raw_binary PolyRaw.natEq hs (const 0)) (raw_proj₁ he) (raw_proj₂ he)
  refine (PolyRaw.ite (raw_binary PolyRaw.natLt hx hm)
    (pair (const 0) (pair hi (pair hs huv))) <|
    PolyRaw.ite (raw_binary PolyRaw.natLt hx h₂)
      (pack 1 2 _ (raw_binary BinaryNatArith.natSub_raw hx hm)) <|
    PolyRaw.ite (raw_binary PolyRaw.natLt hx h₃)
      (pack 2 t _ (raw_binary BinaryNatArith.natSub_raw hx h₂))
      (pack 3 t _ (raw_binary BinaryNatArith.natSub_raw hx h₃))).congr ?_
  rintro ⟨q, x⟩
  simp [label, endpointNat, decide_eq_true_eq]

private theorem raw_edgeTest : PolyRaw (fun p : Label × Label => edgeTest p.1 p.2) := by
  let and := @PolyRaw.boolOp (Label × Label) _ Bool.and
  let or := @PolyRaw.boolOp (Label × Label) _ Bool.or
  have hnot {g : Label × Label → Bool} (h : PolyRaw g) : PolyRaw (fun q => !g q) :=
    (PolyRaw.boolOp (fun a _ => !a) h (const false)).congr fun _ => rfl
  have hk := raw_proj₁ (PolyRaw.fst (α := Label) (β := Label))
  have hl := raw_proj₁ (PolyRaw.snd (α := Label) (β := Label))
  have hi := raw_proj₁ (raw_proj₂ (PolyRaw.fst (α := Label) (β := Label)))
  have hj := raw_proj₁ (raw_proj₂ (PolyRaw.snd (α := Label) (β := Label)))
  have hs := raw_proj₁ (raw_proj₂ (raw_proj₂ (PolyRaw.fst (α := Label) (β := Label))))
  have hr := raw_proj₁ (raw_proj₂ (raw_proj₂ (PolyRaw.snd (α := Label) (β := Label))))
  have hv := raw_proj₂ (raw_proj₂ (raw_proj₂ (PolyRaw.fst (α := Label) (β := Label))))
  have hkl (a b : ℕ) := and (raw_binary PolyRaw.natEq hk (const a))
    (raw_binary PolyRaw.natEq hl (const b))
  have hlt := raw_binary PolyRaw.natLt hi hj
  have heq := and (raw_binary PolyRaw.natEq hi hj) (hnot (raw_binary PolyRaw.natEq hs hr))
  refine (or (or (or (or (and (hkl 0 1) (or hlt heq))
    (and (hkl 0 3) (raw_binary PolyRaw.natEq hv hj)))
    (and (hkl 1 1) hlt)) (hkl 2 1))
    (and (and (hkl 2 3) (raw_binary PolyRaw.natEq hi hj))
      (hnot (raw_binary PolyRaw.natEq hs hr)))).congr ?_
  rintro ⟨⟨k, i, s, v⟩, ⟨l, j, r, w⟩⟩
  simp [edgeTest, Bool.decide_and, Bool.decide_or, ne_eq, decide_not, Bool.and_assoc,
    Bool.or_assoc]

private theorem raw_target (t : ℕ) : PolyRaw (target t) := by
  let N (q : Input) := vertexCount q.1.length q.2.length t
  have hm := raw_binary BinaryNatArith.natMul_raw
    (raw_length (PolyRaw.snd (α := List Bool) (β := List (ℕ × ℕ)))) (const 2)
  have ha := raw_binary BinaryNatArith.natMul_raw
    (raw_length (PolyRaw.fst (α := List Bool) (β := List (ℕ × ℕ)))) (const t)
  have hn : PolyRaw N := raw_binary BinaryNatArith.natAdd_raw hm <|
    raw_binary BinaryNatArith.natAdd_raw hm (raw_binary BinaryNatArith.natAdd_raw ha ha)
  have hrange := PolyRaw.range hn (Polynomial.C (4 + 2 * t) * Polynomial.X) (fun q => by
    obtain ⟨h₁, h₂⟩ := length_le_input q
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    let L := (bitEncode q).length
    calc
      N q ≤ L * 2 + (L * 2 + (L * t + L * t)) := by
        dsimp only [N, vertexCount]
        gcongr
      _ = (4 + 2 * t) * L := by ring)
  refine pair hn (PolyRaw.listFlatMap hrange ?_)
  let cell (p : (Input × ℕ) × ℕ) := if edgeTest (label t p.1.1 p.1.2) (label t p.1.1 p.2) then
    [(p.1.2, p.2)] else []
  have hright : PolyRaw (fun p : (Input × ℕ) × ℕ => label t p.1.1 p.2) :=
    (pair (raw_proj₁ PolyRaw.fst) PolyRaw.snd).comp (raw_label t)
  have hcell : PolyRaw cell := PolyRaw.ite
    ((pair (PolyRaw.fst.comp (raw_label t)) hright).comp raw_edgeTest)
    (PolyRaw.singleton (pair (raw_proj₂ PolyRaw.fst) PolyRaw.snd)) PolyRaw.nil
  refine (PolyRaw.listFlatMap (f := fun p j => cell (p, j))
    (PolyRaw.fst.comp hrange) hcell).congr fun p => ?_
  induction List.range (N p.1) with
  | nil => rfl
  | cons j js ih =>
    by_cases h : edgeTest (label t p.1 p.2) (label t p.1 j) = true <;>
      simp [cell, h, ← ih]

-- Read the unary graph into the canonical encoding of `UnaryInput`.
private def escape : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: escape xs

private def parseStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, escape [true, false, false])
  | 0, false => (1, [false])
  | 1, true => (1, escape (escape [true, false, false]))
  | 1, false => (2, [true, false])
  | 2, true => (2, escape [true, false, false])
  | 2, false => (1, [false])

private def parse (q : Fin 3) := scan parseStep (fun _ => []) q

private def unary (n : ℕ) : List Bool := List.replicate n false

private theorem parse_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    parse 0 (encodeE n es) =
      bitEncode ((unary n, es.map fun e => (unary e.1, unary e.2)) : UnaryInput) := by
  have readV (v : ℕ) (rv : List Bool) : parse 2 (List.replicate v true ++ false :: rv) =
      delimit (bitEncode (unary v)) ++ parse 1 rv := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change escape [true, false, false] ++ parse 2 (List.replicate v true ++ false :: rv) = _
      rw [ih]
      rfl
  have readU (u v : ℕ) (rv : List Bool) :
      parse 1 (List.replicate u true ++ false :: (List.replicate v true ++ false :: rv)) =
      delimit (bitEncode ((unary u, unary v) : List Bool × List Bool)) ++ parse 1 rv := by
    induction u with
    | zero =>
      change true :: false :: parse 2 (List.replicate v true ++ false :: rv) = _
      rw [readV v rv]
      rfl
    | succ u ih =>
      change escape (escape [true, false, false]) ++
        parse 1 (List.replicate u true ++ false :: (List.replicate v true ++ false :: rv)) = _
      rw [ih]
      rfl
  have readEdges : parse 1 (edgeBits es) = bitEncode (es.map fun e => (unary e.1, unary e.2)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change parse 1 ((List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) ++
        edgeBits es) = _
      rw [List.append_assoc, List.cons_append, List.append_assoc, List.cons_append,
        List.nil_append, readU, ih]
      rfl
  have readN (r : List Bool) : parse 0 (List.replicate n true ++ false :: r) =
      delimit (bitEncode (unary n)) ++ parse 1 r := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change escape [true, false, false] ++ parse 0 (List.replicate n true ++ false :: r) = _
      rw [ih]
      rfl
  rw [encodeE_eq, readN, readEdges, PolyRaw.encode_prod]

private theorem original_unary (n : ℕ) (es : List (ℕ × ℕ)) :
    original (unary n, es.map fun e => (unary e.1, unary e.2)) = (unary n, es) := by
  simp [original, unary, List.map_map, Function.comp_def]

/-- **SAT reduces to RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d, for every
fixed d ≥ 3.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1982) (abstract: deciding whether a partial order
has dimension 3 is NP-complete); per ISGCI, class gc_907 (comparability graphs of dimension $d$
posets), Recognition is NP-complete (class references: Yannakakis 1982; Trotter 1992). The
comparability-graph form and the cases $d \ge 4$ are derived from these. -/
public theorem satDec_polyManyOneRed_comparabilityGraphDimensionRecognition (d : ℕ)
    (_hd : 3 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (comparabilityGraphDimensionRecognitionDec d) := by
  cases d with
  | zero => omega
  | succ t =>
    have ht : 2 ≤ t := by omega
    let s := t - 2
    have hs : 3 + s = t + 1 := by dsimp [s]; omega
    obtain ⟨g, hg, hge⟩ := (raw_original.comp (raw_pad s)).comp (raw_target t)
    refine ⟨fun x => g (parse 0 (reduceCol x)),
      (isPolyTime_reduceCol.comp (polyScan parseStep (fun _ => []) 0)).comp hg, ?_⟩
    intro x
    change Cslib.CookLevin.satDec x = comparabilityGraphDimensionRecognitionDec (t + 1)
      (g (parse 0 (reduceCol x)))
    obtain ⟨n, es, he, hb⟩ :=
      MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness.reduceCol_range x
    let q : Input := (unary n, es)
    have hq : q.1.length = n := by simp [q, unary]
    have hpad := padding_correct (q := q) (s := s) (by simpa only [hq] using hb)
    have hbounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
    rw [satDec_eq_col3Dec_reduceCol, he, parse_encodeE, hge]
    simp only [original_unary]
    rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hbounds]
    change _ ↔ comparabilityGraphDimensionRecognitionDec (t + 1) (bitEncode (target t (pad s q))) =
      true
    simp only [comparabilityGraphDimensionRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
    rw [target_correct t ht _ hpad.1, ← hs]
    exact (congrArg (fun k => (edgeGraph k es).Colorable 3) hq.symm).to_iff.trans hpad.2

end MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition
