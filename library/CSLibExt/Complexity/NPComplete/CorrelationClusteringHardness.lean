/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CorrelationClustering
public import CSLibExt.Computability.CookLevin

import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# SAT reduces to CORRELATION CLUSTERING

The reduction is by way of 3-colorability.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CorrelationClustering

open Finset BitstringEncoding ComplexityTheory Computability Cslib.Complexity.Karp

private abbrev Bits := List Bool

private def tally {A : Type} (l : List (Bool × A)) (p : Bool × A → Bool × A → Bool)
    (b : Bool) : Bits :=
  l.flatMap fun x => l.flatMap fun y =>
    if ((x.1 == y.1) == b) && p x y then [false] else []

private def output {A : Type} (l : List (Bool × A)) (p : Bool × A → Bool × A → Bool) : Bits :=
  let u := (tally l p false).length
  let v := (tally l p true).length
  if decide (v ≤ u) then bitEncode (l.map (fun x => l.map (p x)), (u - v) / 2) else []

section Cost

variable {A : Type} [finA : Fintype A] [decA : DecidableEq A]

private abbrev V (A : Type) := Bool × A

private def sign (b : Bool) : ℤ := if b then -1 else 1

private def miss (b : Bool) (i j : V A) : ℤ :=
  if (b = true ∧ i ≠ j) ∨ (b = false ∧ i = j) then 1 else 0

private def excess (p : V A → V A → Bool) (c : V A → V A) (x y : V A) : ℤ :=
  if (x.1 == y.1) == p x y then 2 * miss (p x y) (c x) (c y) else 0

private def weight (p : V A → V A → Bool) (b : Bool) (x y : V A) : ℤ :=
  if ((x.1 == y.1) == b) && p x y then 1 else 0

private def net (c : V A → V A) (k : V A) : ℤ :=
  ∑ x, if c x = k then sign x.1 else 0

private theorem net_sq (c : V A → V A) :
    ∑ k, net c k ^ 2 = ∑ x, ∑ y, if c x = c y then sign x.1 * sign y.1 else 0 := by
  simp only [net, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [ite_mul, mul_ite, eq_comm, mul_comm]

private theorem net_zero (c : V A → V A) :
    (∀ k, net c k = 0) ↔ ∃ σ : Equiv.Perm A, ∀ a, c (true, σ a) = c (false, a) := by
  let f (a : A) := c (false, a)
  let g (a : A) := c (true, a)
  have hz (k : V A) : net c k = 0 ↔
      Fintype.card {a // f a = k} = Fintype.card {a // g a = k} := by
    rw [net, Fintype.sum_prod_type, Fintype.sum_bool]
    conv_rhs => rw [eq_comm]
    simp [sign, f, g, ← sum_filter, Fintype.card_subtype, neg_add_eq_zero]
  constructor
  · intro h
    let e (k : V A) : {a // f a = k} ≃ {a // g a = k} :=
      Fintype.equivOfCardEq ((hz k).mp (h k))
    exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  · rintro ⟨σ, hσ⟩ k
    exact (hz k).mpr (Fintype.card_congr (σ.subtypeEquiv fun a => by simp [g, f, hσ]))

private theorem cost_iff (p : V A → V A → Bool) (c : V A → V A) :
    (∑ x, ∑ y, miss (p x y) (c x) (c y)) + (∑ x, ∑ y, weight p true x y) ≤
        (∑ x, ∑ y, weight p false x y) ↔
      (∃ σ : Equiv.Perm A, ∀ a, c (true, σ a) = c (false, a)) ∧
        ∀ x y, (x.1 == y.1) = p x y → (c x = c y ↔ p x y = true) := by
  have eq (x y : V A) : miss (p x y) (c x) (c y) + weight p true x y =
      weight p false x y + (if c x = c y then sign x.1 * sign y.1 else 0) + excess p c x y := by
    by_cases h : c x = c y <;> cases hp : p x y <;> cases hx : x.1 <;> cases hy : y.1 <;>
      simp [miss, sign, weight, excess, h, hp, hx, hy]
  have he := congrArg (fun f : V A → V A → ℤ => ∑ x, ∑ y, f x y) (funext fun x => funext (eq x))
  simp only [sum_add_distrib, ← net_sq] at he
  have nn (x y : V A) : 0 ≤ excess p c x y := by unfold excess miss; split_ifs <;> decide
  have hs := sum_nonneg (s := univ) fun k _ => sq_nonneg (net c k)
  have hn (x : V A) := sum_nonneg (s := univ) fun y _ => nn x y
  have ht := sum_nonneg (s := univ) fun x _ => hn x
  rw [he, ← net_zero]
  have hz : (∑ k, net c k ^ 2) + (∑ x, ∑ y, excess p c x y) = 0 ↔
      (∀ k, net c k = 0) ∧ ∀ x y, (x.1 == y.1) = p x y → (c x = c y ↔ p x y = true) := by
    rw [add_eq_zero_iff_of_nonneg hs ht, sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _),
      sum_eq_zero_iff_of_nonneg (fun x _ => hn x)]
    simp only [mem_univ, forall_true_left, sq_eq_zero_iff,
      sum_eq_zero_iff_of_nonneg (fun y _ => nn _ y)]
    apply and_congr_right'
    refine forall_congr' fun x => forall_congr' fun y => ?_
    by_cases h : c x = c y <;> cases hp : p x y <;> cases hx : (x.1 == y.1) <;>
      simp [excess, miss, hx, hp, h]
  rw [← hz]
  omega

private def Realized (p : V A → V A → Bool) : Prop :=
  ∃ c : V A → V A, (∃ σ : Equiv.Perm A, ∀ a, c (true, σ a) = c (false, a)) ∧
    ∀ x y, (x.1 == y.1) = p x y → (c x = c y ↔ p x y = true)

omit decA in
private theorem tally_length (l : List (V A)) (hl : l.Nodup) (ha : ∀ x, x ∈ l)
    (p : V A → V A → Bool) (b : Bool) :
    ((tally l p b).length : ℤ) = ∑ x, ∑ y, weight p b x y := by
  classical
  have hu : l.toFinset = univ := by ext; simp [ha]
  simp only [tally, List.length_flatMap, ← List.sum_toFinset _ hl, hu, Nat.cast_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold weight
  split <;> simp

private theorem double_cost (i : CorrelationClusteringInstance) (p : V A → V A → Bool)
    (e : Fin i.1.length ≃ V A) (h : ∀ u v : Fin i.1.length, label i u v = p (e u) (e v))
    (hs : ∀ x y, p x y = p y x) (hr : ∀ x, p x x = true)
    (c : V A → V A) :
    2 * (disagreements i (e.symm ∘ c ∘ e) : ℤ) = ∑ x, ∑ y, miss (p x y) (c x) (c y) := by
  let f (u v : Fin i.1.length) := if u < v then miss (p (e u) (e v)) (c (e u)) (c (e v)) else 0
  have hh : (disagreements i (e.symm ∘ c ∘ e) : ℤ) = ∑ u, ∑ v, f u v := by
    rw [disagreements, ← sum_boole, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [f, miss, h, ite_and]
  rw [hh, two_mul]
  conv_lhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine Fintype.sum_equiv e _ _ fun u => ?_
  rw [← sum_add_distrib]
  refine Fintype.sum_equiv e _ _ fun v => ?_
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp [f, hlt, hlt.not_gt]
  · simp [f, miss, hr]
  · simp only [f, hgt, hgt.not_gt, ite_true, ite_false, add_zero, hs (e v) (e u)]
    simp only [miss, eq_comm, ne_eq]

omit finA decA in
private theorem output_iff (l : List (V A)) (hl : l.Nodup) (ha : ∀ x, x ∈ l)
    (p : V A → V A → Bool) (hs : ∀ x y, p x y = p y x) (hr : ∀ x, p x x = true) :
    correlationClusteringDec (output l p) = true ↔ Realized p := by
  classical
  let enum : Fintype A := Fintype.ofList (l.map Prod.snd) fun a =>
    List.mem_map.mpr ⟨(true, a), ha _, rfl⟩
  let u := (tally l p false).length
  let v := (tally l p true).length
  let i : CorrelationClusteringInstance := (l.map (fun x => l.map (p x)), (u - v) / 2)
  have hi : i.1.length = l.length := List.length_map _
  let e := (finCongr hi).trans (hl.getEquivOfForallMemList l ha)
  have h (a b : Fin i.1.length) : label i a b = p (e a) (e b) := by
    have hb : b.val < l.length := hi ▸ b.isLt
    change (i.1.getD a.val []).getD b.val false = _
    rw [List.getD_eq_getElem _ _ a.isLt]
    simp only [i, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map]
    rfl
  have hw : WellFormed i := by
    refine ⟨?_, fun a ha b hb => ?_⟩
    · intro r hr
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
      exact (List.length_map _).trans hi.symm
    · rw [h ⟨a, ha⟩ ⟨b, hb⟩, h ⟨b, hb⟩ ⟨a, ha⟩, hs]
  have hc (c : V A → V A) := cost_iff p c
  simp_rw [← double_cost i p e h hs hr, ← tally_length l hl ha] at hc
  have key : Realized p ↔ v ≤ u ∧ CorrelationClusteringFeasible i := by
    constructor
    · rintro ⟨c, h₁, h₂⟩
      have hh := (hc c).mpr ⟨h₁, h₂⟩
      change _ + (v : ℤ) ≤ (u : ℤ) at hh
      exact ⟨by omega, e.symm ∘ c ∘ e, show _ ≤ (u - v) / 2 by omega⟩
    · rintro ⟨hv, c, hc'⟩
      refine ⟨e ∘ c ∘ e.symm, (hc _).mp ?_⟩
      rw [show e.symm ∘ (e ∘ c ∘ e.symm) ∘ e = c by ext; simp]
      change _ + (v : ℤ) ≤ (u : ℤ)
      change disagreements i c ≤ (u - v) / 2 at hc'
      omega
  rw [key]
  change correlationClusteringDec (if decide (v ≤ u) then bitEncode i else []) = true ↔ _
  by_cases hv : v ≤ u
  · simp [hv, correlationClusteringDec, hw]
  · rw [ite_eq_right (by simpa using hv)]
    exact iff_of_false Bool.false_ne_true (fun h => hv h.1)

end Cost

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bin (d : ℕ) := Fin d × Fin 3
private abbrev Pos (d : ℕ) := Bin d × Fin (d + 1)
private abbrev Key := (ℕ × ℕ) × ℕ

private def key {d : ℕ} (a : Pos d) : Key := ((a.1.1.val, a.1.2.val), a.2.val)

private def tie (d : ℕ) (a b : Key) : Bool :=
  decide (a.1.1 = b.1.1) && decide (a.1.2 = b.1.2) &&
    (decide (a.2 = b.2) || (decide (a.1.2 = 0) && !decide (a.2 = d) && !decide (b.2 = d)))

private def fits (d : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool) (a b : Key) : Bool :=
  if decide (a.2 = d) then decide (a.1.1 = b.1.1) && decide (a.1.2 = b.1.2)
  else if decide (a.1.2 = 0) then decide (a.1.1 = b.1.1)
  else if decide (a.1.2 = 1) && decide (a.1.1 < 3) then test a.2 a.1.1 b.1.1 b.1.2
  else true

private def paint (d : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool) : V Key → V Key → Bool
  | (false, a), (false, b) => tie d a b
  | (true, a), (true, b) => decide (a.1.1 = b.1.1) && decide (a.1.2 = b.1.2)
  | (false, a), (true, b) => fits d test a b
  | (true, b), (false, a) => fits d test a b

private def checkEdge (es : Edges) (j k v r : ℕ) : Bool :=
  if h : j < es.length then decide (k = r ∧ (v = es[j].1 ∨ v = es[j].2)) else true

variable {d : ℕ}

private def board (d : ℕ) (es : Edges) (x y : V (Pos d)) : Bool :=
  paint d (checkEdge es) (x.1, key x.2) (y.1, key y.2)

private theorem tie_iff (a b : Pos d) : tie d (key a) (key b) = true ↔
    a.1 = b.1 ∧ (a.2 = b.2 ∨ (a.1.2 = 0 ∧ a.2 ≠ Fin.last d ∧ b.2 ≠ Fin.last d)) := by
  simp only [tie, key, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Prod.ext_iff, ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last, and_assoc]
  grind

private theorem slot_iff (es : Edges) (a b : Pos d) :
    board d es (true, a) (true, b) = true ↔ a.1 = b.1 := by
  simp only [board, paint, key, Bool.and_eq_true, Prod.ext_iff, Fin.ext_iff]
  grind

private theorem board_symm (es : Edges) (x y : V (Pos d)) : board d es x y = board d es y x := by
  obtain ⟨b, a⟩ := x
  obtain ⟨c, z⟩ := y
  cases b <;> cases c
  · apply Bool.eq_iff_iff.mpr
    change tie d (key a) (key z) = true ↔ tie d (key z) (key a) = true
    rw [tie_iff, tie_iff]
    grind
  · rfl
  · rfl
  · rw [Bool.eq_iff_iff, slot_iff, slot_iff, eq_comm]

private def Packing (d : ℕ) (es : Edges) : Prop :=
  ∃ σ : Equiv.Perm (Pos d), (∀ a, fits d (checkEdge es) (key a) (key (σ a)) = true) ∧
    ∀ a b, tie d (key a) (key b) = true → (σ a).1 = (σ b).1

private theorem realized_iff (es : Edges) : Realized (board d es) ↔ Packing d es := by
  constructor
  · rintro ⟨c, ⟨σ, hσ⟩, hc⟩
    have cross (a b : Pos d) (h : c (false, a) = c (true, b)) :
        fits d (checkEdge es) (key a) (key b) = true := by
      change board d es (false, a) (true, b) = true
      cases he : board d es (false, a) (true, b) with
      | true => rfl
      | false => exact (Bool.false_ne_true (he.symm.trans
          ((hc (false, a) (true, b) he.symm).mp h))).elim
    have same (a b : Pos d) (h : a.1 = b.1) : c (true, a) = c (true, b) := by
      have hb := (slot_iff es a b).mpr h
      exact (hc (true, a) (true, b) hb.symm).mpr hb
    have pin (k : Bin d) (b : Pos d) (h : c (false, k, Fin.last d) = c (true, b)) : k = b.1 := by
      have ha := cross _ _ h
      simp only [fits, key, Fin.val_last, decide_true, ite_true, Bool.and_eq_true] at ha
      exact Prod.ext (Fin.ext (of_decide_eq_true ha.1)) (Fin.ext (of_decide_eq_true ha.2))
    refine ⟨σ, fun a => cross _ _ (hσ a).symm, fun a b ht => ?_⟩
    have ht' : board d es (false, a) (false, b) = true := ht
    let t : Pos d := ((σ a).1, Fin.last d)
    have he : (σ t).1 = (σ a).1 := (pin _ _ (hσ t).symm).symm
    have hab := (hc (false, a) (false, b) ht'.symm).mpr ht'
    exact pin _ _ ((hσ t).symm.trans ((same _ _ he).trans ((hσ a).trans
      (hab.trans (hσ b).symm))))
  · rintro ⟨σ, hf, ht⟩
    let c : V (Pos d) → V (Pos d) := fun x =>
      (true, (if x.1 then x.2 else σ x.2).1, Fin.last d)
    refine ⟨c, ⟨σ, fun a => rfl⟩, ?_⟩
    have cross (a b : Pos d) (h : false = board d es (false, a) (true, b)) :
        c (false, a) ≠ c (true, b) := by
      intro he
      have hb : (σ a).1 = b.1 := congrArg (fun x : V (Pos d) => x.2.1) he
      have ha := hf a
      simp only [fits, key, hb] at ha
      exact Bool.false_ne_true (h.trans ha)
    rintro ⟨b, a⟩ ⟨b', z⟩ h
    cases b <;> cases b'
    · have hz : tie d (key a) (key z) = true := h.symm
      exact iff_of_true (by simp [c, ht a z hz]) h.symm
    · exact iff_of_false (cross _ _ h) (by rw [← h]; exact Bool.false_ne_true)
    · exact iff_of_false (Ne.symm (cross z a h)) (by rw [← h]; exact Bool.false_ne_true)
    · exact iff_of_true (by simp [c, (slot_iff es a z).mp h.symm]) h.symm

private theorem pack_of_colors {es : Edges} (hd : 3 ≤ d) (hm : es.length ≤ d)
    (hb : ∀ e ∈ es, e.1 < d ∧ e.2 < d) {c : ℕ → Fin 3} (hc : ColProper c es) :
    Packing d es := by
  have pick (j : Fin es.length) (k : Fin 3) :
      ∃ v : Fin d, c v.val ≠ k ∧ (v.val = (es.get j).1 ∨ v.val = (es.get j).2) := by
    have hj := hb _ (es.get_mem j)
    by_cases h : c (es.get j).1 = k
    · exact ⟨⟨_, hj.2⟩, fun he => hc _ (es.get_mem j) (h.trans he.symm), .inr rfl⟩
    · exact ⟨⟨_, hj.1⟩, h, .inl rfl⟩
  choose v hv using pick
  let R := Bin d ⊕ (Fin d × Fin d) ⊕ (Fin es.length × Fin 3)
  let item : R → Pos d := Sum.elim (fun b => (b, Fin.last d)) (Sum.elim
    (fun a => ((a.1, 0), a.2.castSucc))
    (fun t => ((t.2.castLE hd, 1), (t.1.castLE hm).castSucc)))
  let dest : R → Pos d := Sum.elim (fun b => (b, Fin.last d)) (Sum.elim
    (fun a => ((a.1, c a.1.val), a.2.castSucc))
    (fun t => ((v t.1 t.2, t.2), (t.1.castLE hm).castSucc)))
  have hi : Function.Injective item := by
    rintro (b | a | t) (b' | a' | t') h <;>
      simp only [item, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, Fin.val_last,
        Fin.val_castSucc, Fin.val_castLE, Fin.val_zero, Fin.val_one] at h <;> grind
  have he : Function.Injective dest := by
    have hne (j k) := (hv j k).1
    rintro (b | a | t) (b' | a' | t') h <;>
      simp only [dest, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.castSucc_inj,
        Fin.castLE_inj, Fin.castSucc_ne_last] at h <;> grind
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair item dest hi he
  have heavy (u : Fin d) (j : Fin (d + 1)) (hj : j.val ≠ d) :
      σ ((u, 0), j) = ((u, c u.val), j) := hσ (.inr (.inl (u, ⟨j.val, by omega⟩)))
  refine ⟨σ, ?_, ?_⟩
  · rintro ⟨⟨u, k⟩, j⟩
    by_cases hj : j.val = d
    · have hj' : j = Fin.last d := Fin.ext hj
      subst j
      rw [show σ ((u, k), Fin.last d) = ((u, k), Fin.last d) from hσ (.inl (u, k))]
      simp [fits, key]
    by_cases hk : k.val = 0
    · have hk' : k = 0 := Fin.ext hk
      subst k
      rw [heavy _ _ hj]
      simp [fits, key, hj]
    simp only [fits, key, hj, hk, decide_false, Bool.false_eq_true, ite_false,
      Bool.and_eq_true]
    split
    · rename_i h
      have hk' : k = 1 := Fin.ext (of_decide_eq_true h.1)
      subst k
      unfold checkEdge
      split
      · rename_i hlt
        let i : Fin es.length := ⟨j.val, hlt⟩
        let r : Fin 3 := ⟨u.val, of_decide_eq_true h.2⟩
        have eq : σ ((u, 1), j) = ((v i r, r), j) := hσ (.inr (.inr (i, r)))
        rw [eq, decide_eq_true_eq]
        exact ⟨rfl, (hv i r).2⟩
      · rfl
    · rfl
  · rintro ⟨⟨u, k⟩, j⟩ ⟨⟨w, r⟩, l⟩ h
    obtain ⟨h₁, h₂⟩ := (tie_iff _ _).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    rcases h₂ with h | ⟨hk, hj, hl⟩
    · rw [show j = l from h]
    · change k = 0 at hk
      subst k
      rw [heavy _ _ (fun e => hj (Fin.ext e)), heavy _ _ (fun e => hl (Fin.ext e))]

private theorem colors_of_pack {es : Edges} (hd : 3 ≤ d) (hm : es.length ≤ d)
    (h : Packing d es) : ∃ c, ColProper c es := by
  obtain ⟨σ, hf, ht⟩ := h
  let col (v : Fin d) := (σ ((v, 0), 0)).1.2
  have full (v : Fin d) (a : Pos d) (ha : (σ a).1 = (v, col v)) (hk : a.1.2 = 1)
      (hj : a.2.val < d) : False := by
    let f (j : Fin (d + 1)) : Pos d := ((v, if j.val = d then col v else 0), j)
    have fixed (j : Fin (d + 1)) : (σ (f j)).1 = (v, col v) := by
      have hj' := hf (f j)
      by_cases he : j.val = d
      · symm
        simp only [f, he, ite_true, fits, key, decide_true, Bool.and_eq_true] at hj' ⊢
        exact Prod.ext (Fin.ext (of_decide_eq_true hj'.1)) (Fin.ext (of_decide_eq_true hj'.2))
      · have hv : v.val = (σ (f j)).1.1.val := by simpa [fits, key, f, he] using hj'
        have hh : (σ (f j)).1 = (σ ((v, 0), 0)).1 := by
          apply ht
          rw [tie_iff]
          simp only [f, he, ite_false]
          exact ⟨trivial, .inr ⟨trivial, fun h => he (congrArg Fin.val h),
            fun h => (show 0 ≠ d by omega) (congrArg Fin.val h)⟩⟩
        have hcol := congrArg Prod.snd hh
        exact Prod.ext (Fin.ext hv.symm) hcol
    have inj : Function.Injective fun j => (σ (f j)).2 := by
      intro i j he
      exact congrArg Prod.snd (σ.injective (Prod.ext ((fixed i).trans (fixed j).symm) he))
    obtain ⟨j, h⟩ := Finite.surjective_of_injective inj (σ a).2
    have he : f j = a := σ.injective (Prod.ext ((fixed j).trans ha.symm) h)
    subst a
    simp only [f] at hk hj
    simp [hj.ne] at hk
  let c (u : ℕ) : Fin 3 := if hu : u < d then col ⟨u, hu⟩ else 0
  refine ⟨c, fun e he heq => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
  let k := c (es.get j).1
  let a : Pos d := ((k.castLE hd, 1), (j.castLE hm).castSucc)
  have hj : j.val < d := j.isLt.trans_le hm
  have hx : k.val = (σ a).1.2.val ∧
      ((σ a).1.1.val = (es.get j).1 ∨ (σ a).1.1.val = (es.get j).2) := by
    have h := hf a
    change fits d (checkEdge es) ((k.val, 1), j.val) (key (σ a)) = true at h
    simp only [fits, key, hj.ne, decide_false, Bool.false_eq_true, ite_false,
      Nat.one_ne_zero, decide_true, k.isLt, Bool.and_self, ite_true, checkEdge, j.isLt,
      dite_true] at h
    exact of_decide_eq_true h
  have he' : c (σ a).1.1.val = k := by
    rcases hx.2 with he | he
    · rw [he]
    · rw [he, ← heq]
  have hv : col (σ a).1.1 = k := by simpa [c] using he'
  exact full (σ a).1.1 a (Prod.ext rfl ((Fin.ext hx.1.symm).trans hv.symm)) rfl hj

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polyLengthLe polySize)

private def names (d : ℕ) : List (V Key) :=
  List.product [false, true] ((List.range d ×ˢ List.range 3) ×ˢ List.range (d + 1))

private theorem names_iff {es : Edges} (hd : 3 ≤ d) (hm : es.length ≤ d)
    (hb : ∀ e ∈ es, e.1 < d ∧ e.2 < d) :
    correlationClusteringDec (output (names d) (paint d (checkEdge es))) = true ↔
      ∃ c, ColProper c es := by
  let l : List (V (Pos d)) := List.product [false, true]
    ((List.finRange d ×ˢ List.finRange 3) ×ˢ List.finRange (d + 1))
  have hl : l.Nodup := (show [false, true].Nodup by decide).product
    (((List.nodup_finRange d).product (List.nodup_finRange 3)).product (List.nodup_finRange _))
  have ha : ∀ x, x ∈ l := by
    rintro ⟨b, ⟨v, k⟩, j⟩
    cases b <;> simp [l, List.mem_product]
  have hr : ∀ x : V (Pos d), board d es x x = true := by
    rintro ⟨b, a⟩
    cases b
    · exact (tie_iff a a).mpr ⟨rfl, .inl rfl⟩
    · exact (slot_iff es a a).mpr rfl
  have hnames : names d = l.map (fun x => (x.1, key x.2)) := by
    change List.product _ (List.product (List.product _ _) _) =
      (List.product _ (List.product (List.product _ _) _)).map _
    rw [← List.map_coe_finRange_eq_range (n := d), ← List.map_coe_finRange_eq_range (n := 3),
      ← List.map_coe_finRange_eq_range (n := d + 1)]
    simp only [List.product, List.map_flatMap, List.map_map, List.flatMap_map,
      List.flatMap_assoc, Function.comp_def]
    rfl
  have hout : output (names d) (paint d (checkEdge es)) = output l (board d es) := by
    simp only [hnames, output, tally, List.flatMap_map, List.map_map, Function.comp_def, board]
    rfl
  rw [hout, output_iff l hl ha _ (board_symm es) hr, realized_iff]
  exact ⟨colors_of_pack hd hm, fun ⟨_, hc⟩ => pack_of_colors hd hm hb hc⟩

private def Unary (n : Bits → ℕ) : Prop := IsPolyTime fun x => List.replicate (n x) false

private theorem unaryLength {f : Bits → Bits} (hf : IsPolyTime f) :
    Unary (fun x => (f x).length) := by
  simpa only [Unary, Function.comp_def, Polynomial.eval_X] using hf.comp (polySize Polynomial.X)

private theorem Unary.binary {n : Bits → ℕ} (hn : Unary n) :
    IsPolyTime (fun s => encodeNat (n s)) := by
  have h := (IsPolyTime.comp hn CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have he (x : Bits) : firstFrame (delimit x) = x := by
    simpa only [List.append_nil] using firstFrame_delimit x []
  simpa only [Function.comp_def, he, List.length_replicate] using h

private theorem Unary.eq {m n : Bits → ℕ} (hm : Unary m) (hn : Unary n) :
    IsPolyTime fun s => decide (m s = n s) := by
  simpa only [decode_encodeNat] using polyNatEq hm.binary hn.binary

private theorem Unary.comp {n : Bits → ℕ} (hn : Unary n) {f : Bits → Bits} (hf : IsPolyTime f) :
    Unary (fun s => n (f s)) := IsPolyTime.comp hf hn

private theorem unConst (k : ℕ) : Unary (fun _ => k) := polyConst _

private def PolyKey (a : Bits → Key) : Prop :=
  Unary (fun x => (a x).1.1) ∧ Unary (fun x => (a x).1.2) ∧ Unary (fun x => (a x).2)

private theorem polyEach {n : Bits → ℕ} (hn : Unary n) {f : Bits → V Key → Bits}
    (hf : ∀ (b : Bool) {s : Bits → Bits} {a : Bits → Key}, IsPolyTime s → PolyKey a →
      IsPolyTime (fun x => f (s x) (b, a x))) :
    IsPolyTime (fun x => (names (n x)).flatMap (f x)) := by
  let run (b : Bool) (x : Bits) := (List.range (n x)).flatMap fun i =>
    (List.range 3).flatMap fun k => (List.range (n x + 1)).flatMap fun j => f x (b, (i, k), j)
  have hr (b : Bool) : IsPolyTime (run b) := by
    unfold run
    apply polyFlatMapRange hn
    apply polyFlatMapRange (unConst 3)
    have hu : Unary (fun s => n (afterFrame (afterFrame s)) + 1) := by
      simpa only [Unary, List.replicate_succ, List.singleton_append, Function.comp_apply] using
        polyAppend (polyConst [false]) (hn.comp (polyAfterFrame.comp polyAfterFrame))
    apply polyFlatMapRange hu
    have h := polyAfterFrame.comp polyAfterFrame
    exact hf b (h.comp polyAfterFrame) (a := fun s =>
      (((firstFrame (afterFrame (afterFrame s))).length, (firstFrame (afterFrame s)).length),
        (firstFrame s).length)) ⟨unaryLength (h.comp polyFirstFrame),
          unaryLength (polyAfterFrame.comp polyFirstFrame), unaryLength polyFirstFrame⟩
  convert polyAppend (hr false) (hr true) using 2 with s
  change (List.product [false, true] (List.product (List.product _ _) _)).flatMap _ = _
  simp only [List.product, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_append, List.flatMap_assoc, List.flatMap_map, run]

private def edgeTest (s : Bits) (j k v r : ℕ) : Bool :=
  let t := frameAt (encodeNat j) s
  if frameLt (encodeNat j) s then decide (k = r) &&
    (decide (v = decodeNat (firstFrame t)) || decide (v = decodeNat (afterFrame t)))
  else true

private theorem edgeTest_eq (es : Edges) : edgeTest (bitEncode es) = checkEdge es := by
  funext j k v r
  have h := bitDecode_bitEncode es
  simp only [edgeTest, frameLt_decode h, decode_encodeNat, decide_eq_true_eq, checkEdge]
  split
  · rename_i hj
    have he := frameAt_decode h (j := encodeNat j) (by simpa using hj)
    simp only [decode_encodeNat] at he
    obtain ⟨hu, hw⟩ := decode_pair_fields he
    let t := frameAt (encodeNat j) (bitEncode es)
    have hu' : decodeNat (firstFrame t) = es[j].1 := Option.some.inj hu
    have hw' : decodeNat (afterFrame t) = es[j].2 := Option.some.inj hw
    rw [hu', hw']
    simp
  · rfl

private theorem polyTrue (b : Bool) : IsPolyTime (fun _ : Bits => b) :=
  polyDecode (polyConst (bitEncode b))

private theorem polyTest {s : Bits → Bits} (hs : IsPolyTime s) {j k v r : Bits → ℕ}
    (hj : Unary j) (hk : Unary k) (hv : Unary v) (hr : Unary r) :
    IsPolyTime (fun x => edgeTest (s x) (j x) (k x) (v x) (r x)) := by
  have ht := polyFrameAt hj.binary hs
  have hex {u : Bits → Bits} (hu : IsPolyTime u) :
      IsPolyTime fun x => decide (v x = decodeNat (u x)) := by
    simpa only [decode_encodeNat] using polyNatEq hv.binary hu
  exact polyIteB (polyFrameLt hj.binary hs) (IsPolyTime.combine Bool.and (hk.eq hr)
    (IsPolyTime.combine Bool.or (hex (ht.comp polyFirstFrame)) (hex (ht.comp polyAfterFrame))))
    (polyTrue true)

private theorem polyFits {n : Bits → ℕ} (hn : Unary n) {s : Bits → Bits} (hs : IsPolyTime s)
    {a b : Bits → Key} (ha : PolyKey a) (hb : PolyKey b) :
    IsPolyTime (fun x => fits (n x) (edgeTest (s x)) (a x) (b x)) := by
  have hlt : IsPolyTime fun x => decide ((a x).1.1 < 3) := by
    simpa only [decode_encodeNat] using polyNatLt ha.1.binary (unConst 3).binary
  have hv := ha.1.eq hb.1
  exact polyIteB (ha.2.2.eq hn) (IsPolyTime.combine Bool.and hv (ha.2.1.eq hb.2.1))
    (polyIteB (ha.2.1.eq (unConst 0)) hv
      (polyIteB (IsPolyTime.combine Bool.and (ha.2.1.eq (unConst 1)) hlt)
        (polyTest hs ha.2.2 ha.1 hb.1 hb.2.1) (polyTrue true)))

private theorem polyPaint {n : Bits → ℕ} (hn : Unary n) {s : Bits → Bits} (hs : IsPolyTime s)
    (u v : Bool) {a b : Bits → Key} (ha : PolyKey a) (hb : PolyKey b) :
    IsPolyTime (fun x => paint (n x) (edgeTest (s x)) (u, a x) (v, b x)) := by
  have same := IsPolyTime.combine Bool.and (ha.1.eq hb.1) (ha.2.1.eq hb.2.1)
  cases u <;> cases v
  · exact IsPolyTime.combine Bool.and same (IsPolyTime.combine Bool.or (ha.2.2.eq hb.2.2)
      (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (ha.2.1.eq (unConst 0))
        (polyNotB (ha.2.2.eq hn))) (polyNotB (hb.2.2.eq hn))))
  · exact polyFits hn hs ha hb
  · exact polyFits hn hs hb ha
  · exact same

private theorem PolyKey.comp {a : Bits → Key} (ha : PolyKey a) {s : Bits → Bits}
    (hs : IsPolyTime s) : PolyKey (fun x => a (s x)) :=
  ⟨ha.1.comp hs, ha.2.1.comp hs, ha.2.2.comp hs⟩

private theorem polyTally {n : Bits → ℕ} (hn : Unary n) {s : Bits → Bits} (hs : IsPolyTime s)
    (b : Bool) : IsPolyTime (fun x => tally (names (n x)) (paint (n x) (edgeTest (s x))) b) := by
  unfold tally
  apply polyEach hn
  intro u t a ht ha
  apply polyEach (hn.comp ht)
  intro v r z hr hz
  have hp := polyPaint (hn.comp (hr.comp ht)) ((hr.comp ht).comp hs) u v (ha.comp hr) hz
  exact polyIte (IsPolyTime.combine Bool.and (polyTrue ((u == v) == b)) hp)
    (polyConst [false]) (polyConst [])

private theorem polyMatrix {n : Bits → ℕ} (hn : Unary n) {s : Bits → Bits} (hs : IsPolyTime s) :
    IsPolyTime (fun x => bitEncode ((names (n x)).map fun a =>
      (names (n x)).map (paint (n x) (edgeTest (s x)) a))) := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
  apply polyEach hn
  intro u t a ht ha
  apply IsPolyTime.comp _ polyDelimit
  apply polyEach (hn.comp ht)
  intro v r z hr hz
  have hp := polyPaint (hn.comp (hr.comp ht)) ((hr.comp ht).comp hs) u v (ha.comp hr) hz
  exact (hp.comp polyEncode).comp polyDelimit

private theorem polyBudget {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun s => encodeNat (((u s).length - (v s).length) / 2)) := by
  let f (x : Bits) (j : ℕ) := if decide (j + j + 2 + (v x).length ≤ (u x).length) then
    [false] else []
  have hf : IsPolyTime fun x => f (afterFrame x) (firstFrame x).length := by
    have h := polyAppend (polyAppend (polyAppend polyFirstFrame polyFirstFrame)
      (polyConst [false, false])) (polyAfterFrame.comp hv)
    have ht := (polyPair (polyAfterFrame.comp hu) h).comp polyLengthLe
    simp only [Function.comp_def, List.length_append, List.length_cons, List.length_nil] at ht
    exact polyIte ht (polyConst [false]) (polyConst [])
  have hs := polyFlatMapRange (unaryLength hu) hf
  convert (unaryLength hs).binary using 2 with x
  congr 1
  rw [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  let p (j : ℕ) := j + j + 2 + (v x).length ≤ (u x).length
  have hh : (range (u x).length).filter p = range (((u x).length - (v x).length) / 2) := by
    ext j
    simp only [mem_filter, mem_range, p]
    omega
  conv_lhs => rw [← card_range (((u x).length - (v x).length) / 2), ← hh, card_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [f, decide_eq_true_eq]
  split <;> rfl

private theorem polyOutput {n : Bits → ℕ} (hn : Unary n) {s : Bits → Bits} (hs : IsPolyTime s) :
    IsPolyTime (fun x => output (names (n x)) (paint (n x) (edgeTest (s x)))) := by
  have hu := polyTally hn hs false
  have hv := polyTally hn hs true
  exact polyIte ((polyPair hu hv).comp polyLengthLe)
    (polyPack (polyMatrix hn hs) (polyBudget hu hv)) (polyConst [])

open GraphColoring.Hardness
  (gad gadget wellFormed_target colorable_target_iff reduceCol_range convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)

private def edgeList (x : Bits) : Bits := firstFrame (afterFrame (convF x))

private def order (x : Bits) := (x ++ edgeList x ++ [false, false, false]).length

private def convertGraph (x : Bits) : Bits :=
  output (names (order x)) (paint (order x) (edgeTest (edgeList x)))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have he : IsPolyTime edgeList := (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  have hi : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hd : Unary order := unaryLength
    (polyAppend (polyAppend hi he) (polyConst [false, false, false]))
  exact polyOutput hd he

private theorem convertGraph_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = correlationClusteringDec (convertGraph (encodeE n es)) := by
  have he : edgeList (encodeE n es) = bitEncode (gad n es) := by
    rw [edgeList, convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  have hg (l : Edges) (k : ℕ) : 3 * l.length ≤ (gad k l).length := by
    induction l generalizing k with
    | nil => simp
    | cons e l ih =>
      obtain ⟨a, b⟩ := e
      have h := ih (k + 3)
      simp [gad, gadget]
      omega
  let d := order (encodeE n es)
  have hs : d = (encodeE n es).length + (bitEncode (gad n es)).length + 3 := by
    simp [d, order, he, Nat.add_assoc]
  have hm := decoded_list_length_le (bitDecode_bitEncode (gad n es))
  have hd : n + 3 * es.length ≤ d := by
    have := hg es n
    have hn : n ≤ (encodeE n es).length := by simp [encodeE_eq]
    omega
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hg' : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e h
    obtain ⟨h₁, h₂, h₃, -⟩ := (wellFormed_target hb').2 e h
    exact ⟨h₁, h₂, h₃⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb, convertGraph,
    he, edgeTest_eq, names_iff (d := d) (by omega) (by omega) (fun e h =>
      ⟨(hg' e h).1.trans_le hd, (hg' e h).2.1.trans_le hd⟩)]
  exact colorable_iff_exists_colProper hg'

/-- **SAT reduces to CORRELATION CLUSTERING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Bansal, Blum and Chawla (2004), Section 3. -/
public theorem satDec_polyManyOneRed_correlationClustering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec correlationClusteringDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvertGraph, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact convertGraph_correct hb

end MetaMathlibExt.Complexity.NPComplete.CorrelationClustering
