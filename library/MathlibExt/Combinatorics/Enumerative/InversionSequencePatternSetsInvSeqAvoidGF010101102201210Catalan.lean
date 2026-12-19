/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.List.Triplewise
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# A Catalan generating function for two inversion-sequence classes

Count continuations of each prefix by its maximum and its available smaller entries.
For the first class a descent fixes the entire remaining suffix. For the second class a
positive smaller entry removes all smaller choices, whereas a zero leaves zero available.
The resulting two generating trees have the same series at their roots.
-/

namespace MetaMathlibExt
namespace CatalanAvoidance

open Finset PowerSeries

private abbrev PS := ℚ⟦X⟧
private def patterns : Bool → Set (Fin 3 → ℕ)
  | false => {![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![2, 0, 1], ![2, 1, 0]}
  | true => {![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![2, 0, 1], ![2, 1, 0]}

private def pair : Bool → ℕ → ℕ → Prop
  | false, _, _ => True
  | true, a, b => a = b → b = 0

private def tri : Bool → ℕ → ℕ → ℕ → Prop
  | false, a, b, c => (b < a → c = b) ∧ (a < b → c ≠ a)
  | true, a, b, c => b < a → c < a → b = c

private def next (s : Bool) (p : List ℕ) (c : ℕ) : Prop :=
  (∀ a ∈ p, pair s a c) ∧ p.Pairwise (fun a b => tri s a b c)

private theorem next_snoc (s : Bool) (p : List ℕ) (b c : ℕ) :
    next s (p ++ [b]) c ↔ next s p c ∧ pair s b c ∧ ∀ a ∈ p, tri s a b c := by
  simp [next, List.pairwise_append, and_assoc, and_left_comm, and_comm]
  grind

private def valid (s : Bool) (p : List ℕ) : Prop :=
  (∀ i (h : i < p.length), p[i] ≤ i) ∧ p.Pairwise (pair s) ∧ p.Triplewise (tri s)

private theorem valid_append {s : Bool} {p t : List ℕ} (h : valid s (p ++ t)) : valid s p := by
  obtain ⟨hb, hp, ht⟩ := h
  exact ⟨fun i hi => by
    have h := hb i (by simp; omega)
    rwa [List.getElem_append_left] at h,
    (List.pairwise_append.mp hp).1, (List.triplewise_append.mp ht).1⟩

private theorem valid_snoc {s : Bool} {p : List ℕ} {x : ℕ} (hp : valid s p) :
    valid s (p ++ [x]) ↔ x ≤ p.length ∧ next s p x := by
  have bound : (∀ i (h : i < (p ++ [x]).length), (p ++ [x])[i] ≤ i) ↔ x ≤ p.length := by
    constructor
    · intro h; simpa using h p.length (by simp)
    · intro hx i hi
      by_cases h : i < p.length
      · simpa [List.getElem_append_left h] using hp.1 i h
      · have : i = p.length := by simp at hi; omega
        subst i; simpa using hx
  rw [valid, bound]
  simp [next, List.pairwise_append, List.triplewise_append, hp.2.1, hp.2.2]

private theorem triple_test (s : Bool) (a b c : ℕ) :
    (∀ p ∈ patterns s, ¬ InvSeqPatternSameOrder a b c p) ↔
      tri s a b c ∧ (s = true → (b = c → b ≤ a) ∧ (a = c → a ≤ b) ∧ (a = b → a ≤ c)) := by
  cases s <;> simp [patterns, tri, invSeqPatternSameOrder_iff] <;> omega

private theorem indexed {n : ℕ} (s : Bool) (e : Fin n → ℕ) :
    valid s (List.ofFn e) ↔ (∀ i, e i ≤ i) ∧ ∀ p ∈ patterns s, ¬ InvSeqContainsPattern e p := by
  have hb : (∀ i (h : i < (List.ofFn e).length), (List.ofFn e)[i] ≤ i) ↔ ∀ i, e i ≤ i := by
    simp [Fin.forall_iff]
  have hp : (List.ofFn e).Pairwise (pair s) ↔ ∀ i j : Fin n, i < j → pair s (e i) (e j) := by
    rw [List.pairwise_iff_getElem]
    constructor
    · intro h i j hij; simpa using h i.val j.val (by simp) (by simp) hij
    · intro h i j hi hj hij; simpa using h ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hij
  have ht : (List.ofFn e).Triplewise (tri s) ↔
      ∀ i j k : Fin n, i < j → j < k → tri s (e i) (e j) (e k) := by
    rw [List.triplewise_iff_getElem]
    constructor
    · intro h i j k hij hjk; simpa using h i.val j.val k.val hij hjk (by simp)
    · intro h i j k hij hjk hk
      have hk' : k < n := by simpa using hk
      simpa using h ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk'⟩ hij hjk
  rw [valid, hb, hp, ht]
  apply and_congr_right
  intro he
  constructor
  · rintro ⟨hpair, htri⟩ p hmem hc
    obtain ⟨i, j, k, hij, hjk, h⟩ := (invSeqContainsPattern_iff_exists_indices e p).mp hc
    apply (triple_test s _ _ _).mpr ⟨htri i j k hij hjk, ?_⟩ p hmem h
    rintro rfl
    have h1 := hpair i j hij
    have h2 := hpair j k hjk
    have h3 := hpair i k (hij.trans hjk)
    simp only [pair] at h1 h2 h3; omega
  · intro h
    have all3 (i j k : Fin n) (hij : i < j) (hjk : j < k) :=
      (triple_test s (e i) (e j) (e k)).mp fun p hm hs => h p hm
        ((invSeqContainsPattern_iff_exists_indices e p).mpr ⟨i, j, k, hij, hjk, hs⟩)
    refine ⟨?_, fun i j k hij hjk => (all3 i j k hij hjk).1⟩
    intro i j hij
    cases s with
    | false => trivial
    | true =>
      intro hEq
      by_contra hne
      let z : Fin n := ⟨0, by omega⟩
      have hz : e z = 0 := Nat.eq_zero_of_le_zero (he z)
      have hzi : z < i := (show 0 < e i by omega).trans_le (he i)
      have := ((all3 z i j hzi hij).2 rfl).1 hEq
      omega

private noncomputable def keys (s : Bool) (p : List ℕ) : Finset ℕ := by
  classical exact (range (p.length + 1)).filter (next s p)

private theorem mem_keys {s : Bool} {p : List ℕ} {x : ℕ} :
    x ∈ keys s p ↔ x ≤ p.length ∧ next s p x := by
  classical simp [keys]

/-- Suffixes of prescribed length that can be appended to the prefix. -/
private noncomputable def suffix (s : Bool) (p : List ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (keys s p).biUnion fun x => (suffix s (p ++ [x]) m).image (x :: ·)

private theorem mem_suffix {s : Bool} {m : ℕ} {p t : List ℕ} (hp : valid s p) :
    t ∈ suffix s p m ↔ valid s (p ++ t) ∧ t.length = m := by
  induction m generalizing t p with
  | zero => simp [suffix]; aesop
  | succ m ih =>
    cases t with
    | nil => simp [suffix]
    | cons x t =>
      simp only [suffix, mem_biUnion, mem_image, List.cons.injEq, List.length_cons,
        Nat.succ.injEq]
      constructor
      · rintro ⟨_, hx, _, ht, rfl, rfl⟩
        simpa using (ih ((valid_snoc hp).mpr (mem_keys.mp hx))).mp ht
      · rintro ⟨hv, hl⟩
        have hv' : valid s ((p ++ [x]) ++ t) := by simpa using hv
        have hx := valid_append hv'
        exact ⟨x, mem_keys.mpr ((valid_snoc hp).mp hx), t, (ih hx).mpr ⟨hv', hl⟩, rfl, rfl⟩

private theorem count_suffix (s : Bool) (n : ℕ) :
    invSeqAvoidCount (patterns s) n = (suffix s [] n).card := by
  have hv : valid s [] := by simp [valid]
  rw [invSeqAvoidCount, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun e => ⟨List.ofFn e.1, (mem_suffix hv).mpr
    ⟨(indexed s _).mpr e.2, List.length_ofFn⟩⟩) ⟨?_, ?_⟩
  · exact fun e f h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  · rintro ⟨l, hl⟩
    obtain ⟨hv', hn⟩ := (mem_suffix hv).mp hl
    subst n
    exact ⟨⟨l.get, (indexed s _).mp (by simpa using hv')⟩, Subtype.ext (List.ofFn_get l)⟩

private noncomputable def series (s : Bool) (p : List ℕ) : PS :=
  PowerSeries.mk fun n => ((suffix s p n).card : ℚ)

private theorem series_step (s : Bool) (p : List ℕ) :
    series s p = 1 + X * ∑ x ∈ keys s p, series s (p ++ [x]) := by
  classical
  ext m
  cases m with
  | zero => simp [series, suffix]
  | succ m =>
    simp only [map_add, coeff_one, Nat.succ_ne_zero, ite_false, zero_add, coeff_succ_X_mul,
      map_sum, series, coeff_mk, suffix]
    rw [card_biUnion, Nat.cast_sum]
    · apply sum_congr rfl; intro x _
      rw [card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
    · intro a _ b _ hab
      rw [Function.onFun, disjoint_left]
      rintro l h1 h2
      obtain ⟨u, _, rfl⟩ := mem_image.mp h1
      obtain ⟨v, _, he⟩ := mem_image.mp h2
      exact hab (List.cons.inj he).1.symm

private theorem root (s : Bool) : invSeqAvoidGF (patterns s) = X * series s [0] := by
  have hk : keys s [] = {0} := by ext x; simp [mem_keys, next]
  have h := series_step s []
  rw [hk] at h
  simp only [sum_singleton, List.nil_append] at h
  ext n
  cases n with
  | zero => simp [invSeqAvoidGF]
  | succ n =>
    rw [(coeff_invSeqAvoidGF _ _).2, count_suffix]
    have hc : coeff (n + 1) (series s []) = ((suffix s [] (n + 1)).card : ℚ) := by
      simp [series]
    rw [← hc, h, map_add]; simp

/-- A prefix has either a fixed continuation or a maximum with a finite set of unused drops. -/
private inductive State where
  | fixed (v : ℕ)
  | live (m : ℕ) (u : Finset ℕ) (z : Bool)

private def fits (s : Bool) (p : List ℕ) : State → Prop
  | .fixed v => s = false ∧ v ≤ p.length ∧ ∀ x, next s p x ↔ x = v
  | .live m u z => m ∈ p ∧ m ≤ p.length ∧ (∀ a ∈ p, a ≤ m) ∧
    (∀ a ∈ u, 0 < a ∧ a < m ∧ a ∉ p) ∧ (s = false → z = true) ∧
    ∀ x, next s p x ↔ m < x ∨ x ∈ u ∨ (z = true ∧ x = if s then 0 else m)

private theorem fits_root (s : Bool) : fits s [0] (.live 0 ∅ true) := by
  cases s <;> simp [fits, next, pair] <;> omega

private theorem fits_fixed {p : List ℕ} {a : ℕ} (hf : fits false p (.fixed a)) :
    fits false (p ++ [a]) (.fixed a) := by
  obtain ⟨_, ha, hn⟩ := hf
  refine ⟨rfl, by simp; omega, ?_⟩
  intro c
  rw [next_snoc, hn]
  constructor
  · exact And.left
  · rintro rfl
    exact ⟨rfl, trivial, fun b _ => by simp [tri]; omega⟩

private theorem fits_high {s z : Bool} {p : List ℕ} {m x : ℕ} {u : Finset ℕ}
    (hf : fits s p (.live m u z)) (hmx : m < x) (hxn : x ≤ p.length) :
    fits s (p ++ [x]) (.live x (u ∪ Ioo m x) z) := by
  obtain ⟨hm, _, hmax, hu, hz, hn⟩ := hf
  refine ⟨by simp, by simp; omega, ?_, ?_, hz, ?_⟩
  · simp only [List.mem_append, List.mem_singleton]; grind
  · simp only [mem_union, mem_Ioo, List.mem_append, List.mem_singleton]; grind
  · intro c
    rw [next_snoc, hn]
    simp only [mem_union, mem_Ioo]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, pair, tri] at * <;> grind

private theorem fits_repeat {p : List ℕ} {m : ℕ} {u : Finset ℕ}
    (hf : fits false p (.live m u true)) : fits false (p ++ [m]) (.live m u true) := by
  obtain ⟨hm, hn, hmax, hu, _, hs⟩ := hf
  refine ⟨by simp, by simp; omega, ?_, ?_, by simp, ?_⟩
  · simp only [List.mem_append, List.mem_singleton]; grind
  · simp only [List.mem_append, List.mem_singleton]; grind
  · intro c; rw [next_snoc, hs]; simp only [pair, tri, Bool.false_eq_true, ite_false, true_and]
    grind

private theorem fits_drop {p : List ℕ} {m x : ℕ} {u : Finset ℕ}
    (hf : fits false p (.live m u true)) (hx : x ∈ u) : fits false (p ++ [x]) (.fixed x) := by
  obtain ⟨hm, hlen, _, hu, _, hn⟩ := hf
  obtain ⟨_, hxm, habs⟩ := hu x hx
  refine ⟨rfl, by simp; omega, ?_⟩
  intro c; rw [next_snoc, hn]; simp only [pair, tri, true_and, Bool.false_eq_true, ite_false]
  grind

private theorem fits_reset {z : Bool} {p : List ℕ} {m x : ℕ} {u : Finset ℕ}
    (hf : fits true p (.live m u z)) (hx : x ∈ u ∨ (z = true ∧ x = 0)) :
    fits true (p ++ [x]) (.live m ∅ (decide (x = 0))) := by
  obtain ⟨hm, hlen, hmax, hu, _, hn⟩ := hf
  have hxm : x ≤ m := by grind
  refine ⟨by simp [hm], by simp; omega, ?_, by simp, by simp, ?_⟩
  · simp only [List.mem_append, List.mem_singleton]; grind
  · intro c; rw [next_snoc, hn]; simp only [ite_true, pair, tri, notMem_empty, false_or,
      decide_eq_true_eq]
    grind

private noncomputable def cat : PS := PowerSeries.mk fun n => (catalan n : ℚ)
private noncomputable def geom : PS := PowerSeries.mk fun n => (2 : ℚ) ^ n

/-! For a prefix of length `n` and maximum `m`, write `k = n - m` and let `v` count
those `k` possible new maxima together with the available positive drops. Choosing a new
maximum leaves `v` unchanged and takes `k` to any `j` from `1` through `k`, once each.
Repeating the maximum in the first class increases both `k` and `v` by one. A drop in the
second class resets `v` to the new `k`, and zero remains available exactly when the drop
was zero. The step from `k` to `k + 1` isolates one summand of the resulting recurrence.
The two series identities below certify its closed-form weights; coefficient induction in
the number of remaining positions identifies each weight with the actual continuation count. -/

private theorem cat_eq : X * cat ^ 2 = cat - 1 := by
  ext n
  cases n with
  | zero => simp [cat]
  | succ n =>
    rw [coeff_succ_X_mul, pow_two, coeff_mul, map_sub]
    simp [cat, catalan_succ', Nat.cast_sum, Nat.cast_mul]

private theorem geom_eq : (1 - 2 * X) * geom = 1 := by
  ext n
  cases n with
  | zero => simp [geom]
  | succ n =>
    rw [sub_mul, one_mul, mul_assoc, two_mul, map_sub, map_add, coeff_succ_X_mul]
    simp [geom, pow_succ]; ring

private noncomputable def den : Bool → PS
  | false => (1 - X) * (2 - cat)
  | true => 2 * (1 - X) * (1 - 4 * X)

/-- The continuation series with its denominator cleared. The parameter `v` counts
all unused choices, including the `k` choices above the maximum. -/
private noncomputable def weight (s : Bool) (k : ℕ) (v : PS) (z : Bool) : PS :=
  if s then (1 - 4 * X) * (1 + (1 - 2 * X + 2 * X * (v - (k : PS))) * geom ^ k) +
    (if z then 2 * X * ((1 - 2 * X) * geom ^ k - X * cat ^ (k + 1)) else 0)
  else 2 - cat + X * ((2 - cat) * v * cat ^ (k + 1) + (k : PS) * cat ^ k * (cat - 1) ^ 2 +
    X * cat ^ (k + 2))

private noncomputable def low (s : Bool) (k : ℕ) : PS :=
  if s then weight true (k + 1) ((k : PS) + 1) false else 2 - cat

private noncomputable def special (s : Bool) (k : ℕ) (v : PS) (z : Bool) : PS :=
  if s then (if z then weight true (k + 1) ((k : PS) + 1) true else 0)
  else weight false (k + 1) (v + 1) true

private theorem weight_step (s z : Bool) (k : ℕ) (v : PS) : weight s k v z = den s + X *
    ((∑ j ∈ range k, weight s (j + 1) v z) + (v - (k : PS)) * low s k + special s k v z) := by
  have hc := cat_eq
  have hq := geom_eq
  induction k with
  | zero =>
    cases s <;> cases z <;> simp [weight, low, special, den, pow_succ] <;> grind only
  | succ k ih =>
    rw [sum_range_succ]
    have hd : weight s (k + 1) v z - weight s k v z = X *
        (weight s (k + 1) v z + (v - ((k : PS) + 1)) * low s (k + 1) - (v - (k : PS)) * low s k +
          special s (k + 1) v z - special s k v z) := by
      cases s <;> cases z <;> simp only [weight, special, low, Bool.false_eq_true,
        ite_false, ite_true, Nat.cast_add, Nat.cast_one, pow_succ] <;> grind only
    simp only [Nat.cast_succ]
    linear_combination hd + ih

private noncomputable def value (s : Bool) (len : ℕ) : State → PS
  | .fixed _ => 2 - cat
  | .live m u z => weight s (len - m) (((len - m : ℕ) : PS) + (u.card : PS)) z

private def child (s : Bool) (q : State) (x : ℕ) : State :=
  match q with
  | .fixed a => .fixed a
  | .live m u z =>
    if m < x then .live x (u ∪ Ioo m x) z
    else if s then .live m ∅ (decide (x = 0))
    else if x = m then .live m u true else .fixed x

private theorem fits_child {s : Bool} {p : List ℕ} {q : State} (hf : fits s p q)
    {x : ℕ} (hx : x ∈ keys s p) : fits s (p ++ [x]) (child s q x) := by
  obtain ⟨hxn, hnext⟩ := mem_keys.mp hx
  cases q with
  | fixed a =>
    obtain ⟨rfl, _, hn⟩ := hf
    obtain rfl := (hn x).mp hnext
    exact fits_fixed ⟨rfl, by omega, hn⟩
  | live m u z =>
    have hz := hf.2.2.2.2.1
    have hn := hf.2.2.2.2.2
    by_cases hmx : m < x
    · simpa [child, hmx] using fits_high hf hmx hxn
    have h := (hn x).mp hnext
    cases s with
    | true =>
      simp only [hmx, false_or, ite_true] at h
      simpa [child, hmx] using fits_reset hf h
    | false =>
      obtain rfl := hz rfl
      simp only [hmx, false_or, true_and, Bool.false_eq_true, ite_false] at h
      by_cases he : x = m
      · subst x; simpa [child] using fits_repeat hf
      · simpa [child, hmx, he] using fits_drop hf (h.resolve_right he)

private theorem value_step {s : Bool} {p : List ℕ} {q : State} (hf : fits s p q) :
    value s p.length q = den s + X * ∑ x ∈ keys s p, value s (p.length + 1) (child s q x) := by
  classical
  cases q with
  | fixed a =>
    obtain ⟨rfl, hle, hn⟩ := hf
    have hk : keys false p = {a} := by ext x; simp [mem_keys, hn]; grind
    rw [hk, sum_singleton]; simp only [value, child, den]; ring
  | live m u z =>
    obtain ⟨_, hm, _, hu, hz, hn⟩ := hf
    let n := p.length
    let k := n - m
    let v : PS := (k : PS) + u.card
    let a := if s then 0 else m
    let f := fun x => value s (n + 1) (child s (.live m u z) x)
    have hak : a ≤ m := by cases s <;> simp [a]
    have hk : n = m + k := by dsimp [k, n]; omega
    have hkeys : keys s p = (Ioc m n ∪ u) ∪ (if z then {a} else ∅) := by
      ext x
      have hux := hu x
      cases z <;> simp [mem_keys, hn, a, mem_Ioc, n] at * <;> grind
    have hdu : Disjoint (Ioc m n) u := by rw [disjoint_left]; simp only [mem_Ioc]; grind
    have hda : Disjoint (Ioc m n ∪ u) (if z then {a} else ∅) := by
      have ha : a ∉ u := by cases s <;> simp [a] <;> grind
      cases z <;> simp [ha, mem_Ioc, not_lt_of_ge hak]
    change weight s k v z = den s + X * ∑ x ∈ keys s p, f x
    rw [weight_step, hkeys, sum_union hda, sum_union hdu]
    apply congrArg (fun t : PS => den s + X * t)
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · apply sum_bij' (fun j _ => n - j) (fun x _ => n - x)
        · intro j hj; simp only [mem_range, mem_Ioc] at *; omega
        · intro x hx; simp only [mem_range, mem_Ioc] at *; omega
        · intro j hj; simp only [mem_range] at hj; omega
        · intro x hx; simp only [mem_Ioc] at hx; omega
        · intro j hj
          have hj' := mem_range.mp hj
          have hmx : m < n - j := by omega
          have hdis : Disjoint u (Ioo m (n - j)) := by
            rw [disjoint_left]; simp only [mem_Ioo]; grind
          have h1 : n + 1 - (n - j) = j + 1 := by omega
          have h2 : (j + 1) + (u.card + (n - j - m - 1)) = k + u.card := by omega
          simp only [f, value, child, hmx, ite_true, h1, card_union_of_disjoint hdis,
            Nat.card_Ioo, v]
          congr 1
          have he := congrArg (fun i : ℕ => (i : PS)) h2.symm
          simpa only [Nat.cast_add, Nat.cast_one] using he
      · rw [show v - (k : PS) = u.card by dsimp [v]; ring]
        rw [sum_congr rfl (g := fun _ => low s k) (fun x hx => ?_), sum_const, nsmul_eq_mul]
        obtain ⟨hpos, hlt, _⟩ := hu x hx
        have h1 : n + 1 - m = k + 1 := by omega
        cases s <;> simp [f, child, not_lt_of_ge hlt.le, hlt.ne, Nat.ne_of_gt hpos,
          value, low, h1]
    · have h1 : n + 1 - m = k + 1 := by omega
      cases s <;> cases z <;> simp_all [f, special, a, child, value, v]
      ring_nf

private theorem cleared {s : Bool} {p : List ℕ} {q : State} (h : fits s p q) :
    den s * series s p = value s p.length q := by
  ext n
  induction n generalizing p q with
  | zero =>
    rw [value_step h, series_step s p, mul_add, mul_one, map_add, map_add,
      mul_left_comm (den s) X]
    simp
  | succ n ih =>
    rw [value_step h, series_step s p, mul_add, mul_one,
      mul_left_comm (den s) X,
      map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, mul_sum, map_sum, map_sum]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    simpa using ih (fits_child h hx)

private theorem root_values : value false 1 (.live 0 ∅ true) = 1 ∧
    den false * value true 1 (.live 0 ∅ true) = den true := by
  have hc := cat_eq
  have hq := geom_eq
  constructor <;> simp [value, weight, den] <;> grind only

private theorem constantCoeff_two : constantCoeff (2 : PS) = 2 :=
  map_ofNat (constantCoeff (R := ℚ)) 2

private theorem solved (s : Bool) : den false * invSeqAvoidGF (patterns s) = X := by
  rw [root]
  have h := cleared (fits_root s)
  change den s * series s [0] = value s 1 (.live 0 ∅ true) at h
  cases s with
  | false =>
    rw [mul_left_comm, h, root_values.1, mul_one]
  | true =>
    have hn : den true ≠ 0 := by
      intro hz
      have hh := congrArg constantCoeff hz
      norm_num [den, constantCoeff_two] at hh
    apply mul_left_cancel₀ hn
    calc den true * (den false * (X * series true [0])) =
        X * (den false * (den true * series true [0])) := by ring
      _ = _ := by rw [h, root_values.2, mul_comm]

end CatalanAvoidance

open PowerSeries CatalanAvoidance in
/-- **A Catalan generating function for two sets of five patterns.** Let
$B = \{010, 101, 102, 201, 210\}$ and $B' = \{011, 101, 110, 201, 210\}$, where a pattern is
written as a digit string ($101$ is the triple $(1, 0, 1)$). For a set $A$ of patterns let
$F_A(x) = \sum_{n \ge 1} |I_n(A)| x^n \in \mathbb{Q}[[x]]$ be the generating function of the
inversion sequences avoiding every pattern in $A$, and let $C(x) = \sum_{n \ge 0} C_n x^n$ be the
generating function of the Catalan numbers $C_n = \binom{2n}{n}/(n + 1)$. Then $F_B = F_{B'}$
and
$$(1 - x)(2 - C(x)) F_B(x) = x.$$

Since $C(x) = (1 - \sqrt{1 - 4x})/(2x)$ and $(1 - x)(2 - C(x))$ is a unit in $\mathbb{Q}[[x]]$,
this says $F_B(x) = F_{B'}(x) = x / ((1 - x)(2 - (1 - \sqrt{1 - 4x})/(2x)))$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 3 (`integers-2024-A76-thm-3`). -/
public theorem invSeqAvoidGF_010_101_102_201_210_catalan :
    invSeqAvoidGF ({![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![2, 0, 1], ![2, 1, 0]} : Set (Fin 3 → ℕ)) =
        invSeqAvoidGF ({![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![2, 0, 1], ![2, 1, 0]}
            : Set (Fin 3 → ℕ)) ∧
      (1 - X) * (2 - PowerSeries.mk fun n => (catalan n : ℚ)) *
          invSeqAvoidGF ({![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![2, 0, 1], ![2, 1, 0]}
              : Set (Fin 3 → ℕ)) = X := by
  refine ⟨?_, solved false⟩
  have hn : den false ≠ 0 := by
    intro hz
    have h := congrArg constantCoeff hz
    norm_num [den, cat, constantCoeff_two] at h
  exact mul_left_cancel₀ hn ((solved false).trans (solved true).symm)

end MetaMathlibExt
