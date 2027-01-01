/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedSchreierPadovan
import Mathlib.Order.Interval.Finset.Nat

/-!
# Schreier counts as Padovan-like sequences

The number of $(p, q)$-Schreier sets, and the number of maximal $(p, q)$-Schreier sets, with a
given maximum are the values of the Padovan-like sequences of Chu and Vasseur at multiples of
$q$.
-/

namespace MetaMathlibExt.schreierCount_eq_schreierPadovan

open Finset

/-- Count with an offset in the cardinality constraint, to track finite differences. -/
private def family (p q t n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter fun F =>
    n ∈ F ∧ ∃ a ∈ F, F ⊆ Icc a n ∧ p * (F.card + t) ≤ q * a

private theorem mem_family {p q t n : ℕ} {F : Finset ℕ} :
    F ∈ family p q t n ↔
      n ∈ F ∧ ∃ a ∈ F, 0 < a ∧ F ⊆ Icc a n ∧ p * (F.card + t) ≤ q * a := by
  simp only [family, mem_filter, mem_powerset, subset_iff, mem_Icc]
  grind

private theorem card_family_zero {p q : ℕ} (n : ℕ) :
    (family p q 0 n).card = schreierCount p q n := by
  unfold schreierCount
  congr 1
  ext F
  simp only [mem_family, mem_filter, mem_powerset, subset_iff, mem_Icc, Nat.add_zero]
  constructor
  · rintro ⟨hn, a, ha, hpos, hb, he⟩
    refine ⟨fun x hx => ⟨hpos.trans_le (hb hx).1, (hb hx).2⟩, hn, ?_⟩
    intro x hx
    exact le_trans he (Nat.mul_le_mul_left q (hb hx).1)
  · rintro ⟨hb, hn, hmin⟩
    have hne : F.Nonempty := ⟨n, hn⟩
    classical
    refine ⟨hn, F.min' hne, F.min'_mem hne, (hb (F.min'_mem hne)).1,
      fun x hx => ⟨by
        have h1 := (hb (F.min'_mem hne)).1
        have h2 := F.min'_le x hx
        omega, (hb hx).2⟩,
      hmin _ (F.min'_mem hne)⟩

/-- Let `G s n` consist of sets `F` with maximum `n` and positive minimum `a` satisfying
`R (F.card + s) a`. Suppose `0 < n ∧ R (1 + t) n` implies `0 < m ∧ R (1 + t) m`.
If `F ∈ G t n` and every element other than `n` is below `m`, replacing `n` by `m` gives
an element of `G t m`. -/
private theorem replace_max {G : ℕ → ℕ → Finset (Finset ℕ)} {R : ℕ → ℕ → Prop}
    {t n m : ℕ} {F : Finset ℕ}
    (hG : ∀ s n F, F ∈ G s n ↔ n ∈ F ∧ ∃ a ∈ F, 0 < a ∧ F ⊆ Icc a n ∧ R (F.card + s) a)
    (hsingle : 0 < n ∧ R (1 + t) n → 0 < m ∧ R (1 + t) m)
    (hF : F ∈ G t n) (hbelow : ∀ x ∈ F, x ≠ n → x < m) :
    insert m (F.erase n) ∈ G t m := by
  obtain ⟨hn, a, ha, hpos, hsub, he⟩ := (hG _ _ _).mp hF
  apply (hG _ _ _).mpr
  by_cases han : a = n
  · subst a
    rw [Icc_self] at hsub
    have hFeq := hsub.antisymm (singleton_subset_iff.mpr hn)
    rw [hFeq, card_singleton] at he
    obtain ⟨hm, hR⟩ := hsingle ⟨hpos, he⟩
    rw [hFeq, erase_singleton, insert_empty, card_singleton]
    exact ⟨mem_singleton_self m, m, mem_singleton_self m, hm, by simp, hR⟩
  have hm : m ∉ F.erase n := fun h =>
    (hbelow m (mem_erase.mp h).2 (mem_erase.mp h).1).false
  refine ⟨mem_insert_self .., a, mem_insert_of_mem (mem_erase.mpr ⟨han, ha⟩), hpos, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_Icc.mpr ⟨(hbelow a ha han).le, le_rfl⟩
    · obtain ⟨hxn, hx⟩ := mem_erase.mp hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hsub hx)).1, (hbelow x hx hxn).le⟩
  · rwa [card_insert_of_notMem hm, card_erase_add_one hn]

/-- Let `G s n` consist of the sets `F` containing `n` whose elements lie in `Icc a n` for some
`a ∈ F` with `0 < a` and `R (F.card + s) a`. Suppose the singleton condition
`0 < n ∧ R (1 + t) n` holds at `m` if and only if it holds at `m + 1`. Then
`(G t (m + 1)).card = (G t m).card + (G (t + 1) m).card`: the members of `G t (m + 1)`
containing `m` are counted by `G (t + 1) m` and the others by `G t m`. -/
private theorem card_succ_eq_add {G : ℕ → ℕ → Finset (Finset ℕ)} {R : ℕ → ℕ → Prop}
    {t m : ℕ}
    (hG : ∀ s n F, F ∈ G s n ↔ n ∈ F ∧ ∃ a ∈ F, 0 < a ∧ F ⊆ Icc a n ∧ R (F.card + s) a)
    (hsingle : 0 < m ∧ R (1 + t) m ↔ 0 < m + 1 ∧ R (1 + t) (m + 1)) :
    (G t (m + 1)).card = (G t m).card + (G (t + 1) m).card := by
  let S := G t (m + 1)
  have withPrev : (S.filter fun F => m ∈ F).card = (G (t + 1) m).card := by
    apply card_nbij' (fun F => F.erase (m + 1)) (insert (m + 1))
    · intro F hF
      obtain ⟨hF, hmF⟩ := mem_filter.mp hF
      obtain ⟨hn, a, ha, hpos, hsub, he⟩ := (hG _ _ _).mp hF
      have han : a ≠ m + 1 := by
        have hle := (mem_Icc.mp (hsub hmF)).1
        omega
      have hcard := card_pos.mpr ⟨m, hmF⟩
      refine (hG _ _ _).mpr ⟨mem_erase.mpr ⟨by omega, hmF⟩, a,
        mem_erase.mpr ⟨han, ha⟩, hpos, ?_, ?_⟩
      · simp only [subset_iff, mem_erase, mem_Icc] at *
        grind
      · rw [card_erase_of_mem hn, show F.card - 1 + (t + 1) = F.card + t by omega]
        exact he
    · intro F hF
      obtain ⟨hmF, a, ha, hpos, hsub, he⟩ := (hG _ _ _).mp hF
      have hnew : m + 1 ∉ F := fun h => (Nat.not_succ_le_self m) (mem_Icc.mp (hsub h)).2
      refine mem_filter.mpr ⟨(hG _ _ _).mpr ⟨mem_insert_self .., a, mem_insert_of_mem ha,
        hpos, ?_, ?_⟩, mem_insert_of_mem hmF⟩
      · simp only [subset_iff, mem_insert, mem_Icc] at *
        grind
      · rwa [card_insert_of_notMem hnew, show F.card + 1 + t = F.card + (t + 1) by omega]
    · intro F hF
      exact insert_erase ((hG _ _ _).mp (mem_filter.mp hF).1).1
    · intro F hF
      obtain ⟨-, a, -, -, hsub, -⟩ := (hG _ _ _).mp hF
      apply erase_insert
      intro h
      have := (mem_Icc.mp (hsub h)).2
      omega
  have withoutPrev : (S.filter fun F => m ∉ F).card = (G t m).card := by
    apply card_nbij' (fun F => insert m (F.erase (m + 1)))
      (fun F => insert (m + 1) (F.erase m))
    · intro F hF
      obtain ⟨hF, hmF⟩ := mem_filter.mp hF
      apply replace_max hG hsingle.mpr hF
      obtain ⟨-, a, -, -, hsub, -⟩ := (hG _ _ _).mp hF
      intro x hx hxn
      have hxm : x ≠ m := fun h => hmF (h ▸ hx)
      have hle := (mem_Icc.mp (hsub hx)).2
      omega
    · intro F hF
      refine mem_filter.mpr ⟨replace_max hG hsingle.mp hF ?_, by simp⟩
      obtain ⟨-, a, -, -, hsub, -⟩ := (hG _ _ _).mp hF
      intro x hx _
      exact Nat.lt_succ_of_le (mem_Icc.mp (hsub hx)).2
    · intro F hF
      obtain ⟨hF, hmF⟩ := mem_filter.mp hF
      have hnF := ((hG _ _ _).mp hF).1
      ext x
      simp only [mem_insert, mem_erase]
      grind
    · intro F hF
      obtain ⟨hmF, a, -, -, hsub, -⟩ := (hG _ _ _).mp hF
      ext x
      simp only [subset_iff, mem_insert, mem_Icc, mem_erase] at *
      grind
  rw [← withPrev, ← withoutPrev, add_comm (card _), card_filter_add_card_filter_not]

private theorem difference_step {p q t m : ℕ} (hp : 0 < p)
    (h : p * (t + 1) ≤ q * m) :
    (family p q t (m + 1)).card = (family p q t m).card + (family p q (t + 1) m).card := by
  refine card_succ_eq_add (R := fun c a => p * c ≤ q * a) (fun _ _ _ => mem_family) ?_
  rw [Nat.add_comm 1 t]
  have hm := Nat.pos_of_mul_pos_left ((Nat.mul_pos hp (Nat.succ_pos t)).trans_le h)
  exact iff_of_true ⟨hm, h⟩ ⟨Nat.succ_pos m, h.trans (Nat.mul_le_mul_left q (Nat.le_succ m))⟩

/-- In the initial range `t * p + q ≤ n * q` and `n * q - t * p - q < p + q`, a cardinality
`c ≥ 2` satisfying `p * (c + t) ≤ q * a` forces `n < a + 2`. -/
private theorem lt_add_two_of_base {p q t n a c : ℕ}
    (hK : t * p + q ≤ n * q) (hlt : n * q - t * p - q < p + q)
    (hc : 2 ≤ c) (he : p * (c + t) ≤ q * a) : n < a + 2 := by
  rw [Nat.sub_sub, Nat.sub_lt_iff_lt_add hK] at hlt
  have hmin := (Nat.mul_le_mul_left p (Nat.add_le_add_right hc t)).trans he
  rw [Nat.mul_add, Nat.mul_comm p 2, Nat.mul_comm p t] at hmin
  by_contra! hgap
  have hmax := Nat.mul_le_mul_right q hgap
  rw [Nat.add_mul, Nat.mul_comm a q] at hmax
  omega

/-- Let `R` be a relation with `R c a → p * c ≤ q * a`, and let `0 < p`, `1 ≤ n`,
`t * p + q ≤ n * q` and `n * q - t * p - q < p + q`. Then a set `F` contains `n` and lies in
`Icc a n` for some `a ∈ F` with `0 < a` and `R (F.card + t) a` if and only if either
`F = {n}` and `R (1 + t) n`, or `F = {n - 1, n}` and `R (2 + t) (n - 1)`. -/
private theorem mem_iff_of_base {p q t n : ℕ} {R : ℕ → ℕ → Prop}
    (hR : ∀ c a, R c a → p * c ≤ q * a) (hp : 0 < p)
    (hK : t * p + q ≤ n * q) (hlt : n * q - t * p - q < p + q) (hn : 1 ≤ n)
    {F : Finset ℕ} :
    (n ∈ F ∧ ∃ a ∈ F, 0 < a ∧ F ⊆ Icc a n ∧ R (F.card + t) a) ↔
      (F = {n} ∧ R (1 + t) n) ∨ (F = insert (n - 1) {n} ∧ R (2 + t) (n - 1)) := by
  have hpair : (insert (n - 1) {n} : Finset ℕ).card = 2 := card_pair (by omega)
  constructor
  · rintro ⟨hnF, a, ha, -, hsub, he⟩
    have hpos : 1 ≤ F.card := card_pos.mpr ⟨n, hnF⟩
    rcases eq_or_lt_of_le hpos with hone | htwo
    · obtain ⟨x, rfl⟩ := card_eq_one.mp hone.symm
      simp only [mem_singleton] at hnF ha
      subst x a
      exact Or.inl ⟨rfl, by rwa [card_singleton] at he⟩
    · -- Two or more elements force the entire set into the last two positions.
      have hgap := lt_add_two_of_base hK hlt htwo (hR _ _ he)
      have hsize := card_le_card hsub
      rw [Nat.card_Icc] at hsize
      have ha_eq : a = n - 1 := by omega
      have hFeq : F = insert (n - 1) {n} := by
        refine eq_of_subset_of_card_le ?_ (hpair.le.trans htwo)
        intro x hx
        have := mem_Icc.mp (hsub hx)
        simp only [mem_insert, mem_singleton]
        omega
      exact Or.inr ⟨hFeq, by rwa [hFeq, hpair, ha_eq] at he⟩
  · rintro (⟨rfl, hS1⟩ | ⟨rfl, hS2⟩)
    · exact ⟨mem_singleton_self n, n, mem_singleton_self n, hn, by simp, by rwa [card_singleton]⟩
    · have hpos : 0 < n - 1 := Nat.pos_of_mul_pos_left
        ((Nat.mul_pos hp (by omega : 0 < 2 + t)).trans_le (hR _ _ hS2))
      refine ⟨mem_insert_of_mem (mem_singleton_self n), n - 1,
        mem_insert_self _ _, hpos, ?_, by rwa [hpair]⟩
      simp [insert_subset_iff]

/-- In the initial range the family has at most two members: the singleton and the pair. -/
private theorem mem_family_of_base {p q t n : ℕ} (hp : 0 < p)
    (hK : t * p + q ≤ n * q) (hlt : n * q - t * p - q < p + q) (hn : 1 ≤ n)
    {F : Finset ℕ} :
    F ∈ family p q t n ↔
      (F = {n} ∧ p * (1 + t) ≤ q * n) ∨
        (F = insert (n - 1) {n} ∧ p * (2 + t) ≤ q * (n - 1)) :=
  mem_family.trans
    (mem_iff_of_base (R := fun c a => p * c ≤ q * a) (fun _ _ h => h) hp hK hlt hn)

/-- Count the two distinct candidates in the initial range, each subject to its own condition. -/
private theorem card_of_mem_singleton_or_pair {n : ℕ} (hn : 1 ≤ n) {S : Finset (Finset ℕ)}
    {P Q : Prop} [decP : Decidable P] [decQ : Decidable Q]
    (h : ∀ F, F ∈ S ↔ (F = {n} ∧ P) ∨ (F = insert (n - 1) {n} ∧ Q)) :
    S.card = (if P then 1 else 0) + (if Q then 1 else 0) := by
  have hne : ({n} : Finset ℕ) ≠ insert (n - 1) {n} := by
    intro he
    have : n - 1 ∈ ({n} : Finset ℕ) := he ▸ mem_insert_self _ _
    simp only [mem_singleton] at this
    omega
  have hS : S = (if P then {{n}} else ∅) ∪ (if Q then {insert (n - 1) {n}} else ∅) := by
    ext F
    rw [h]
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
  rw [hS]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq, hne]

private theorem card_family_base {p q t n : ℕ} (hp : 0 < p)
    (hK : t * p + q ≤ n * q) (hlt : n * q - t * p - q < p + q) (hn : 1 ≤ n) :
    (family p q t n).card = schreierPadovan p q (n * q - t * p - q) := by
  have hcard := card_of_mem_singleton_or_pair hn (fun _ => mem_family_of_base hp hK hlt hn)
  rw [hcard, schreierPadovan, dite_eq_right (fun h => hlt.not_ge h.1),
    Nat.mul_sub, Nat.mul_one, Nat.mul_comm q n,
    show p * (1 + t) = t * p + p by ring, show p * (2 + t) = t * p + 2 * p by ring]
  split_ifs <;> omega

/-- For `0 < p`, translating by `p` matches the family at maximum `m` and offset `0` with
that at maximum `m + p` and offset `q`. This adapts the bijection in
`card_maximalSchreierFamily_zero_eq_card_add` to the inequality constraint. -/
private theorem translate {p q : ℕ} (hp : 0 < p) (m : ℕ) :
    (family p q 0 m).card = (family p q q (m + p)).card := by
  let lift (F : Finset ℕ) := F.image (· + p)
  have hinj : Function.Injective (fun x : ℕ => x + p) := fun _ _ h => Nat.add_right_cancel h
  have hlift (F : Finset ℕ) : lift F ∈ family p q q (m + p) ↔ F ∈ family p q 0 m := by
    have hshift (a : ℕ) :
        lift F ⊆ Icc (a + p) (m + p) ∧ p * ((lift F).card + q) ≤ q * (a + p) ↔
          F ⊆ Icc a m ∧ p * F.card ≤ q * a := by
      unfold lift
      rw [card_image_of_injective _ hinj, Nat.mul_add, Nat.mul_add, Nat.mul_comm q p,
        Nat.add_le_add_iff_right, image_subset_iff, subset_iff]
      simp only [mem_Icc, Nat.add_le_add_iff_right]
    simp only [mem_family, lift, mem_image, Nat.add_zero]
    constructor
    · rintro ⟨⟨_, hm, heqm⟩, _, ⟨a, ha, rfl⟩, -, h⟩
      have h' := (hshift a).mp h
      have hpos := Nat.mul_pos hp (card_pos.mpr ⟨a, ha⟩)
      exact ⟨hinj heqm ▸ hm, a, ha, Nat.pos_of_mul_pos_left (hpos.trans_le h'.2), h'⟩
    · rintro ⟨hm, a, ha, hpos, h⟩
      exact ⟨⟨m, hm, rfl⟩, a + p, ⟨a, ha, rfl⟩, by omega, (hshift a).mpr h⟩
  apply card_nbij lift (fun F hF => (hlift F).mpr hF)
  · intro F _ G _ h
    exact Finset.image_injective hinj h
  · intro G hG
    obtain ⟨-, a, ha, -, hsub, he⟩ := mem_family.mp hG
    have hpos := Nat.mul_pos hp (card_pos.mpr ⟨a, ha⟩)
    rw [Nat.mul_add, Nat.mul_comm p q] at he
    have hpa : p < a := Nat.lt_of_mul_lt_mul_left ((Nat.lt_add_of_pos_left hpos).trans_le he)
    let F := G.image (· - p)
    have hFG : lift F = G := by
      unfold lift F
      rw [image_image]
      refine (image_congr ?_).trans image_id'
      intro x hx
      exact Nat.sub_add_cancel (hpa.le.trans (mem_Icc.mp (hsub hx)).1)
    exact ⟨F, (hlift F).mp (hFG ▸ hG), hFG⟩

/-- Extend the initial values to `C t (m + 1) = a (m * q - t * p)` for `t ≤ q` and `t * p ≤ m * q`.
Translation reduces offset `q` to zero; smaller offsets follow the Padovan recurrence. -/
private theorem card_eq_padovan_of_rec {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (C : ℕ → ℕ → ℕ) (a : ℕ → ℕ)
    (hbase : ∀ {t n}, t * p + q ≤ n * q → n * q - t * p - q < p + q → 1 ≤ n →
      C t n = a (n * q - t * p - q))
    (htranslate : ∀ n, C 0 n = C q (n + p))
    (hstep : ∀ {t m}, p * (t + 1) < q * m → C t (m + 1) = C t m + C (t + 1) m)
    (hrec : ∀ {k}, p + q ≤ k → a k = a (k - q) + a (k - p - q)) :
    ∀ m t : ℕ, t ≤ q → t * p + q ≤ (m + 1) * q → C t (m + 1) = a ((m + 1) * q - t * p - q) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t ht hK
    by_cases hlt : (m + 1) * q - t * p - q < p + q
    · exact hbase hK hlt (Nat.succ_pos m)
    have hge := Nat.le_of_not_lt hlt
    rcases eq_or_lt_of_le ht with htq | hltq
    · subst t
      have hmp : p ≤ m := by
        rw [Nat.mul_comm q p, Nat.succ_mul] at hK
        exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right hK) hq
      have htr := htranslate (m - p + 1)
      rw [show m - p + 1 + p = m + 1 by omega] at htr
      have hzero : 0 * p + q ≤ (m - p + 1) * q := by
        rw [Nat.zero_mul, Nat.succ_mul]
        omega
      rw [← htr, ih (m - p) (by omega) 0 (Nat.zero_le q) hzero,
        show m - p + 1 = m + 1 - p by omega, Nat.sub_mul, Nat.mul_comm p q,
        Nat.zero_mul, Nat.sub_zero]
    · have hm : m ≠ 0 := by
        rintro rfl
        rw [Nat.zero_add, Nat.one_mul] at hge
        omega
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := Nat.exists_eq_succ_of_ne_zero hm
      have hmul : (s + 1 + 1) * q = (s + 1) * q + q := Nat.succ_mul _ _
      have hmul' : (t + 1) * p = t * p + p := Nat.succ_mul _ _
      have hdiff : p * (t + 1) < q * (s + 1) := by
        rw [Nat.mul_comm p, Nat.mul_comm q]
        omega
      rw [hstep hdiff, hrec hge, ih s (by omega) t ht (by omega),
        ih s (by omega) (t + 1) hltq (by omega)]
      congr 2 <;> omega

private theorem card_family_eq_padovan {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ m t : ℕ, t ≤ q → t * p + q ≤ (m + 1) * q →
      (family p q t (m + 1)).card = schreierPadovan p q ((m + 1) * q - t * p - q) :=
  card_eq_padovan_of_rec hp hq (fun t n => (family p q t n).card) (schreierPadovan p q)
    (fun {_ _} => card_family_base hp) (translate hp)
    (fun {_ _} h => difference_step hp h.le) (fun {_} => schreierPadovan_rec hq)

private theorem maxDifference_step {p q t m : ℕ}
    (hne1 : q * (m + 1) ≠ p * (1 + t)) (hne2 : q * m ≠ p * (1 + t)) :
    (maximalSchreierFamily p q t (m + 1)).card =
      (maximalSchreierFamily p q t m).card + (maximalSchreierFamily p q (t + 1) m).card :=
  card_succ_eq_add (R := fun c a => q * a = p * c) (fun _ _ _ => mem_maximalSchreierFamily)
    (iff_of_false (fun h => hne2 h.2) (fun h => hne1 h.2))

/-- In the initial range the maximal family has at most two members. -/
private theorem mem_maxFamily_of_base {p q t n : ℕ} (hp : 0 < p)
    (hK : t * p + q ≤ n * q) (hlt : n * q - t * p - q < p + q) (hn : 1 ≤ n)
    {F : Finset ℕ} :
    F ∈ maximalSchreierFamily p q t n ↔
      (F = {n} ∧ q * n = p * (1 + t)) ∨
        (F = insert (n - 1) {n} ∧ q * (n - 1) = p * (2 + t)) :=
  mem_maximalSchreierFamily.trans
    (mem_iff_of_base (R := fun c a => q * a = p * c) (fun _ _ h => h.ge) hp hK hlt hn)

private theorem card_maxFamily_base {p q t n : ℕ} (hp : 0 < p)
    (hK : t * p + q ≤ n * q) (hlt : n * q - t * p - q < p + q) (hn : 1 ≤ n) :
    (maximalSchreierFamily p q t n).card = maximalSchreierPadovan p q (n * q - t * p - q) := by
  have hcard := card_of_mem_singleton_or_pair hn (fun _ => mem_maxFamily_of_base hp hK hlt hn)
  rw [hcard, maximalSchreierPadovan, dite_eq_right (fun h => hlt.not_ge h.1),
    Nat.mul_sub, Nat.mul_one, Nat.mul_comm q n,
    show p * (1 + t) = t * p + p by ring, show p * (2 + t) = t * p + 2 * p by ring]
  split_ifs <;> omega

private theorem card_maxFamily_eq_padovan {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ m t : ℕ, t ≤ q → t * p + q ≤ (m + 1) * q →
      (maximalSchreierFamily p q t (m + 1)).card =
        maximalSchreierPadovan p q ((m + 1) * q - t * p - q) := by
  refine card_eq_padovan_of_rec hp hq (fun t n => (maximalSchreierFamily p q t n).card)
    (maximalSchreierPadovan p q) (fun {_ _} => card_maxFamily_base hp)
    (card_maximalSchreierFamily_zero_eq_card_add hp) ?_ (fun {_} => maximalSchreierPadovan_rec hq)
  intro t m h
  rw [Nat.add_comm t 1] at h
  exact maxDifference_step (ne_of_gt (h.trans_le (Nat.mul_le_mul_left q (Nat.le_succ m))))
    (ne_of_gt h)

end MetaMathlibExt.schreierCount_eq_schreierPadovan

namespace MetaMathlibExt

/-- **Schreier counts as Padovan-like sequences.** Write $a_{p,q,k}$ and $a^{(m)}_{p,q,k}$ for the
Padovan-like sequences for Schreier sets and for maximal Schreier sets. For positive integers $p$,
$q$ and $n$, the number $|S^{p/q}_n|$ of $(p, q)$-Schreier sets with maximum $n$ equals
$a_{p,q,(n-1)q}$, and the number $|M^{p/q}_n|$ of maximal $(p, q)$-Schreier sets with maximum $n$
equals $a^{(m)}_{p,q,(n-1)q}$.

Source: Hùng Việt Chu and Zachary Louis Vasseur, *Linear Recurrences of Generalized Schreier
Sets Revisited*, Journal of Integer Sequences 29 (2026), Article 26.2.2, Theorem 1
(`jis-2026-26.2.2-thm-1`). -/
public theorem schreierCount_eq_schreierPadovan {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hn : 1 ≤ n) :
    schreierCount p q n = schreierPadovan p q ((n - 1) * q) ∧
      maximalSchreierCount p q n = maximalSchreierPadovan p q ((n - 1) * q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp' : 0 < p := by omega
  have hq' : 0 < q := by omega
  have hex0 : 0 * p + q ≤ (m + 1) * q := by
    have hle : q ≤ (m + 1) * q := by
      calc q = q * 1 := by ring
      _ ≤ q * (m + 1) := Nat.mul_le_mul_left q (by omega)
      _ = (m + 1) * q := Nat.mul_comm q (m + 1)
    omega
  have hidx : (m + 1 - 1) * q = (m + 1) * q - 0 * p - q := by
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨?_, ?_⟩
  · have h := schreierCount_eq_schreierPadovan.card_family_eq_padovan hp' hq' m 0
      (Nat.zero_le q) hex0
    rw [schreierCount_eq_schreierPadovan.card_family_zero] at h
    rw [hidx]
    exact h
  · have h := schreierCount_eq_schreierPadovan.card_maxFamily_eq_padovan hp' hq' m 0
      (Nat.zero_le q) hex0
    rw [card_maximalSchreierFamily_zero hq'] at h
    rw [hidx]
    exact h

end MetaMathlibExt
