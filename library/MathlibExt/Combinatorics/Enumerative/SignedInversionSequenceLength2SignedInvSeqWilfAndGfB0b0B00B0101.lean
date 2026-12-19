/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Subtype
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.Inverse


/-!
# Signed inversion sequences in class C2

We prove the Wilf-equivalence and coefficient formula for class C2 in Toufik Mansour and
Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2 Signed Patterns*,
INTEGERS 26 (2026), Article A74, Theorem 3 (C2).
-/

namespace MetaMathlibExt

open Nat PowerSeries

private abbrev c2Patterns (last : Bool) : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.eq, last, !last⟩, ⟨.lt, true, false⟩, ⟨.lt, false, false⟩}

private def c2Compatible (last : Bool) (x y : ℕ × Bool) : Prop :=
  (y.2 = false → y.1 ≤ x.1) ∧
    (x.2 = true → y.2 = true → x.1 ≠ y.1) ∧
    (x.2 = last → y.2 = !last → x.1 ≠ y.1)

private theorem c2Avoids_iff (last : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) :
    (∀ p ∈ c2Patterns last, ¬ SignedInvSeqContains e p) ↔
      ∀ i j, i < j → c2Compatible last (e i) (e j) := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ c2Patterns last ↔
        c2Compatible last (e i) (e j) := by
    cases last <;> cases hi : (e i).2 <;> cases hj : (e j).2 <;>
      simp [c2Patterns, c2Compatible, hi, hj, SignedPattern2.mk.injEq,
        compare_lt_iff_lt, not_lt, and_comm]
  constructor
  · intro h i j hij
    exact (pair i j).mp fun hm => h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h p hm ⟨i, j, hij, ho, hs, ht⟩
    apply (pair i j).mpr (h i j hij)
    simpa only [ho, hs, ht] using hm

private abbrev C2Words (n : ℕ) :=
  {f : Fin n → ℕ // (∀ i, f i ≤ i) ∧ ∀ i j, f i = f j → f i ≠ 0 → i = j}

private abbrev C2Avoiders (last : Bool) (n : ℕ) :=
  {e : Fin n → ℕ × Bool //
    (∀ i, (e i).1 ≤ i) ∧ ∀ i j, i < j → c2Compatible last (e i) (e j)}

private theorem c2Unbarred_zero (last : Bool) {n : ℕ} (e : C2Avoiders last (n + 1))
    (i : Fin (n + 1)) (hi : (e.val i).2 = false) : (e.val i).1 = 0 := by
  have h0 : (e.val 0).1 = 0 := Nat.le_zero.mp (e.property.1 0)
  by_cases hiz : i = 0
  · simpa [hiz] using h0
  · have h := (e.property.2 0 i (Fin.pos_iff_ne_zero.mpr hiz)).1 hi
    omega

private def c2Magnitudes (last : Bool) {n : ℕ} (e : C2Avoiders last (n + 1)) :
    C2Words (n + 1) :=
  ⟨fun i => (e.val i).1, e.property.1, by
    intro i j he hne
    have barred (k : Fin (n + 1)) (hk : (e.val k).1 ≠ 0) : (e.val k).2 = true := by
      cases hb : (e.val k).2
      · exact False.elim (hk (c2Unbarred_zero last e k hb))
      · rfl
    have hi := barred i hne
    have hj := barred j (fun hz => hne (he.trans hz))
    rcases lt_trichotomy i j with hij | hij | hji
    · exact False.elim ((e.property.2 i j hij).2.1 hi hj he)
    · exact hij
    · exact False.elim ((e.property.2 j i hji).2.1 hj hi he.symm)⟩

private theorem c2Word_zero {n : ℕ} (f : C2Words (n + 1)) : f.val 0 = 0 :=
  Nat.le_zero.mp (f.property.1 0)

private def c2Pivot (last : Bool) {n : ℕ} (f : C2Words (n + 1)) : Fin (n + 1) :=
  if last then (Finset.univ.filter fun i => f.val i = 0).max'
    ⟨0, by simp [c2Word_zero f]⟩ else 0

private theorem c2Pivot_zero (last : Bool) {n : ℕ} (f : C2Words (n + 1)) :
    f.val (c2Pivot last f) = 0 := by
  cases last with
  | false => exact c2Word_zero f
  | true =>
      have hm := Finset.max'_mem (Finset.univ.filter fun i : Fin (n + 1) => f.val i = 0)
        ⟨0, by simp [c2Word_zero f]⟩
      exact (Finset.mem_filter.mp hm).2

private theorem c2Le_pivot {n : ℕ} (f : C2Words (n + 1)) (i : Fin (n + 1))
    (hi : f.val i = 0) : i ≤ c2Pivot true f := by
  exact Finset.le_max' _ _ (by simp [hi])

private theorem c2Zero_bar_pivot (last : Bool) {n : ℕ} (e : C2Avoiders last (n + 1))
    (i : Fin (n + 1)) (hz : (e.val i).1 = 0) (hb : (e.val i).2 = true) :
    i = c2Pivot last (c2Magnitudes last e) := by
  have hp := c2Pivot_zero last (c2Magnitudes last e)
  cases last with
  | true =>
      have hle := c2Le_pivot (c2Magnitudes true e) i hz
      apply le_antisymm hle
      by_contra hn
      have hlt : i < c2Pivot true (c2Magnitudes true e) := lt_of_not_ge hn
      have h := e.property.2 i _ hlt
      cases hs : (e.val (c2Pivot true (c2Magnitudes true e))).2
      · exact h.2.2 hb hs (hz.trans hp.symm)
      · exact h.2.1 hb hs (hz.trans hp.symm)
  | false =>
      change i = 0
      by_contra hn
      have h := e.property.2 0 i (Fin.pos_iff_ne_zero.mpr hn)
      cases hs : (e.val 0).2
      · exact h.2.2 hs hb ((c2Word_zero (c2Magnitudes false e)).trans hz.symm)
      · exact h.2.1 hs hb ((c2Word_zero (c2Magnitudes false e)).trans hz.symm)

private def c2Sign (last b : Bool) {n : ℕ} (f : C2Words (n + 1))
    (i : Fin (n + 1)) : Bool :=
  if f.val i = 0 then if i = c2Pivot last f then b else false else true

private def c2Signed (last b : Bool) {n : ℕ} (f : C2Words (n + 1)) :
    C2Avoiders last (n + 1) :=
  ⟨fun i => (f.val i, c2Sign last b f i), f.property.1, by
    intro i j hij
    have zero (k : Fin (n + 1)) (h : c2Sign last b f k = false) : f.val k = 0 := by
      by_contra hn
      simp [c2Sign, hn] at h
    have pivot (k : Fin (n + 1)) (hz : f.val k = 0)
        (hb : c2Sign last b f k = true) : k = c2Pivot last f := by
      by_contra hn
      simp [c2Sign, hz, hn] at hb
    refine ⟨fun hj => by simp [zero j hj], ?_, ?_⟩
    · intro hi hj he
      by_cases hz : f.val i = 0
      · have hzi := pivot i hz hi
        have hzj := pivot j (he.symm.trans hz) hj
        exact (_root_.ne_of_lt hij) (hzi.trans hzj.symm)
      · exact (_root_.ne_of_lt hij) (f.property.2 i j he hz)
    · intro hi hj he
      by_cases hz : f.val i = 0
      · have hzj : f.val j = 0 := he.symm.trans hz
        cases last with
        | true =>
            have hip := pivot i hz hi
            exact (not_lt_of_ge (hip ▸ c2Le_pivot f j hzj)) hij
        | false =>
            have hjp := pivot j hzj hj
            change j = 0 at hjp
            subst j
            exact (Fin.not_lt_zero i) hij
      · exact (_root_.ne_of_lt hij) (f.property.2 i j he hz)⟩

private def c2Equiv (last : Bool) (n : ℕ) :
    C2Avoiders last (n + 1) ≃ C2Words (n + 1) × Bool where
  toFun e := (c2Magnitudes last e,
    (e.val (c2Pivot last (c2Magnitudes last e))).2)
  invFun fb := c2Signed last fb.2 fb.1
  left_inv e := by
    apply Subtype.ext
    funext i
    apply Prod.ext
    · rfl
    change c2Sign last _ (c2Magnitudes last e) i = (e.val i).2
    by_cases hz : (c2Magnitudes last e).val i = 0
    · by_cases hp : i = c2Pivot last (c2Magnitudes last e)
      · simp [c2Sign, hp, c2Pivot_zero]
      · cases hb : (e.val i).2
        · simp [c2Sign, hz, hp]
        · exact False.elim (hp (c2Zero_bar_pivot last e i hz hb))
    · cases hb : (e.val i).2
      · exact False.elim (hz (c2Unbarred_zero last e i hb))
      · simp [c2Sign, hz]
  right_inv fb := by
    rcases fb with ⟨f, b⟩
    have hf : c2Magnitudes last (c2Signed last b f) = f := Subtype.ext rfl
    apply Prod.ext hf
    change c2Sign last b f (c2Pivot last (c2Magnitudes last (c2Signed last b f))) = b
    rw [hf]
    simp [c2Sign, c2Pivot_zero]

private theorem c2Count_eq (last : Bool) (n : ℕ) :
    signedInvAvoidCount (c2Patterns last) (n + 1) = Nat.card (C2Words (n + 1)) * 2 := by
  rw [signedInvAvoidCount]
  have eqv :
      {e : Fin (n + 1) → ℕ × Bool //
        (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ c2Patterns last, ¬ SignedInvSeqContains e p} ≃
      C2Avoiders last (n + 1) :=
    Equiv.subtypeEquivRight fun e => and_congr_right fun _ => c2Avoids_iff last e
  rw [Nat.card_congr (eqv.trans (c2Equiv last n)), Nat.card_prod]
  simp

private noncomputable instance c2WordsFintype (n : ℕ) : Fintype (C2Words n) :=
  Fintype.ofInjective
    (fun (f : C2Words n) (i : Fin n) =>
      (⟨f.val i, Nat.lt_succ_of_le (f.property.1 i)⟩ : Fin (i.val + 1)))
    (by
      intro f g h
      apply Subtype.ext
      funext i
      exact congrArg (fun a => (a i).val) h)

private def c2Zeros {n : ℕ} (f : C2Words n) : ℕ :=
  (Finset.univ.filter fun i => f.val i = 0).card

private abbrev C2Layer (n k : ℕ) := {f : C2Words n // c2Zeros f = k}

private def c2Available {n : ℕ} (f : C2Words n) : Finset ℕ :=
  Finset.Icc 1 n \ (Finset.univ.filter fun i => f.val i ≠ 0).image f.val

private theorem c2Available_mem {n : ℕ} (f : C2Words n) (x : ℕ) :
    x ∈ c2Available f ↔ 1 ≤ x ∧ x ≤ n ∧ ∀ i, f.val i ≠ x := by
  simp only [c2Available, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, h⟩
    refine ⟨hlo, hhi, fun i he => ?_⟩
    exact h i (by omega) he
  · rintro ⟨hlo, hhi, h⟩
    exact ⟨⟨hlo, hhi⟩, fun i _ => h i⟩

private theorem c2Available_card {n : ℕ} (f : C2Words n) :
    (c2Available f).card = c2Zeros f := by
  have hs : (Finset.univ.filter fun i => f.val i ≠ 0).image f.val ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hne := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr ⟨by omega, by have := f.property.1 i; omega⟩
  have hinj : Set.InjOn f.val ↑(Finset.univ.filter fun i => f.val i ≠ 0) := by
    intro i hi j _ he
    exact f.property.2 i j he (Finset.mem_filter.mp hi).2
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_image_of_injOn hinj] at hc
  have hz := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => f.val i = 0)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.card_Icc] at hc hz
  change (c2Available f).card + (Finset.univ.filter fun i => f.val i ≠ 0).card = n at hc
  change (Finset.univ.filter fun i => f.val i = 0).card +
    (Finset.univ.filter fun i => f.val i ≠ 0).card = n at hz
  change (c2Available f).card = (Finset.univ.filter fun i => f.val i = 0).card
  omega

private def c2Init {n : ℕ} (f : C2Words (n + 1)) : C2Words n :=
  ⟨fun i => f.val i.castSucc, fun i => f.property.1 i.castSucc, by
    intro i j he hn
    exact Fin.castSucc_injective _ (f.property.2 _ _ he hn)⟩

private def c2Snoc {n : ℕ} (f : C2Words n) (x : ℕ)
    (hx : x = 0 ∨ x ∈ c2Available f) : C2Words (n + 1) :=
  ⟨Fin.snoc f.val x, by
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, Fin.val_last]
        rcases hx with rfl | hx
        · exact Nat.zero_le _
        · exact (c2Available_mem f x).mp hx |>.2.1
      · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using f.property.1 j
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;>
        refine Fin.lastCases ?_ (fun j => ?_) j
      · exact fun _ _ => rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro he hn
        rcases hx with rfl | hx
        · exact False.elim (hn rfl)
        · exact False.elim (((c2Available_mem f x).mp hx).2.2 j he.symm)
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro he hn
        rcases hx with rfl | hx
        · exact False.elim (hn he)
        · exact False.elim (((c2Available_mem f x).mp hx).2.2 i he)
      · simp only [Fin.snoc_castSucc]
        intro he hn
        exact congrArg Fin.castSucc (f.property.2 i j he hn)⟩

private theorem c2Last_available {n : ℕ} (f : C2Words (n + 1))
    (hn : f.val (Fin.last n) ≠ 0) : f.val (Fin.last n) ∈ c2Available (c2Init f) := by
  apply (c2Available_mem _ _).mpr
  refine ⟨by omega, f.property.1 (Fin.last n), fun i he => ?_⟩
  have hi := f.property.2 i.castSucc (Fin.last n) he (fun hz => hn (he.symm.trans hz))
  exact Fin.castSucc_ne_last i hi

private theorem c2Snoc_init {n : ℕ} (f : C2Words (n + 1))
    (hx : f.val (Fin.last n) = 0 ∨ f.val (Fin.last n) ∈ c2Available (c2Init f)) :
    c2Snoc (c2Init f) (f.val (Fin.last n)) hx = f := by
  apply Subtype.ext
  exact Fin.snoc_init_self f.val

private theorem c2Zeros_snoc {n : ℕ} (f : C2Words n) (x : ℕ)
    (hx : x = 0 ∨ x ∈ c2Available f) :
    c2Zeros (c2Snoc f x hx) = c2Zeros f + if x = 0 then 1 else 0 := by
  change ((Finset.univ : Finset (Fin (n + 1))).filter
    (fun i => Fin.snoc (α := fun _ => ℕ) f.val x i = 0)).card = c2Zeros f + if x = 0 then 1 else 0
  rw [Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.card_filter]
  rfl

private theorem c2Zeros_init {n : ℕ} (f : C2Words (n + 1)) :
    c2Zeros f = c2Zeros (c2Init f) + if f.val (Fin.last n) = 0 then 1 else 0 := by
  have hx : f.val (Fin.last n) = 0 ∨ f.val (Fin.last n) ∈ c2Available (c2Init f) := by
    by_cases h : f.val (Fin.last n) = 0
    · exact Or.inl h
    · exact Or.inr (c2Last_available f h)
  simpa only [c2Snoc_init] using c2Zeros_snoc (c2Init f) _ hx

private def c2LayerEquiv (n k : ℕ) :
    C2Layer (n + 1) (k + 1) ≃
      C2Layer n k ⊕ (Σ f : C2Layer n (k + 1), ↥(c2Available f.val)) where
  toFun g := by
    have hz := c2Zeros_init g.val
    by_cases hn : g.val.val (Fin.last n) = 0
    · exact Sum.inl ⟨c2Init g.val, by rw [ite_eq_left hn] at hz; omega⟩
    · exact Sum.inr ⟨⟨c2Init g.val, by
        rw [ite_eq_right hn] at hz
        simpa using hz.symm.trans g.property⟩,
        ⟨g.val.val (Fin.last n), c2Last_available g.val hn⟩⟩
  invFun g := by
    rcases g with f | ⟨f, x⟩
    · exact ⟨c2Snoc f.val 0 (Or.inl rfl), by simp [c2Zeros_snoc, f.property]⟩
    · have hn : x.val ≠ 0 := by have := (c2Available_mem f.val x.val).mp x.property; omega
      exact ⟨c2Snoc f.val x.val (Or.inr x.property), by
        simpa [c2Zeros_snoc, hn] using f.property⟩
  left_inv g := by
    by_cases hn : g.val.val (Fin.last n) = 0
    · simp only [hn, dite_true]
      apply Subtype.ext
      have h := c2Snoc_init g.val (Or.inl hn)
      simpa only [hn] using h
    · simp only [hn, dite_false]
      exact Subtype.ext (c2Snoc_init g.val (Or.inr (c2Last_available g.val hn)))
  right_inv g := by
    rcases g with f | ⟨f, x⟩
    · simp [c2Init, c2Snoc]
    · have hn : x.val ≠ 0 := by have := (c2Available_mem f.val x.val).mp x.property; omega
      simp only [ne_eq, c2Snoc, Fin.snoc_last, hn, ↓reduceDIte, c2Init, Sum.inr.injEq,
        Sigma.mk.injEq, Fin.snoc_castSucc, Subtype.coe_eta, true_and]
      refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
      · intro a
        simp [c2Available]
      · rfl

private theorem c2Zeros_pos {n : ℕ} (f : C2Words (n + 1)) : 0 < c2Zeros f := by
  exact Finset.card_pos.mpr ⟨0, by simp [c2Word_zero f]⟩

private theorem c2Layer_card (n k : ℕ) :
    Fintype.card (C2Layer n k) = Nat.stirlingSecond n k := by
  classical
  induction n generalizing k with
  | zero =>
      cases k with
      | zero =>
          let : Unique (C2Layer 0 0) :=
            { default := ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩, by simp [c2Zeros]⟩
              uniq := fun f => Subtype.ext (Subtype.ext (funext fun i => i.elim0)) }
          simp
      | succ k =>
          rw [Nat.stirlingSecond_zero_succ]
          apply Fintype.card_eq_zero_iff.mpr
          exact ⟨fun f => by have h := f.property; simp [c2Zeros] at h⟩
  | succ n ih =>
      cases k with
      | zero =>
          rw [Nat.stirlingSecond_succ_zero]
          apply Fintype.card_eq_zero_iff.mpr
          exact ⟨fun f => by have h := c2Zeros_pos f.val; rw [f.property] at h; omega⟩
      | succ k =>
          rw [Fintype.card_congr (c2LayerEquiv n k), Fintype.card_sum, Fintype.card_sigma]
          have hc (f : C2Layer n (k + 1)) :
              Fintype.card ↥(c2Available f.val) = k + 1 := by
            rw [Fintype.card_coe, c2Available_card, f.property]
          simp_rw [hc]
          simp [ih, Nat.stirlingSecond_succ_succ, mul_comm, add_comm]

private theorem c2Words_card (n : ℕ) :
    Nat.card (C2Words (n + 1)) =
      ∑ k ∈ Finset.Icc 1 (n + 1), Nat.stirlingSecond (n + 1) k := by
  classical
  rw [Nat.card_eq_fintype_card]
  change (Finset.univ : Finset (C2Words (n + 1))).card = _
  have h : Set.MapsTo (@c2Zeros (n + 1)) (Finset.univ : Finset (C2Words (n + 1)))
      (Finset.Icc 1 (n + 1)) := by
    intro f _
    exact Finset.mem_Icc.mpr ⟨c2Zeros_pos f, by
      simpa only [Finset.card_univ, Fintype.card_fin, c2Zeros] using
        Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) (fun i => f.val i = 0)⟩
  rw [Finset.card_eq_sum_card_fiberwise h]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Fintype.card_subtype]
  exact c2Layer_card (n + 1) k

private noncomputable def c2Series (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (Nat.stirlingSecond n k : ℚ)

private theorem c2Series_zero : c2Series 0 = 1 := by
  ext n
  cases n <;> simp [c2Series]

private theorem c2Series_step (k : ℕ) :
    c2Series (k + 1) = X * c2Series k * (1 - ((k + 1 : ℕ) : ℚ⟦X⟧) * X)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr
  rw [mul_sub, mul_one, ← mul_assoc]
  ext n
  cases n with
  | zero => simp [c2Series]
  | succ n =>
      simp only [map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_natCast,
        PowerSeries.coeff_succ_X_mul, c2Series, PowerSeries.coeff_mk]
      have h : (Nat.stirlingSecond (n + 1) (k + 1) : ℚ) =
          (k + 1) * (Nat.stirlingSecond n (k + 1) : ℚ) + Nat.stirlingSecond n k := by
        exact_mod_cast Nat.stirlingSecond_succ_succ n k
      rw [h]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

private theorem c2Series_eq (k : ℕ) :
    c2Series k = X ^ k * ∏ i ∈ Finset.Icc 1 k, (1 - (i : ℚ⟦X⟧) * X)⁻¹ := by
  induction k with
  | zero => simpa using c2Series_zero
  | succ k ih =>
      rw [c2Series_step, ih, Finset.prod_Icc_succ_top (by omega), pow_succ]
      ring

private theorem c2Term_coeff (n k : ℕ) :
    coeff n (X ^ k * ∏ i ∈ Finset.Icc 1 k, (1 - (i : ℚ⟦X⟧) * X)⁻¹) =
      (Nat.stirlingSecond n k : ℚ) := by
  rw [← c2Series_eq, c2Series, PowerSeries.coeff_mk]

@[expose] public section

/-- **Mansour–Safadi Theorem 3, class C2 (signed patterns 0̄0̄, 0̄0, 0̄1, 01).** A signed inversion
sequence of length $n$ is a word $e_1 \cdots e_n$ with $e_k \in \{0, \bar 0, 1, \bar 1, \dots,
k - 1, \overline{k - 1}\}$. It avoids a length-2 signed pattern $\tau_1\tau_2$ (one of $00$, $01$,
$10$, each letter possibly barred) when no $i < j$ have $|e_i|$, $|e_j|$ in the same order as
$|\tau_1|$, $|\tau_2|$ with $e_i$, $e_j$ barred exactly when $\tau_1$, $\tau_2$ are. Write
$\bar I_n(B)$ for the set of signed inversion sequences of length $n$ that avoid every pattern in
$B$, and $F_B(x) = \sum_{n \ge 0} |\bar I_n(B)|\,x^n$ in $\mathbb{Q}[[x]]$. Let
$B_1 = \{\bar 0\bar 0, \bar 0 0, \bar 0 1, 01\}$ and
$B_2 = \{\bar 0\bar 0, \bar 0 1, 0\bar 0, 01\}$.
For every $n \ge 0$, $|\bar I_n(B_1)| = |\bar I_n(B_2)|$, and the coefficient of $x^n$ in
$F_{B_1}(x)$ equals the coefficient of $x^n$ in
$1 + 2\sum_{k=1}^{n} x^k \prod_{i=1}^{k} (1 - ix)^{-1}$.

Since the terms with $k > n$ contribute nothing to $x^n$, this says
$F_{B_1}(x) = 1 + 2\sum_{k \ge 1} x^k / \prod_{i=1}^{k} (1 - ix)$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C2) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b0b0_b00_b01_01 :
    signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩,
          ⟨.lt, false, false⟩} ∧
    ∀ n, coeff n (signedInvAvoidGF {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, false⟩}) =
      coeff n (1 + 2 * ∑ k ∈ Finset.Icc 1 n, X ^ k * ∏ i ∈ Finset.Icc 1 k, (1 - (i : ℚ⟦X⟧) * X)⁻¹)
    := by
  constructor
  · funext n
    cases n with
    | zero => simp [signedInvAvoidCount_zero]
    | succ n =>
        simpa [c2Patterns, Finset.insert_comm] using
          (c2Count_eq true n).trans (c2Count_eq false n).symm
  · intro n
    cases n with
    | zero => simp [coeff_signedInvAvoidGF, signedInvAvoidCount_zero]
    | succ n =>
        rw [coeff_signedInvAvoidGF]
        change (signedInvAvoidCount (c2Patterns true) (n + 1) : ℚ) = _
        rw [c2Count_eq, c2Words_card]
        simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, map_add,
          PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, zero_add,
          PowerSeries.coeff_ofNat_mul, map_sum, c2Term_coeff]
        ring

end

end MetaMathlibExt
