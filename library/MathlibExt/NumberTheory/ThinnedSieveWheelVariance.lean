/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib

/-! # A finite random shift and independent thinning -/
namespace MetaMathlibExt
namespace WheelVariance
noncomputable section
open Finset
private def av {α : Type*} [Fintype α] (f : α → ℝ) :=
  (∑ x, f x) / (Fintype.card α : ℝ)

private def density (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 1 / (p : ℝ))

private def c (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 2 / (p : ℝ))

private def den (P : Finset ℕ) : ℕ :=
  ∏ p ∈ P, p

private def frac (h d : ℕ) : ℝ :=
  (h % d : ℕ) / (d : ℝ)

private def eligible (W u i : ℕ) : ℝ :=
  if (u + i).Coprime W then 1 else 0

private def size (W h u : ℕ) : ℝ :=
  ∑ i ∈ range h, eligible W u i

private lemma prodSame {P : Finset ℕ} (S : (P : Set ℕ).Pairwise Nat.Coprime) (a b : ℕ) :
    (∀ p ∈ P, a ≡ b [MOD p]) ↔ a ≡ b [MOD den P] := by
  induction P using Finset.induction_on with
  | empty => simp [den, Nat.modEq_one]
  | @insert p P N ih =>
    rw [den, prod_insert N]
    have C : p.Coprime (den P) :=
      Nat.Coprime.prod_right
        (fun i I ↦
          S (mem_insert_self ..) (mem_insert_of_mem I) (by intro E; exact N (E ▸ I)));
    change (∀ i ∈ insert p P, _) ↔ a ≡ b [MOD p * den P];
    rw [← Nat.modEq_and_modEq_iff_modEq_mul C]; simp only [forall_mem_insert];
    rw [ih (S.mono (Finset.subset_insert ..))]

private lemma crtSum (W : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hw : W = den P)
    (f : (i : ↥P) → ZMod i.val → ℝ) :
    letI _nz (p : ↥P) : NeZero p.val := ⟨(hp p p.prop).ne_zero⟩;
    av (fun u : Fin W ↦ ∏ p : ↥P, f p (u.val : ZMod p.val)) =
      ∏ p : ↥P, ((∑ x : ZMod p.val, f p x) / (p.val : ℝ)) := by
  classical
  let nz (p : ↥P) : NeZero p.val := ⟨(hp _ p.prop).ne_zero⟩;
  have WP : 0 < W := hw ▸ prod_pos (fun i I ↦ (hp i I).pos); let w0 : NeZero W := ⟨WP.ne'⟩
  have H : (∏ i : ↥P, i.val) = W := by
    rw [hw];
    exact (Finset.prod_subtype P (fun _ ↦ Iff.rfl) id).symm
  have pair : Pairwise (Function.onFun Nat.Coprime (fun i : ↥P ↦ i.val)) := fun i j H ↦
    (hp _ i.prop).coprime_iff_not_dvd.mpr
      (fun D ↦
        H (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hp _ i.prop) (hp _ j.prop)).mp D)))
  let e : Fin W ≃ ((p : ↥P) → ZMod p.val) :=
    (ZMod.finEquiv W).toEquiv.trans
      (((ZMod.ringEquivCongr H.symm).trans (ZMod.prodEquivPi _ pair)).toEquiv)
  have spec (u : Fin W) (i : ↥P) : e u i = (u.val : ZMod i.val) := by
    have E : (ZMod.finEquiv W) u = (u.val : ZMod W) := by
      cases W with
      | zero => exact Fin.elim0 u
      | succ n => apply ZMod.val_injective (n + 1); rw [ZMod.val_natCast_of_lt u.isLt]; rfl
    change
      ((ZMod.prodEquivPi _ pair) ((ZMod.ringEquivCongr H.symm) ((ZMod.finEquiv W) u))) i = _;
    rw [E, map_natCast, map_natCast]; rfl
  have T :
    (∑ u : Fin W, ∏ i : ↥P, f i (e u i)) = ∑ v : (i : ↥P) → ZMod i.val, ∏ i : ↥P, f i (v i) :=
    e.sum_comp (fun v ↦ ∏ i : ↥P, f i (v i))
  simp_rw [spec] at T; unfold av;
  rw [T, ← Fintype.prod_sum, Finset.prod_div_distrib, Fintype.card_fin, ← Nat.cast_prod, H]

private def loc (p a : ℕ) (x : ZMod p) : ℝ :=
  if x + (a : ZMod p) = 0 then 0 else 1

private lemma locSpec (p u i : ℕ) (P : p.Prime) :
    loc p i u = if (u + i).Coprime p then 1 else 0 := by
  simp only [loc, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    show (u + i).Coprime p ↔ ¬p ∣ u + i from Nat.coprime_comm.trans P.coprime_iff_not_dvd];
  split_ifs <;> simp_all

private lemma eligprod {P : Finset ℕ} (Pr : ∀ p ∈ P, Nat.Prime p) (u i : ℕ) :
    eligible (den P) u i = ∏ p : ↥P, loc p i u := by
  classical
  have S : ∀ p : ↥P, loc p.val i (u : ZMod p.val) = if (u + i).Coprime p.val then 1 else 0 :=
    fun p ↦ locSpec _ _ _ (Pr p p.prop);
  simp_rw [S]; dsimp [eligible, den]; simp only [Nat.coprime_prod_right_iff]; split_ifs with A
  · symm; apply prod_eq_one; intro p _; rw [ite_eq_left (A p p.prop)]
  · push Not at A; obtain ⟨p, M, H⟩ := A; symm;
    exact prod_eq_zero (mem_univ (⟨p, M⟩ : ↥P)) (ite_eq_right H)

private lemma locCounts {p : ℕ} [NeZero p] (_P : p.Prime) (a b : ℕ) :
    (∑ x : ZMod p, loc p a x) = p - 1 ∧
      (∑ x : ZMod p, loc p a x * loc p b x) =
        (p : ℝ) - 2 + (if a ≡ b [MOD p] then 1 else 0) := by
  classical
  let e (s : ℕ) (x : ZMod p) : ℝ := if x = -(s : ZMod p) then 1 else 0
  have L (s : ℕ) (x : ZMod p) : loc p s x = 1 - e s x := by
    dsimp [loc, e];
    simp only [add_eq_zero_iff_eq_neg]; split_ifs <;> norm_num
  have E (s : ℕ) : (∑ x : ZMod p, e s x) = 1 := by dsimp [e]; simp
  have U : (∑ x : ZMod p, e a x * e b x) = (if a ≡ b [MOD p] then 1 else 0) := by
    dsimp [e];
    simp_rw [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq'];
    simp only [mem_univ, ite_true, neg_inj]; simp only [ZMod.natCast_eq_natCast_iff]
  simp_rw [L];
  rw [sum_sub_distrib, E, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one];
  refine ⟨rfl, ?_⟩;
  simp_rw [show ∀ x : ZMod p, (1 - e a x) * (1 - e b x) = 1 - e a x - e b x + e a x * e b x by
      intro; ring];
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, E, E, U, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul];
  ring

private lemma CRT (W : ℕ) (S : Squarefree W) (a b : ℕ) :
    let P := W.primeFactors;
    av (fun u : Fin W ↦ eligible W u a) = density P ∧
      av (fun u : Fin W ↦ eligible W u a * eligible W u b) =
        ∑ T ∈ P.powerset, (if a ≡ b [MOD den T] then 1 else 0) * c (P \ T) / (den T : ℝ) := by
  classical
  intro P; have HW : W = den P := (Nat.prod_primeFactors_of_squarefree S).symm;
  have ps : ∀ p ∈ P, Nat.Prime p := fun p M ↦ Nat.prime_of_mem_primeFactors M
  have sp (P' : Finset ℕ) (H : P' ⊆ P) : (P' : Set ℕ).Pairwise Nat.Coprime := by
    intro a A b B N;
    exact
      (ps a (H A)).coprime_iff_not_dvd.mpr
        (fun d ↦ N ((Nat.prime_dvd_prime_iff_eq (ps _ (H A)) (ps _ (H B))).mp d))
  let nz (p : ↥P) : NeZero p.val := ⟨(ps p p.prop).ne_zero⟩
  have eg (i u : ℕ) : eligible W u i = ∏ p : ↥P, loc p i u := by rw [HW, eligprod ps]
  constructor
  · simp_rw [eg]; rw [crtSum W P ps HW (fun p x ↦ loc p a x)]; dsimp [density];
    rw [Finset.prod_subtype P (fun _ ↦ Iff.rfl)]; apply prod_congr rfl; intro p _;
    rw [(locCounts (ps _ p.prop) a a).1];
    field_simp [show (p.val : ℝ) ≠ 0 by exact_mod_cast (ps _ p.prop).ne_zero]
  · simp_rw [eg, ← Finset.prod_mul_distrib];
    rw [crtSum W P ps HW (fun p x ↦ loc p a x * loc p b x)]
    have E (p : ↥P) :
      ((∑ x : ZMod p.val, loc p a x * loc p b x) / (p.val : ℝ)) =
        (if a ≡ b [MOD p.val] then 1 / (p.val : ℝ) else 0) + (1 - 2 / (p.val : ℝ)) :=
      by
      rw [(locCounts (ps _ p.prop) a b).2];
      split_ifs <;>
          field_simp [show (p.val : ℝ) ≠ 0 by exact_mod_cast (ps _ p.prop).ne_zero] <;>
        ring
    simp_rw [E];
    rw [←
      Finset.prod_subtype P (fun _ ↦ Iff.rfl)
        (fun p ↦ (if a ≡ b [MOD p] then 1 / (p : ℝ) else 0) + (1 - 2 / (p : ℝ))),
      prod_add];
    apply sum_congr rfl; intro T t; have Z := prodSame (sp T (mem_powerset.mp t)) a b;
    by_cases K : a ≡ b [MOD den T]
    · rw [ite_eq_left K];
      simp_rw [Finset.prod_congr rfl (fun i hi ↦ ite_eq_left ((Z.mpr K) i hi))];
      dsimp [c, den]; rw [Finset.prod_div_distrib, prod_const_one, Nat.cast_prod]; ring
    · rw [ite_eq_right K]; have q := not_forall.mp (fun h ↦ K (Z.mp h)); obtain ⟨i, h⟩ := q;
      push Not at h; rw [prod_eq_zero h.1 (ite_eq_right h.2)]; ring

private def collisions (h d : ℕ) : ℝ :=
  ∑ a ∈ range h, ∑ b ∈ range h, if a ≡ b [MOD d] then 1 else 0

private lemma prior (h d : ℕ) (D : 0 < d) :
    (∑ a ∈ range h, if a ≡ h [MOD d] then (1 : ℝ) else 0) = (h / d : ℕ) := by
  classical
  rw [Finset.sum_boole]; norm_cast; have H : h % d + d * (h / d) = h := Nat.mod_add_div ..
  let f (k : Fin (h / d)) : ℕ := h % d + d * k.val
  have rng (k : Fin (h / d)) : f k < h := by
    dsimp [f];
    have := Nat.mul_lt_mul_of_pos_left k.isLt D; omega
  have eq (k : Fin (h / d)) : f k ≡ h [MOD d] := by dsimp [f, Nat.ModEq]; simp
  let S := (range h).filter (fun a ↦ a ≡ h [MOD d]);
  let g (k : Fin (h / d)) : ↥S := ⟨f k, mem_filter.mpr ⟨mem_range.mpr (rng k), eq k⟩⟩
  have I : Function.Injective g := by
    intro i j e; apply Fin.ext;
    have T := congrArg Subtype.val e; change h % d + d * i.val = h % d + d * j.val at T;
    exact Nat.eq_of_mul_eq_mul_left D (Nat.add_left_cancel T)
  have Q : Function.Surjective g := by
    rintro ⟨a, A⟩; obtain ⟨L, E⟩ := mem_filter.mp A; have L := mem_range.mp L;
    change a % d = h % d at E; have K := Nat.mod_add_div a d; rw [E] at K;
    have U : a / d < h / d := by by_contra! N; have := Nat.mul_le_mul_left d N; omega
    exact ⟨⟨a / d, U⟩, Subtype.ext K⟩
  have T := Fintype.card_congr (Equiv.ofBijective g ⟨I, Q⟩);
  rw [Fintype.card_fin, Fintype.card_coe] at T; exact T.symm

private lemma collVal (h d : ℕ) (D : 0 < d) :
    collisions h d = (d : ℝ) * (h / d : ℕ) ^ 2 + (h % d : ℕ) * (2 * (h / d : ℕ) + 1) := by
  induction h with
  | zero => simp [collisions]
  | succ h
    ih =>
    have E : collisions (h + 1) d = collisions h d + 2 * (h / d : ℕ) + 1 := by
      unfold collisions; rw [sum_range_succ]; simp_rw [sum_range_succ, sum_add_distrib];
      rw [prior h d D,
        show (∑ b ∈ range h, if h ≡ b [MOD d] then (1 : ℝ) else 0) = ((h / d : ℕ) : ℝ) from
          ?_]
      · rw [ite_eq_left (Nat.ModEq.refl _)]; ring
      · simp_rw [show ∀ b : ℕ, (h ≡ b [MOD d]) ↔ b ≡ h [MOD d] from fun _ ↦ Nat.ModEq.comm];
        exact prior h d D
    rw [E, ih, Nat.succ_div]; by_cases M : d ∣ h + 1
    · have a : h % d + 1 = d := by
        have L := Nat.mod_lt h D; have V : (h + 1) % d = 0 := Nat.mod_eq_zero_of_dvd M;
        rw [Nat.add_mod] at V; by_cases o : d = 1; · subst d; omega
        rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at V; by_contra ne;
        rw [Nat.mod_eq_of_lt (by omega)] at V; omega
      rw [ite_eq_left M, Nat.mod_eq_zero_of_dvd M]; push_cast;
      have H : ((h % d : ℕ) : ℝ) + 1 = d := by exact_mod_cast a
      linear_combination (2 * (h / d : ℕ) + 1) * H
    · have a : (h + 1) % d = h % d + 1 := by
        have T := Nat.mod_add_div (h + 1) d;
        have U := Nat.mod_add_div h d; rw [Nat.succ_div, ite_eq_right M, add_zero] at T; omega
      rw [ite_eq_right M, a]; push_cast; ring

private lemma collFrac (h d : ℕ) (D : 0 < d) :
    collisions h d = (h : ℝ) ^ 2 / d + d * frac h d * (1 - frac h d) := by
  rw [collVal h d D]; dsimp [frac];
  have H : (h % d : ℕ) + (d : ℝ) * (h / d : ℕ) = h := by exact_mod_cast Nat.mod_add_div h d
  rw [← H]; field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast D.ne']; ring

private lemma denPos {W : ℕ} {T : Finset ℕ} (H : T ⊆ W.primeFactors) : 0 < den T :=
  Finset.prod_pos fun _ M ↦ (Nat.prime_of_mem_primeFactors (H M)).pos

private lemma densSq (P : Finset ℕ) (H : ∀ p ∈ P, Nat.Prime p) :
    (density P) ^ 2 = ∑ T ∈ P.powerset, c (P \ T) / (den T : ℝ) ^ 2 := by
  unfold density; rw [← Finset.prod_pow];
  have E (p : ℕ) (P : p ∈ P) :
    (1 - 1 / (p : ℝ)) ^ 2 = (1 / (p : ℝ) ^ 2) + (1 - 2 / (p : ℝ)) := by
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast (H p P).ne_zero]; ring
  rw [prod_congr rfl E, prod_add]; apply sum_congr rfl; intro T t; dsimp [c, den];
  rw [prod_div_distrib, prod_const_one, prod_pow, Nat.cast_prod]; ring

private lemma moments (W h : ℕ) (S : Squarefree W) :
    let P := W.primeFactors;
    let m : ℝ := h * density P;
    av (fun u : Fin W ↦ size W h u) = m ∧
      av (fun u : Fin W ↦ (size W h u) ^ 2) =
        m ^ 2 + ∑ T ∈ P.powerset, c (P \ T) * frac h (den T) * (1 - frac h (den T)) := by
  classical
  intro P m;
  have avSum {ι : Type} (I : Finset ι) (f : Fin W → ι → ℝ) :
    av (fun u ↦ ∑ i ∈ I, f u i) = ∑ i ∈ I, av (fun u ↦ f u i) := by
    unfold av;
    rw [sum_comm, sum_div]
  have F (a : ℕ) : av (fun u : Fin W ↦ eligible W u a) = density P := (CRT W S a a).1
  constructor
  · change av (fun u : Fin W ↦ ∑ i ∈ range h, eligible W u i) = _;
    rw [avSum (range h) (fun u i ↦ eligible W u i)]; simp [F, m]
  · have sq (u : Fin W) :
      (size W h u) ^ 2 = ∑ a ∈ range h, ∑ b ∈ range h, eligible W u a * eligible W u b := by
      simp only [size, pow_two, sum_mul, mul_sum]; rw [sum_comm]
    simp_rw [sq];
    rw [avSum (range h) (fun u a ↦ ∑ b ∈ range h, eligible W u a * eligible W u b)];
    simp_rw [avSum (range h) (fun u b ↦ eligible W u _ * eligible W u b)];
    simp_rw [show ∀ a b : ℕ, av (fun u : Fin W ↦ eligible W u a * eligible W u b) = _ from
        fun a b ↦ (CRT W S a b).2]
    have Z :
      (∑ a ∈ range h,
          ∑ b ∈ range h,
            ∑ T ∈ P.powerset,
              (if a ≡ b [MOD den T] then (1 : ℝ) else 0) * c (P \ T) / (den T : ℝ)) =
        ∑ T ∈ P.powerset, collisions h (den T) * c (P \ T) / (den T : ℝ) :=
      by
      simp_rw [collisions, Finset.sum_mul, Finset.sum_div]; symm; rw [sum_comm];
      apply sum_congr rfl; intro a _; rw [sum_comm]
    dsimp only [m];
    rw [Z, mul_pow, densSq P (fun p H ↦ Nat.prime_of_mem_primeFactors H), Finset.mul_sum, ←
      sum_add_distrib];
    apply sum_congr rfl; intro T H; have D := denPos (W := W) (mem_powerset.mp H);
    rw [collFrac h _ D]; field_simp [show (den T : ℝ) ≠ 0 by exact_mod_cast D.ne']

private def extra (W h : ℕ) : ℝ :=
  ∑ T ∈ W.primeFactors.powerset,
    c (W.primeFactors \ T) * frac h (den T) * (1 - frac h (den T))

private lemma extraZero (W h : ℕ) (S : Squarefree W) : extra W h = 0 ↔ W ∣ h := by
  classical
  let P := W.primeFactors; have Wpos : 0 < W := Nat.pos_of_ne_zero S.ne_zero;
  have HW : den P = W := Nat.prod_primeFactors_of_squarefree S
  have D (T : Finset ℕ) (H : T ∈ P.powerset) : den T ∣ W := by
    rw [← HW];
    have q := prod_sdiff (mem_powerset.mp H) (f := fun n : ℕ ↦ n);
    change den (P \ T) * den T = den P at q; rw [← q]; exact dvd_mul_left ..
  have pos (T : Finset ℕ) (H : T ∈ P.powerset) :
    0 ≤ c (P \ T) * frac h (den T) * (1 - frac h (den T)) := by
    have d := denPos (W := W) (mem_powerset.mp H);
    have F : 0 ≤ frac h (den T) := by dsimp [frac]; positivity
    have L : frac h (den T) < 1 :=
      (div_lt_one (by exact_mod_cast d)).mpr (by exact_mod_cast Nat.mod_lt h d);
    apply mul_nonneg _ (by linarith); apply mul_nonneg _ F; apply Finset.prod_nonneg;
    intro i I; have p : 2 ≤ i := (Nat.prime_of_mem_primeFactors (mem_sdiff.mp I).1).two_le;
    have Q : 0 < (i : ℝ) := by positivity
    exact sub_nonneg.mpr ((div_le_one Q).mpr (by exact_mod_cast p))
  constructor
  · intro E;
    have Z : c (P \ P) * frac h (den P) * (1 - frac h (den P)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg pos).mp E P (mem_powerset.mpr Subset.rfl);
    rw [HW] at Z; simp [c] at Z;
    have L : frac h W < 1 :=
      (div_lt_one (by exact_mod_cast Wpos)).mpr (by exact_mod_cast Nat.mod_lt h Wpos);
    have F : frac h W = 0 := Z.resolve_right (by linarith); dsimp [frac] at F;
    have V : (h % W : ℕ) = 0 := by
      exact_mod_cast (div_eq_zero_iff.mp F).resolve_right (by exact_mod_cast Wpos.ne')
    exact Nat.dvd_of_mod_eq_zero V
  · intro V; apply Finset.sum_eq_zero; intro T H;
    have Z := Nat.mod_eq_zero_of_dvd (dvd_trans (D T H) V); simp [frac, Z]

private def retain (t : ℝ) (S T : Finset ℕ) : ℝ :=
  t ^ T.card * (1 - t) ^ (S.card - T.card)

private def ex (t : ℝ) (S : Finset ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, retain t S T * f T.card

private lemma affineEx (t : ℝ) (S : Finset ℕ) (a b c : ℝ) :
    ex t S (fun x ↦ a * x ^ 2 + b * x + c) =
      a * ((t * S.card) ^ 2 + t * (1 - t) * S.card) + b * (t * S.card) + c := by
  classical
    induction S using Finset.induction_on generalizing a b c with
  | empty => simp [ex, retain]
  | @insert i S hi ih =>
    let F (x : ℝ) := a * x ^ 2 + b * x + c
    have transEx : ex t (insert i S) F = ex t S (fun x ↦ (1 - t) * F x + t * F (x + 1)) := by
      dsimp only [ex]; rw [sum_powerset_insert hi, ← sum_add_distrib]; apply sum_congr rfl;
      intro T HT; have H := mem_powerset.mp HT; have I : i ∉ T := fun m ↦ hi (H m);
      have L := card_le_card H; dsimp [retain];
      rw [card_insert_of_notMem hi, card_insert_of_notMem I,
        show #S + 1 - #T = (#S - #T) + 1 by omega, show #S + 1 - (#T + 1) = #S - #T by omega];
      push_cast; rw [pow_succ, pow_succ]; ring
    change ex t (insert i S) F = _; rw [transEx];
    have funEq :
      (fun x : ℝ ↦ (1 - t) * F x + t * F (x + 1)) =
        (fun x ↦ a * x ^ 2 + (2 * a * t + b) * x + (a * t + b * t + c)) :=
      by funext x; dsimp [F]; ring
    rw [funEq, ih, card_insert_of_notMem hi]; push_cast; ring

private def slots (W h u : ℕ) : Finset ℕ :=
  (range h).filter (fun i ↦ (u + i).Coprime W)

private lemma slotsVal (W h u : ℕ) : ((slots W h u).card : ℝ) = size W h u :=
  (Finset.sum_boole (fun i ↦ (u + i).Coprime W) (range h)).symm

private lemma tot (W : ℕ) (S : Squarefree W) : density W.primeFactors = (W.totient : ℝ) / W := by
  have A := Nat.totient_mul_prod_primeFactors W;
  rw [Nat.prod_primeFactors_of_squarefree S] at A;
  have B : (∏ p ∈ W.primeFactors, (p - 1)) = W.totient := by
    exact
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero S.ne_zero)
        (by simpa [Nat.mul_comm] using A.symm)
  unfold density;
  have E (p : ℕ) (H : p ∈ W.primeFactors) : 1 - 1 / (p : ℝ) = ((p - 1 : ℕ) : ℝ) / p := by
    have P : 1 ≤ p := (Nat.prime_of_mem_primeFactors H).one_le; rw [Nat.cast_sub P];
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast (Nat.prime_of_mem_primeFactors H).ne_zero];
    ring
  rw [prod_congr rfl E, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, B,
    Nat.prod_primeFactors_of_squarefree S]

private lemma divisorSum (W h : ℕ) (S : Squarefree W) :
    extra W h = ∑ d ∈ W.divisors, c (W / d).primeFactors * frac h d * (1 - frac h d) := by
  classical
  let P := W.primeFactors; have H : den P = W := Nat.prod_primeFactors_of_squarefree S;
  have prodPr (T : Finset ℕ) (hT : T ⊆ P) : (den T).primeFactors = T :=
    Nat.primeFactors_prod fun _ b ↦ Nat.prime_of_mem_primeFactors (hT b)
  have mul (T : Finset ℕ) (H' : T ⊆ P) : den (P \ T) * den T = W :=
    (prod_sdiff H' (f := fun p : ℕ ↦ p)).trans H
  apply Finset.sum_bij (fun T _ ↦ den T)
  · intro T t; apply Nat.mem_divisors.mpr;
    exact ⟨⟨den (P \ T), (mul T (mem_powerset.mp t)).symm.trans (Nat.mul_comm ..)⟩, S.ne_zero⟩
  · intro T t U u eq; rw [← prodPr T (mem_powerset.mp t), ← prodPr U (mem_powerset.mp u), eq]
  · intro d dH; have D : d ∣ W := (Nat.mem_divisors.mp dH).1;
    exact
      ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono D S.ne_zero),
        Nat.prod_primeFactors_of_squarefree (S.squarefree_of_dvd D)⟩
  · intro T t; have M := mem_powerset.mp t;
    have Q := Nat.eq_div_of_mul_eq_left (denPos (W := W) M).ne' (mul T M);
    rw [← Q, prodPr _ sdiff_subset]

private lemma package (W h : ℕ) (S : Squarefree W) (t : ℝ) (T0 : 0 ≤ t) (T1 : t ≤ 1) :
    let m : ℝ := h * W.totient / W;
    let v := extra W h;
    let E (f : ℝ → ℝ) := av (fun u : Fin W ↦ ex t (slots W h u) f);
    (∀ u : Fin W, ∀ T ∈ (slots W h u).powerset, 0 ≤ retain t (slots W h u) T) ∧
      E (fun _ ↦ 1) = 1 ∧
        E id = t * m ∧
          E (fun x ↦ (x - t * m) ^ 2) = t * (1 - t) * m + t ^ 2 * v ∧
            (0 < t → (t ^ 2 * v = 0 ↔ W ∣ h)) := by
  classical
  intro m v E; have Wpos : 0 < W := Nat.pos_of_ne_zero S.ne_zero;
  have Wn : (W : ℝ) ≠ 0 := by exact_mod_cast Wpos.ne'
  have M : (h : ℝ) * density W.primeFactors = m := by rw [tot W S]; dsimp [m]; ring
  obtain ⟨A, B⟩ := moments W h S; change av (fun u : Fin W ↦ size W h u) = _ at A;
  rw [M] at A;
  change
    av (fun u : Fin W ↦ (size W h u) ^ 2) = ((h : ℝ) * density W.primeFactors) ^ 2 + v at B;
  rw [M] at B
  have L (a b c : ℝ) :
    av (fun u : Fin W ↦ a * (size W h u) ^ 2 + b * size W h u + c) =
      a * (m ^ 2 + v) + b * m + c :=
    by
    rw [← B, ← A]; unfold av;
    rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul];
    field_simp
  have Q (a b c : ℝ) :
    E (fun x ↦ a * x ^ 2 + b * x + c) =
      a * t ^ 2 * (m ^ 2 + v) + (a * t * (1 - t) + b * t) * m + c :=
    by dsimp only [E]; simp_rw [affineEx, slotsVal]; rw [← L]; congr 1; funext u; ring
  refine
    ⟨fun _ T _ ↦ mul_nonneg (pow_nonneg T0 _) (pow_nonneg (sub_nonneg.mpr T1) _), ?_, ?_, ?_,
      ?_⟩
  · simpa using Q 0 0 1
  · change E (fun x ↦ x) = _; simpa using Q 0 1 0
  · have F :
      (fun x : ℝ ↦ (x - t * m) ^ 2) = fun x ↦ 1 * x ^ 2 + (-2 * t * m) * x + (t * m) ^ 2 := by
      funext; ring
    rw [F, Q]; ring
  · intro H; rw [mul_eq_zero, or_iff_right (pow_ne_zero _ H.ne'), extraZero W h S]

end
end WheelVariance
open WheelVariance Finset

/-- **Variance of short-interval counts in a thinned sieve wheel.**

In this finite model, choose a shift uniformly modulo a squarefree natural number $W$ (which
forces $W \ge 1$; at $W = 1$ there is no presieving and the shift term vanishes).
Among $h$ consecutive positions starting at the shift, keep each position coprime to $W$
independently with probability $t\in[0,1]$. The mean count is $t h\varphi(W)/W$.
The variance is the sum of the thinning variance $t(1-t)h\varphi(W)/W$ and a shift term.
For each divisor $d$ of $W$, put $u_d=(h\bmod d)/d$. The shift term is $t^2$ times the
sum of $u_d(1-u_d)\prod_{p\mid W/d}(1-2/p)$ over those divisors, with the product over
prime factors. If $t>0$ this term vanishes exactly when $W$ divides $h$.

Source: A. Granville, [Harald Cramér and the Distribution of Prime Numbers](https://dms.umontreal.ca/~andrew/PDF/cramer.pdf#page=13),
Scandinavian Actuarial Journal (1995), pp. 23–24, discusses presieving by small primes.
The random shift, independent thinning and variance formula are derived here. -/
public theorem thinned_sieve_wheel_variance (W h : ℕ) (S : Squarefree W) (t : ℝ)
    (T0 : 0 ≤ t) (T1 : t ≤ 1) :
    let K (u : Fin W) := (range h).filter (fun i ↦ (u.val + i).Coprime W)
    let w (u : Fin W) (T : Finset ℕ) := t ^ T.card * (1 - t) ^ ((K u).card - T.card)
    let E (f : ℝ → ℝ) := (∑ u : Fin W, ∑ T ∈ (K u).powerset, w u T * f T.card) / (W : ℝ)
    let m : ℝ := h * W.totient / W
    let v :=
      ∑ d ∈ W.divisors,
        (∏ p ∈ (W / d).primeFactors, (1 - 2 / (p : ℝ))) * ((h % d : ℕ) / (d : ℝ)) *
          (1 - (h % d : ℕ) / (d : ℝ))
    (∀ u, ∀ T ∈ (K u).powerset, 0 ≤ w u T) ∧
      E (fun _ ↦ 1) = 1 ∧
        E id = t * m ∧
          E (fun x ↦ (x - t * m) ^ 2) = t * (1 - t) * m + t ^ 2 * v ∧
            (0 < t → (t ^ 2 * v = 0 ↔ W ∣ h)) :=
  by
  intro K w E m v; have F := package W h S t T0 T1; dsimp only at F;
  rw [divisorSum W h S] at F;
  simpa only [K, w, E, v, m, av, ex, retain, slots, c, frac, Fintype.card_fin] using F

end MetaMathlibExt
