/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! # The cube map at the prime above three -/

namespace MetaMathlibExt
open NumberField Ideal IsCyclotomicExtension.Rat IsCyclotomicExtension.Rat.Three
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {ζ : K} (h : IsPrimitiveRoot ζ 3)
local notation3 "O" => 𝓞 K
local notation3 "l" => (h.toInteger - 1)
private abbrev I (k : ℕ) :=
  Ideal.span {h.toInteger - 1} ^ k

private abbrev Q (k : ℕ) :=
  O ⧸ I h k

private noncomputable abbrev mk (k : ℕ) :=
  Ideal.Quotient.mk (I h k)

private noncomputable abbrev res {j k : ℕ} (H : j ≤ k) : Q h k →+* Q h j :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right H)

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma eqn (j : ℕ) (x y : O) : mk h j x = mk h j y ↔ l ^ j ∣ x - y := by
  rw [Ideal.Quotient.eq, I, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private lemma cardQ (k : ℕ) : Nat.card (Q h k) = 3 ^ k := by
  change (I h k).cardQuot = _;
  rw [← Ideal.absNorm_apply, I, map_pow, Ideal.absNorm_span_singleton,
    h.norm_toInteger_sub_one_of_prime_ne_two' (by decide)];
  rfl

private noncomputable instance finiteQ (k : ℕ) : Finite (Q h k) :=
  Nat.finite_of_card_ne_zero ((cardQ h k) ▸ by positivity)

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma surj {j k : ℕ} (H : j ≤ k) : Function.Surjective (res h H) := by
  intro x;
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; exact ⟨mk h k a, rfl⟩

private lemma ntwo : ¬l ∣ (2 : O) :=
  (two_notMem_span_zeta_sub_one' 3 h (by decide)) ∘ Ideal.mem_span_singleton.mpr

private lemma sep {k : ℕ} (H : 0 < k) : (1 : Q h k) ≠ -1 := by
  intro E; have J : mk h k 1 = mk h k (-1) := by simpa using E
  have D := (eqn h k ..).mp J; apply ntwo h;
  exact (dvd_pow_self _ H.ne').trans (by convert D using 1; norm_num)

private lemma unitM (k : ℕ) (x : O) : IsUnit (mk h (k + 1) x) ↔ ¬l ∣ x := by
  constructor
  · intro U D;
    have Z : mk h 1 x = 0 := by rw [← map_zero (mk h 1), eqn, pow_one, sub_zero]; exact D
    have non : Nontrivial (Q h 1) := nontrivial_of_ne _ _ (sep h (k := 1) (by decide));
    exact (U.map (res h (show 1 ≤ k + 1 by omega))).ne_zero Z
  · intro D; have H := isCoprime_of_not_zeta_sub_one_dvd 3 h D
    have C : IsCoprime l x :=
      H.of_isCoprime_of_dvd_left (show l ∣ 3 from h.toInteger_sub_one_dvd_prime');
    have J := (C.pow_left (m := k + 1)).map (mk h (k + 1));
    have Z : mk h (k + 1) (l ^ (k + 1)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, I, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
    rw [Z, isCoprime_zero_left] at J; exact J

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma form : ∃ u : Oˣ, (3 : O) = l ^ 2 * u.val := by
  obtain ⟨u, U⟩ := associated_zeta_sub_one_pow_prime 3 h; exact ⟨u, U.symm⟩

private lemma sign4 {x : O} (X : ¬l ∣ x) : l ^ 4 ∣ x ^ 3 - 1 ∨ l ^ 4 ∣ x ^ 3 + 1 :=
  lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd h X

private def f {S : Type*} [CommRing S] (c d t : S) :=
  c * t + c * d ^ 2 * t ^ 2 + d ^ 2 * t ^ 3

private lemma high (k : ℕ) (y : O) (H : l ^ 4 ∣ y - 1) : ∃ x : O, l ^ (k + 4) ∣ x ^ 3 - y := by
  obtain ⟨u, U⟩ := form h; obtain ⟨a, A⟩ := H
  let g := f (mk h k u.val) (mk h k l);
  have mapG (t : O) : mk h k (f u.val l t) = g (mk h k t) := by simp [f, g]
  have inj : Function.Injective g := by
    intro x y E; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x;
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← mapG, ← mapG, eqn] at E; apply (eqn ..).mpr;
    let b := u.val * (x + y) + x ^ 2 + x * y + y ^ 2
    have F : f u.val l x - f u.val l y = (x - y) * (u.val + l ^ 2 * b) := by
      dsimp [f, b];
      ring
    rw [F] at E; apply h.zeta_sub_one_prime'.pow_dvd_of_dvd_mul_right k _ E; intro D;
    have C : l ∣ u.val := by
      have := dvd_sub D (dvd_mul_of_dvd_left (dvd_pow_self l (by decide : 2 ≠ 0)) b);
      simpa using this
    exact h.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_unit C u.isUnit)
  obtain ⟨x, E⟩ := Finite.surjective_of_injective inj (mk h k a);
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [← mapG, eqn] at E; obtain ⟨b, B⟩ := E
  refine ⟨1 + l ^ 2 * t, b, ?_⟩; dsimp [f] at B; rw [show k + 4 = 4 + k by omega, pow_add];
  linear_combination l ^ 4 * B - A + (l ^ 2 * t + l ^ 4 * t ^ 2) * U

private lemma cubeImage (k : ℕ) (y : Q h (k + 1)) :
    (∃ x : (Q h (k + 1))ˣ, x.val ^ 3 = y) ↔
      let r := res h (min_le_left (k + 1) 4);
      r y = 1 ∨ r y = -1 := by
  let j := min (k + 1) 4; have small : 0 < j := by dsimp [j]; omega
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
  have pos (v : O) (V : mk h j v = 1) : ∃ x : (Q h (k + 1))ˣ, x.val ^ 3 = mk h (k + 1) v := by
    have D : l ^ j ∣ v - 1 := (eqn h j v 1).mp (by simpa using V); by_cases L : k + 1 ≤ 4
    · have J : j = k + 1 := min_eq_left L; use 1; rw [J] at V; simpa using V.symm
    · have J : j = 4 := min_eq_right (by omega); rw [J] at D;
      obtain ⟨x, X⟩ := high h (k + 1 - 4) v D; rw [show k + 1 - 4 + 4 = k + 1 by omega] at X
      have X1 : ¬l ∣ x := by
        intro P;
        have d : l ∣ x ^ 3 - v := (dvd_pow_self _ (by omega : k + 1 ≠ 0)).trans X;
        have a := dvd_sub (dvd_pow P (by decide : 3 ≠ 0)) d;
        have b :=
          dvd_sub (show l ∣ v by simpa using a)
            ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans D);
        exact h.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_one (by simpa using b))
      have W := (unitM h k x).mpr X1;
      exact ⟨W.unit, by rw [W.unit_spec, ← map_pow, eqn]; exact X⟩
  constructor
  · rintro ⟨u, E⟩; obtain ⟨x, X⟩ := Ideal.Quotient.mk_surjective u.val;
    have Z : ¬l ∣ x := (unitM ..).mp (X ▸ u.isUnit); rw [← X, ← map_pow, eqn] at E
    have liftD : l ^ j ∣ x ^ 3 - v := (pow_dvd_pow _ (min_le_left ..)).trans E
    rcases sign4 h Z with S | S
    · left; change mk h j v = 1; rw [← map_one (mk h j), eqn];
      have D := dvd_sub ((pow_dvd_pow _ (min_le_right (k + 1) 4)).trans S) liftD;
      convert D using 1; ring
    · right; change mk h j v = -1; rw [← map_one (mk h j), ← map_neg, eqn];
      have D := dvd_sub ((pow_dvd_pow _ (min_le_right (k + 1) 4)).trans S) liftD;
      convert D using 1; ring
  · intro H; change mk h j v = 1 ∨ mk h j v = -1 at H; rcases H with P | N
    · exact pos v P
    · obtain ⟨u, U⟩ := pos (-v) (by rw [map_neg, N, neg_neg]);
      exact ⟨-u, by rw [Units.val_neg, Odd.neg_pow (by decide : Odd 3), U, map_neg, neg_neg]⟩

private lemma fiber (j k : ℕ) (H : j ≤ k) (y : Q h j) :
    {x : Q h k | res h H x = y}.ncard = 3 ^ (k - j) := by
  let f := (res h H).toAddMonoidHom; obtain ⟨a, A⟩ := surj h H y;
  have X := AddSubgroup.card_ker_mul_card_of_surjective (f := f) (surj h H);
  rw [cardQ, cardQ] at X
  have T : Nat.card f.ker = 3 ^ (k - j) := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (3 : ℕ) ^ j);
    rw [X, ← pow_add, Nat.sub_add_cancel H]
  rw [← Nat.card_coe_set_eq, ← A]; exact (Nat.card_congr (f.fiberEquivKer a)).trans T

private lemma signCard (j k : ℕ) (H : j ≤ k) (J : j ≠ 0) :
    {x : Q h k | res h H x = 1 ∨ res h H x = -1}.ncard = 2 * 3 ^ (k - j) := by
  let s := {x : Q h k | res h H x = 1}; let t := {x : Q h k | res h H x = -1};
  change (s ∪ t).ncard = _;
  rw [Set.ncard_union_eq (s := s) (t := t)
      (Set.disjoint_left.mpr
        (fun x X Y ↦
          sep h (Nat.pos_of_ne_zero J) ((show res h H x = 1 from X).symm.trans Y))),
    fiber, fiber];
  omega

private lemma unitSigns (k : ℕ) (x : Q h (k + 1)) :
    IsUnit x ↔
      let r := res h (Nat.le_add_left 1 k);
      r x = 1 ∨ r x = -1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [unitM];
  change _ ↔ mk h 1 a = 1 ∨ mk h 1 a = -1;
  have zero : mk h 1 a = 0 ↔ l ∣ a := by rw [← map_zero (mk h 1), eqn, pow_one, sub_zero]
  have n : Nontrivial (Q h 1) := nontrivial_of_ne _ _ (sep h (k := 1) (by decide));
  constructor
  · intro D; rcases lambda_dvd_or_dvd_sub_one_or_dvd_add_one h a with V | V | V
    · exact (D V).elim
    · left; rw [← map_one (mk h 1), eqn, pow_one]; exact V
    · right; rw [← map_one (mk h 1), ← map_neg, eqn, pow_one, sub_neg_eq_add]; exact V
  · rintro (V | V) D <;> rw [zero.mpr D] at V <;> simp at V

private lemma unitCard (k : ℕ) : Nat.card (Q h (k + 1))ˣ = 2 * 3 ^ k := by
  let e : (Q h (k + 1))ˣ ≃ { x : Q h (k + 1) // IsUnit x } :=
    ⟨fun u ↦ ⟨u.val, u.isUnit⟩, fun u ↦ u.prop.unit, fun u ↦ Units.ext u.isUnit.unit_spec,
      fun u ↦ Subtype.ext u.prop.unit_spec⟩
  rw [Nat.card_congr e];
  have E :
    {x : Q h (k + 1) | IsUnit x} =
      {x | res h (Nat.le_add_left 1 k) x = 1 ∨ res h (Nat.le_add_left 1 k) x = -1} :=
    Set.ext fun x ↦ unitSigns h k x
  change Set.ncard {x : Q h (k + 1) | IsUnit x} = _;
  rw [E, signCard h 1 (k + 1) _ (by decide), Nat.add_sub_cancel]

private lemma cubeFiber (k : ℕ) (v : (Q h (k + 1))ˣ) :
    {x : (Q h (k + 1))ˣ | x ^ 3 = v ^ 3}.ncard = 3 ^ (min k 3) := by
  classical
  let f := powMonoidHom (α := (Q h (k + 1))ˣ) 3; let r := res h (min_le_left (k + 1) 4);
  let S := {y : Q h (k + 1) | r y = 1 ∨ r y = -1}
  let e : f.range ≃ S :=
    Equiv.ofBijective
      (fun u ↦
        ⟨u.val.val,
          (cubeImage h k _).mp (by obtain ⟨x, X⟩ := u.prop; exact ⟨x, congrArg Units.val X⟩)⟩)
      (by
        constructor
        · intro u v E; exact Subtype.ext (Units.ext (congrArg Subtype.val E))
        · intro y; obtain ⟨x, X⟩ := (cubeImage h k _).mpr y.prop;
          exact ⟨⟨f x, x, rfl⟩, Subtype.ext X⟩)
  have C := Subgroup.card_ker_mul_card_range f; rw [unitCard, Nat.card_congr e] at C;
  change Nat.card f.ker * S.ncard = _ at C;
  rw [show S.ncard = 2 * 3 ^ ((k + 1) - min (k + 1) 4) from
      signCard h _ _ (min_le_left _ _) (by omega)] at C
  have V : Nat.card f.ker = 3 ^ min k 3 := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 * 3 ^ (k + 1 - min (k + 1) 4));
    rw [C, ← mul_left_comm, ← pow_add]; congr 2; omega
  rw [← Nat.card_coe_set_eq]; exact (Nat.card_congr (f.fiberEquivKer v)).trans V

private lemma signDefect (x y z : O) (X : ¬l ∣ x) (Y : ¬l ∣ y) (Z : ¬l ∣ z) :
    let D := x ^ 3 + y ^ 3 - z ^ 3
    (l ∣ D ↔ mk h 1 x = mk h 1 y ∧ mk h 1 z = -mk h 1 x) ∧ (l ∣ D → l ^ 2 ∣ D) ∧ ¬l ^ 3 ∣ D := by
  let A (x : O) (q : ℤ) := l ∣ x - q ∧ l ^ 4 ∣ x ^ 3 - q
  have signs (a : O) (H : ¬l ∣ a) : A a 1 ∨ A a (-1) := by
    rcases lambda_dvd_or_dvd_sub_one_or_dvd_add_one h a with T | T | T
    · exact (H T).elim
    · left;
      exact
        ⟨by simpa using T, by simpa using lambda_pow_four_dvd_cube_sub_one_of_dvd_sub_one h T⟩
    · right;
      exact
        ⟨by simpa using T, by simpa using lambda_pow_four_dvd_cube_add_one_of_dvd_add_one h T⟩
  have tr (a b c : ℤ) (Ax : A x a) (Ay : A y b) (Az : A z c) :
    ∀ k : ℕ, k ≤ 4 → (l ^ k ∣ x ^ 3 + y ^ 3 - z ^ 3 ↔ l ^ k ∣ (a + b - c : ℤ)) := by
    intro k K; have S := dvd_sub (dvd_add Ax.2 Ay.2) Az.2;
    have T : l ^ k ∣ (x ^ 3 + y ^ 3 - z ^ 3) - (↑(a + b - c : ℤ) : O) :=
      (pow_dvd_pow l K).trans (by push_cast; convert S using 1; ring);
    exact dvd_iff_dvd_of_dvd_sub T
  have M (a : O) (j : ℤ) (J : A a j) : mk h 1 a = (j : Q h 1) := by
    rw [← map_intCast (mk h 1), eqn, pow_one]; exact J.1
  have nz : Nontrivial (Q h 1) := nontrivial_of_ne _ _ (sep h (k := 1) (by decide));
  have N1 : ¬l ∣ (1 : O) := fun H ↦ h.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_one H)
  obtain ⟨u, U⟩ := form h; have D2 : l ^ 2 ∣ (3 : O) := ⟨_, U⟩;
  have D1 := (dvd_pow_self l (by decide : 2 ≠ 0)).trans D2;
  have N3 : ¬l ^ 3 ∣ (3 : O) := by
    rw [U, pow_succ l 2, mul_dvd_mul_iff_left (pow_ne_zero _ h.zeta_sub_one_prime'.ne_zero)];
    exact fun W ↦ h.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_unit W u.isUnit)
  have N31 : ¬l ^ 3 ∣ (1 : O) := fun W ↦ N1 ((dvd_pow_self l (by decide : 3 ≠ 0)).trans W)
  dsimp only;
  rcases signs x X with X | X <;> rcases signs y Y with Y | Y <;>
                rcases signs z Z with Z | Z <;>
              have U1 := tr _ _ _ X Y Z 1 (by decide) <;>
            have U2 := tr _ _ _ X Y Z 2 (by decide) <;>
          have U3 := tr _ _ _ X Y Z 3 (by decide) <;>
        norm_num only [Int.reduceAdd, Int.reduceSub, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, pow_one, dvd_neg] at U1 U2 U3 <;>
      rw [M _ _ X, M _ _ Y, M _ _ Z] <;>
    simp_all [sep h (k := 1) (by decide), (sep h (k := 1) (by decide)).symm]

private lemma triples (k : ℕ) :
    {w : Q h (k + 1) × Q h (k + 1) × Q h (k + 1) |
          IsUnit w.1 ∧ IsUnit w.2.1 ∧ IsUnit w.2.2 ∧ w.1 ^ 3 + w.2.1 ^ 3 = w.2.2 ^ 3}.ncard =
      if k = 0 then 2 else if k = 1 then 54 else 0 := by
  let r := res h (show 1 ≤ k + 1 by omega); let A := {x : Q h (k + 1) | r x = 1};
  let B := {x : Q h (k + 1) | r x = -1}; let S := A ×ˢ A ×ˢ B; let T := B ×ˢ B ×ˢ A
  let ok (w : Q h (k + 1) × Q h (k + 1) × Q h (k + 1)) :=
    IsUnit w.1 ∧ IsUnit w.2.1 ∧ IsUnit w.2.2 ∧ w.1 ^ 3 + w.2.1 ^ 3 = w.2.2 ^ 3
  have criterion (w : Q h (k + 1) × Q h (k + 1) × Q h (k + 1)) :
    ok w ↔ k ≤ 1 ∧ (w ∈ S ∨ w ∈ T) := by
    rcases w with ⟨x, y, z⟩; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x;
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y;
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    have Z :
      mk h (k + 1) x ^ 3 + mk h (k + 1) y ^ 3 = mk h (k + 1) z ^ 3 ↔
        l ^ (k + 1) ∣ x ^ 3 + y ^ 3 - z ^ 3 :=
      by rw [← map_pow, ← map_pow, ← map_pow, ← map_add, eqn]
    change
      IsUnit (mk h (k + 1) x) ∧ IsUnit (mk h (k + 1) y) ∧ IsUnit (mk h (k + 1) z) ∧ _ ↔
        k ≤ 1 ∧ _
    rw [Z]; constructor
    · rintro ⟨X, Y, Z, D⟩;
      obtain ⟨V, -, N⟩ :=
        signDefect h x y z ((unitM ..).mp X) ((unitM ..).mp Y) ((unitM ..).mp Z);
      have q := V.mp ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans D);
      refine ⟨by by_contra! K; exact N ((pow_dvd_pow _ (by omega)).trans D), ?_⟩
      rcases (unitSigns ..).mp X with C | C
      · left; change mk h 1 x = 1 ∧ mk h 1 y = 1 ∧ mk h 1 z = -1;
        exact ⟨C, q.1.symm.trans C, q.2.trans (congrArg Neg.neg C)⟩
      · right; change mk h 1 x = -1 ∧ mk h 1 y = -1 ∧ mk h 1 z = 1;
        exact ⟨C, q.1.symm.trans C, by rw [q.2, show mk h 1 x = -1 from C, neg_neg]⟩
    · rintro ⟨K, G⟩;
      change
        (mk h 1 x = 1 ∧ mk h 1 y = 1 ∧ mk h 1 z = -1) ∨
          (mk h 1 x = -1 ∧ mk h 1 y = -1 ∧ mk h 1 z = 1) at G
      have U (a : O) (H : mk h 1 a = 1 ∨ mk h 1 a = -1) : IsUnit (mk h (k + 1) a) :=
        (unitSigns ..).mpr H
      rcases G with ⟨cx, cy, cz⟩ | ⟨cx, cy, cz⟩
      all_goals
        have X := U x (by simp [cx]); have Y := U y (by simp [cy]);
        have W := U z (by simp [cz]); refine ⟨X, Y, W, ?_⟩;
        obtain ⟨D, L, -⟩ :=
          signDefect h x y z ((unitM ..).mp X) ((unitM ..).mp Y) ((unitM ..).mp W);
        exact (pow_dvd_pow _ (by omega : k + 1 ≤ 2)).trans (L (D.mpr (by simp [cx, cy, cz])))
  by_cases H : k ≤ 1
  · have E : {w | ok w} = S ∪ T := Set.ext fun w ↦ by simpa [H] using criterion w
    have D : Disjoint S T :=
      Set.disjoint_left.mpr
        (fun w X Y ↦ sep h (k := 1) (by decide) ((show r w.1 = 1 from X.1).symm.trans Y.1))
    have C (u : Q h 1) : {x : Q h (k + 1) | r x = u}.ncard = 3 ^ k := by
      simpa using fiber h 1 (k + 1) (by omega) u
    change Set.ncard {w | ok w} = _; rw [E, Set.ncard_union_eq D]; dsimp only [S, T];
    rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_prod, Set.ncard_prod,
      show A.ncard = _ from C 1, show B.ncard = _ from C (-1)];
    interval_cases k <;> decide
  · have E : {w | ok w} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun w U ↦ H ((criterion w).mp U).1);
    change Set.ncard {w | ok w} = _; rw [E, Set.ncard_empty]; split_ifs <;> omega

/-- **Cube fibers of the units in the residue rings of the Eisenstein integers.**

Write $\lambda=\zeta_3-1$. Modulo $\lambda^n$, for $n\ge1$, the cubes of units are exactly
the classes congruent to $1$ or $-1$ at precision $\min(n,4)$. Each nonempty fiber has
$3^{\min(n-1,3)}$ elements. The numbers of ordered unit triples satisfying $x^3+y^3=z^3$
at precisions one, two and three are $2,54,0$; there are none at higher precision.

Source: Keith Conrad, [Fermat's Last Theorem for Regular Primes](https://kconrad.math.uconn.edu/blurbs/gradnumthy/fltreg.pdf#page=7),
Exercise 1 poses a local obstruction problem. The sharp precision and all counts are derived here.
-/
public theorem eisenstein_unit_cube_fibers (k : ℕ) :
    let P := Ideal.span {h.toInteger - 1};
    let A := 𝓞 K ⧸ P ^ (k + 1)
    let r := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := P) (min_le_left (k + 1) 4))
    (∀ y : A, (∃ x : Aˣ, x.val ^ 3 = y) ↔ r y = 1 ∨ r y = -1) ∧
      (∀ v : Aˣ, {x : Aˣ | x ^ 3 = v ^ 3}.ncard = 3 ^ (min k 3)) ∧
        {w : A × A × A |
              IsUnit w.1 ∧
                IsUnit w.2.1 ∧ IsUnit w.2.2 ∧ w.1 ^ 3 + w.2.1 ^ 3 = w.2.2 ^ 3}.ncard =
          if k = 0 then 2 else if k = 1 then 54 else 0 :=
  ⟨cubeImage h k, cubeFiber h k, triples h k⟩

/-- **The first nonzero digit of the cubic Fermat defect.**

Write $\lambda=\zeta_3-1$ and let $v_\lambda$ be the valuation with $v_\lambda(\lambda)=1$. For
three Eisenstein integers prime to $\lambda$, the valuation $v_\lambda(x^3+y^3-z^3)$ is exactly
two if the residues of $x$ and $y$ modulo $\lambda$ agree and are opposite to that of $z$. In
every other case it is zero.
-/
public theorem eisenstein_fermat_defect (x y z : 𝓞 K) (X : ¬h.toInteger - 1 ∣ x)
    (Y : ¬h.toInteger - 1 ∣ y) (Z : ¬h.toInteger - 1 ∣ z) :
    let uniformizer := h.toInteger - 1;
    let π := Ideal.Quotient.mk (Ideal.span { uniformizer } ^ 1);
    let d := x ^ 3 + y ^ 3 - z ^ 3
    (uniformizer ∣ d ↔ π x = π y ∧ π z = -π x) ∧
      (uniformizer ∣ d → uniformizer ^ 2 ∣ d) ∧ ¬uniformizer ^ 3 ∣ d :=
  by exact signDefect h x y z X Y Z

end MetaMathlibExt
