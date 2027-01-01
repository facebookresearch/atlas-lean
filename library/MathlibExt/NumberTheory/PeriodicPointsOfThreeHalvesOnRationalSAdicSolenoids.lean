/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib

/-! # Periodic points on rational local quotients -/
namespace MetaMathlibExt
namespace RationalSolenoid
noncomputable section
private def den (d : ℕ) : Subring ℚ
    where
  carrier := {q | ∃ k : ℕ, ∃ a : ℤ, q * d ^ k = a}
  one_mem' := ⟨0, 1, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro x y ⟨k, a, A⟩ ⟨l, b, B⟩;
    exact ⟨k + l, a * b, by push_cast; rw [pow_add, ← A, ← B]; ring⟩
  neg_mem' := by rintro x ⟨k, a, A⟩; exact ⟨k, -a, by push_cast; rw [← A]; ring⟩
  add_mem' := by
    rintro x y ⟨k, a, A⟩ ⟨l, b, B⟩;
    exact
      ⟨k + l, a * (d : ℤ) ^ l + b * (d : ℤ) ^ k, by push_cast; rw [pow_add, ← A, ← B]; ring⟩

private abbrev Lat (d : ℕ) (A : Type*) [CommRing A] [Algebra ℚ A] : AddSubgroup A :=
  (den d).toAddSubgroup.map (algebraMap ℚ A).toAddMonoidHom

private variable {A : Type*} [CommRing A] [Algebra ℚ A] [Nontrivial A]

private def act (d : ℕ) (q : ℚ) (Q : q ∈ den d) : A ⧸ Lat d A →+ A ⧸ Lat d A :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft (algebraMap ℚ A q))
    (by
      rintro x ⟨t, T, rfl⟩;
      exact ⟨q * t, (den d).mul_mem Q T, map_mul (algebraMap ℚ A) q t⟩)

private lemma diag (d : ℕ) (q : ℚ) : (algebraMap ℚ A q) ∈ Lat d A ↔ q ∈ den d := by
  constructor
  · rintro ⟨w, W, E⟩; exact (FaithfulSMul.algebraMap_injective ℚ A E) ▸ W
  · intro h; exact ⟨q, h, rfl⟩

private lemma invMem {d a : ℕ} (D : d ≠ 0) (H : a ∣ d) : ((a : ℚ)⁻¹) ∈ den d := by
  have N : (a : ℚ) ≠ 0 := by exact_mod_cast (ne_zero_of_dvd_ne_zero D H)
  obtain ⟨k, K⟩ := H; refine ⟨1, k, ?_⟩;
  rw [K, Nat.cast_mul, pow_one, ← mul_assoc, inv_mul_cancel₀ N, one_mul]; simp

private lemma termMem {d : ℕ} (D : d ≠ 0) (k : ℕ) (q : ℚ) :
    q * (d : ℚ) ^ k ∈ den d ↔ q ∈ den d := by
  constructor
  · intro H; have I := (den d).mul_mem H ((den d).pow_mem (invMem D (dvd_refl d)) k);
    simpa [inv_pow, mul_assoc, pow_ne_zero _ (by exact_mod_cast D : (d : ℚ) ≠ 0)] using I
  · intro H;
    exact (den d).mul_mem H ((den d).pow_mem (show (d : ℚ) ∈ den d from ⟨0, d, by simp⟩) _)

private lemma rationalMem {d m : ℕ} (_D : d ≠ 0) (M : m ≠ 0) (G : m.Coprime d) (i : ℤ) :
    (i : ℚ) / m ∈ den d ↔ (m : ℤ) ∣ i := by
  constructor
  · rintro ⟨k, a, E⟩; have B : (m : ℚ) ≠ 0 := by exact_mod_cast M
    field_simp [B] at E;
    have I : (m : ℤ) ∣ (d : ℤ) ^ k * i := by
      use a;
      exact_mod_cast (by linear_combination E : (d : ℚ) ^ k * i = m * a)
    exact ((G.pow_right k).isCoprime).dvd_of_dvd_mul_left (by simpa using I)
  · rintro ⟨a, rfl⟩; have Z : (m : ℚ) ≠ 0 := by exact_mod_cast M
    refine ⟨0, a, ?_⟩; push_cast; field_simp

private lemma normal {m d : ℕ} (_D : d ≠ 0) (G : m.Coprime d) (M : m ≠ 0) (q : ℚ)
    (Q : q * (m : ℚ) ∈ den d) : ∃ i : ℤ, q - i / m ∈ den d := by
  obtain ⟨k, a, H⟩ := Q; obtain ⟨u, v, E⟩ := (G.pow_right k).isCoprime; use a * v;
  refine ⟨k, a * u, ?_⟩; have Z : (m : ℚ) ≠ 0 := by exact_mod_cast M
  have E' : (u : ℚ) * m + v * (d : ℚ) ^ k = 1 := by exact_mod_cast E
  push_cast; field_simp [Z]; linear_combination H - (a : ℚ) * E'

private def stab (d m : ℕ) : AddSubgroup (A ⧸ Lat d A) :=
  (m • AddMonoidHom.id _ : (A ⧸ Lat d A) →+ A ⧸ Lat d A).ker

omit [Nontrivial A] in
private lemma mkStab {d m : ℕ} (x : A) :
    (QuotientAddGroup.mk x : A ⧸ Lat d A) ∈ stab d m ↔ (m : A) * x ∈ Lat d A := by
  change m • ((QuotientAddGroup.mk' (Lat d A)) x) = 0 ↔ _;
  rw [← map_nsmul (QuotientAddGroup.mk' (Lat d A))];
  change (QuotientAddGroup.mk (m • x) : A ⧸ Lat d A) = 0 ↔ _;
  rw [QuotientAddGroup.eq_zero_iff, nsmul_eq_mul]

private def liftInt (d m : ℕ) (M : m ≠ 0) : ℤ →+ stab (A := A) d m
    where
  toFun
    i :=
    ⟨QuotientAddGroup.mk (algebraMap ℚ A (i / m)),
      (mkStab _).mpr
        (by
          have Z : (m : ℚ) ≠ 0 := by exact_mod_cast M
          rw [← map_natCast (algebraMap ℚ A) m, ← map_mul, diag]; refine ⟨0, i, ?_⟩;
          field_simp)⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a
    b := by
    apply Subtype.ext;
    change QuotientAddGroup.mk (algebraMap ℚ A (((a + b : ℤ) : ℚ) / m)) = _;
    rw [Int.cast_add, add_div, map_add]; rfl

private lemma stabEquiv {d m : ℕ} (D : d ≠ 0) (M : m ≠ 0) (G : m.Coprime d) :
    Nonempty (ZMod m ≃+ stab (A := A) d m) := by
  let f := liftInt (A := A) d m M;
  have K (i : ℤ) : f i = 0 ↔ (m : ℤ) ∣ i := by
    rw [Subtype.ext_iff];
    change QuotientAddGroup.mk (algebraMap ℚ A (i / m)) = 0 ↔ _;
    rw [QuotientAddGroup.eq_zero_iff, diag, rationalMem D M G]
  let g := ZMod.lift m ⟨f, (K _).mpr (dvd_refl _)⟩;
  have gI (i : ℤ) : g (i : ZMod m) = f i := by simp [g]
  refine ⟨AddEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).mpr ?_, ?_⟩⟩
  · intro u; obtain ⟨i, rfl⟩ := ZMod.intCast_surjective u;
    rw [gI, K, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact id
  · rintro ⟨x, X⟩;
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨q, Q, E⟩ := (mkStab x).mp X; change algebraMap ℚ A q = (m : A) * x at E;
      let t := q / m; have Z : (m : ℚ) ≠ 0 := by exact_mod_cast M
      have mZ : IsUnit (m : A) := by
        rw [← map_natCast (algebraMap ℚ A) m];
        exact (isUnit_iff_ne_zero.mpr Z).map _
      have L : algebraMap ℚ A t = x := by
        apply mZ.mul_left_cancel;
        rw [← E, ← map_natCast (algebraMap ℚ A) m, ← map_mul]; congr 1; dsimp [t]; field_simp
      obtain ⟨i, I⟩ := normal D G M t (by simpa [t, Z] using Q); refine ⟨(i : ZMod m), ?_⟩;
      rw [gI]; apply Subtype.ext;
      change QuotientAddGroup.mk (algebraMap ℚ A (i / m)) = QuotientAddGroup.mk x;
      rw [← L, QuotientAddGroup.eq_iff_sub_mem, ← map_sub, diag];
      simpa using (den d).neg_mem I

private lemma denomin (d : ℕ) (D : d ≠ 0) (a k : ℕ) (B : a ∣ d ^ k) : ((a : ℚ)⁻¹) ∈ den d := by
  have Z : a ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero _ D) B; obtain ⟨b, E⟩ := B;
  refine ⟨k, b, ?_⟩; have E' : (d : ℚ) ^ k = a * b := by exact_mod_cast E
  rw [E', ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Z), one_mul]; simp

private lemma denNat (d k : ℕ) : (k : ℚ) ∈ den d :=
  ⟨0, k, by simp⟩

omit [Nontrivial A] in
private lemma latMul {d : ℕ} {q : ℚ} (Q : q ∈ den d) {x : A} (X : x ∈ Lat d A) :
    algebraMap ℚ A q * x ∈ Lat d A := by
  obtain ⟨t, T, rfl⟩ := X;
  exact ⟨_, (den d).mul_mem Q T, map_mul (algebraMap ℚ A) _ _⟩

omit [Nontrivial A] in
private lemma latIff {d : ℕ} {q : ℚ} (Z : q ≠ 0) (Q : q ∈ den d) (I : q⁻¹ ∈ den d) (x : A) :
    algebraMap ℚ A q * x ∈ Lat d A ↔ x ∈ Lat d A := by
  constructor
  · intro H; have T := latMul I H;
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ Z, map_one, one_mul] using T
  · exact latMul Q

private def auto (d : ℕ) (D : d ≠ 0) (B : 6 ∣ d) : (A ⧸ Lat d A) ≃+ (A ⧸ Lat d A) := by
  have Q : (3 / 2 : ℚ) ∈ den d :=
    (den d).mul_mem (denNat d 3) (invMem D ((by decide : 2 ∣ 6).trans B));
  have I : (2 / 3 : ℚ) ∈ den d :=
    (den d).mul_mem (denNat d 2) (invMem D ((by decide : 3 ∣ 6).trans B))
  exact
    { act d _ Q with
      invFun := act d _ I
      left_inv := by
        intro z;
        induction z using Quotient.inductionOn with
        | _ x =>
          change
            QuotientAddGroup.mk (algebraMap ℚ A (2 / 3) * (algebraMap ℚ A (3 / 2) * x)) = _;
          rw [← mul_assoc, ← map_mul, show (2 / 3 : ℚ) * (3 / 2) = 1 by norm_num, map_one,
            one_mul],
      right_inv := by
        intro z;
        induction z using Quotient.inductionOn with
        | _ x =>
          change
            QuotientAddGroup.mk (algebraMap ℚ A (3 / 2) * (algebraMap ℚ A (2 / 3) * x)) = _;
          rw [← mul_assoc, ← map_mul, show (3 / 2 : ℚ) * (2 / 3) = 1 by norm_num, map_one,
            one_mul] }

omit [Nontrivial A] in
private lemma iter (d : ℕ) (D : d ≠ 0) (B : 6 ∣ d) (n : ℕ) (x : A) :
    (auto d D B)^[n] (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (algebraMap ℚ A ((3 / 2) ^ n) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change
      QuotientAddGroup.mk (algebraMap ℚ A (3 / 2) * (algebraMap ℚ A ((3 / 2) ^ n) * x)) = _;
    rw [← mul_assoc, ← map_mul, ← pow_succ']

private def N (n : ℕ) :=
  3 ^ n - 2 ^ n

private lemma Npos {n : ℕ} (H : 0 < n) : 0 < N n :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide : 2 < 3) H.ne')

omit [Nontrivial A] in
private lemma fixIff {d m g k n : ℕ} (D : d ≠ 0) (B : 6 ∣ d) (_H : 0 < n) (Nmg : N n = m * g)
    (G : g ∣ d ^ k) (x : A ⧸ Lat d A) :
    Function.IsPeriodicPt (auto d D B) n x ↔ x ∈ stab d m := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change (auto d D B)^[n] (QuotientAddGroup.mk x) = QuotientAddGroup.mk x ↔ _;
    rw [iter, QuotientAddGroup.eq_iff_sub_mem, mkStab]; let q : ℚ := g / 2 ^ n;
    have Z : g ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero _ D) G;
    have Q : q ≠ 0 := by dsimp [q]; positivity
    have Qi : q⁻¹ ∈ den d := by
      rw [show q⁻¹ = 2 ^ n * (g : ℚ)⁻¹ by dsimp [q]; field_simp];
      exact (den d).mul_mem ((den d).pow_mem (denNat _ 2) _) (denomin d D g k G)
    have Qm : q ∈ den d := by
      dsimp [q]; rw [div_eq_mul_inv, ← inv_pow];
      exact
        (den d).mul_mem (denNat ..)
          ((den d).pow_mem (invMem D ((by decide : 2 ∣ 6).trans B)) _)
    have W : (3 / 2 : ℚ) ^ n - 1 = q * m := by
      have K : ((3 ^ n - 2 ^ n : ℕ) : ℚ) = (m : ℚ) * g := by exact_mod_cast Nmg
      rw [Nat.cast_sub (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n), Nat.cast_pow,
        Nat.cast_pow] at K
      dsimp [q]; rw [div_pow]; field_simp; linear_combination K
    have Eq : algebraMap ℚ A ((3 / 2) ^ n) * x - x = algebraMap ℚ A q * ((m : A) * x) := by
      rw [← mul_assoc, ← map_natCast (algebraMap ℚ A) m, ← map_mul, ← W, map_sub, map_one,
        sub_mul, one_mul]
    rw [Eq]; exact latIff Q Qm Qi _

private lemma splitN (d N : ℕ) (H : N ≠ 0) :
    ∃ m g k : ℕ, N = m * g ∧ m.Coprime d ∧ g ∣ d ^ k := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    by_cases C : n.Coprime d
    · exact ⟨n, 1, 0, (mul_one _).symm, C, one_dvd _⟩
    · obtain ⟨p, P, X, Y⟩ := Nat.Prime.not_coprime_iff_dvd.mp C; obtain ⟨v, V⟩ := X;
      have Q : v ≠ 0 := by rintro rfl; simp_all
      have L : v < n := by
        rw [V];
        nlinarith [Nat.mul_le_mul_right v (show 2 ≤ p from P.two_le), Nat.pos_of_ne_zero Q]
      obtain ⟨m, g, k, Nm, G, D⟩ := ih v L Q;
      refine ⟨m, g * p, k + 1, by rw [V, Nm]; ring, G, ?_⟩; rw [pow_succ];
      exact Nat.mul_dvd_mul D Y

private lemma fixE {d m g k n : ℕ} (D : d ≠ 0) (B : 6 ∣ d) (H : 0 < n) (Nm : N n = m * g)
    (C : m.Coprime d) (G : g ∣ d ^ k) :
    ∃ _e : ZMod m ≃+ stab (A := A) d m,
      (∀ x : A ⧸ Lat d A, Function.IsPeriodicPt (auto d D B) n x ↔ x ∈ stab d m) ∧
        Nat.card { x : A ⧸ Lat d A // Function.IsPeriodicPt (auto d D B) n x } = m := by
  have M : m ≠ 0 := by rintro rfl; have := Npos H; omega
  obtain ⟨e⟩ := stabEquiv (A := A) D M C; have I := fixIff (A := A) D B H Nm G;
  exact
    ⟨e, I,
      (Nat.card_congr ((Equiv.refl _).subtypeEquiv I)).trans
        ((Nat.card_congr e.toEquiv).symm.trans (Nat.card_zmod _))⟩

private abbrev fixed {X : Type*} (f : X → X) (n : ℕ) :=
  { x : X // Function.IsPeriodicPt f n x }

private abbrev exactP {X : Type*} (f : X → X) (n : ℕ) :=
  { x : X // Function.minimalPeriod f x = n }

private lemma mob {X : Type*} (f : X → X) (F : ∀ n, 0 < n → Finite (fixed f n)) (n : ℕ)
    (H : 0 < n) :
    (∑ q ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius q.1 * (Nat.card (fixed f q.2) : ℤ)) =
      Nat.card (exactP f n) := by
  classical
  apply
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun k ↦
          (Nat.card (exactP f k) : ℤ)) (g := fun k ↦ (Nat.card (fixed f k) : ℤ))).mp
      _ n H;
  intro m M;
  have inst (d : ℕ) (D : d ∈ m.divisors) : Finite (exactP f d) := by
    let I := F m M;
    apply
      Finite.of_injective
        (fun x : exactP f d ↦
          (⟨x.val,
              Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
                (by rw [x.prop]; exact (Nat.mem_divisors.mp D).1)⟩ :
            fixed f m))
        (fun x y H ↦ Subtype.ext (congrArg (fun z : fixed f m ↦ z.val) H))
  let hf (d : ↥m.divisors) : Finite (exactP f d.val) := inst d d.prop
  let e : fixed f m ≃ Σ d : ↥m.divisors, exactP f d.val :=
    ⟨fun x ↦
      ⟨⟨_,
          Nat.mem_divisors.mpr
            ⟨Function.isPeriodicPt_iff_minimalPeriod_dvd.mp x.prop, M.ne'⟩⟩,
        ⟨x.val, rfl⟩⟩,
      fun x ↦
      ⟨x.2.val,
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
          (by rw [x.2.prop]; exact (Nat.mem_divisors.mp x.1.prop).1)⟩,
      fun _ ↦ rfl, by
      rintro ⟨⟨d, D⟩, ⟨x, H⟩⟩; change Function.minimalPeriod f x = d at H;
      subst d; rfl⟩
  rw [Nat.card_congr e, Nat.card_sigma]; push_cast; exact (Finset.sum_attach ..).symm

private lemma six {X : Type*} (f : X → X) (F : ∀ n, 0 < n → Finite (fixed f n)) :
    Nat.card (exactP f 6) + Nat.card (fixed f 3) + Nat.card (fixed f 2) =
      Nat.card (fixed f 6) + Nat.card (fixed f 1) := by
  have M := mob f F 6 (by decide);
  have E : (6 : ℕ).divisorsAntidiagonal = {(1, 6), (2, 3), (3, 2), (6, 1)} := by
    decide +kernel
  rw [E] at M; have m1 : ArithmeticFunction.moebius 1 = 1 := by decide +kernel
  have m2 : ArithmeticFunction.moebius 2 = (-1) := by decide +kernel
  have m3 : ArithmeticFunction.moebius 3 = (-1) := by decide +kernel
  have m6 : ArithmeticFunction.moebius 6 = 1 := by decide +kernel
  simp [m1, m2, m3, m6] at M; omega

private lemma finiteFix {d : ℕ} (D : d ≠ 0) (B : 6 ∣ d) (n : ℕ) (H : 0 < n) :
    Finite (fixed (auto (A := A) d D B) n) := by
  obtain ⟨m, g, k, E, C, G⟩ := splitN d _ (Npos H).ne';
  obtain ⟨_, _, F⟩ := fixE (A := A) D B H E C G; apply (Nat.card_pos_iff.mp _).2; rw [F];
  by_contra! Z; have := Npos H; simp_all

private lemma cardFix {d n : ℕ} (D : d ≠ 0) (B : 6 ∣ d) (Nn : 0 < n) {m g k : ℕ}
    (E : N n = m * g) (C : m.Coprime d) (G : g ∣ d ^ k) :
    Nat.card (fixed (auto (A := A) d D B) n) = m := by
  obtain ⟨_, _, H⟩ := fixE (A := A) D B Nn E C G; exact H

private lemma c6 (n : ℕ) (H : 0 < n) : (N n).Coprime 6 := by
  have C2 : ¬2 ∣ N n := by
    intro W; have B : 2 ∣ 2 ^ n := dvd_pow_self _ H.ne';
    have T := dvd_add W B;
    rw [N, Nat.sub_add_cancel (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)] at T;
    exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow T)
  have C3 : ¬3 ∣ N n := by
    intro W; have T : 3 ∣ 3 ^ n := dvd_pow_self _ H.ne';
    have L := Nat.dvd_sub T W;
    rw [N, Nat.sub_sub_self (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)] at L;
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow L)
  exact
    Nat.Coprime.mul_right ((Nat.prime_two.coprime_iff_not_dvd.mpr C2).symm)
      ((Nat.prime_three.coprime_iff_not_dvd.mpr C3).symm)

private lemma v5 (n : ℕ) (H : 0 < n) :
    multiplicity 5 (N n) = if Even n then 1 + multiplicity 5 n else 0 := by
  let fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩; split_ifs with E
  · obtain ⟨k, K⟩ := E; have K' : n = 2 * k := by omega
    have K0 : k ≠ 0 := by omega
    have Q :=
      Nat.multiplicity_pow_sub_pow (p := 5) (x := 9) (y := 4) (by decide) (by decide)
        (by decide) (by decide) K0
    rw [N, K', pow_mul, pow_mul, Nat.multiplicity_mul (by decide : 2 ≠ 0) K0];
    change multiplicity 5 (9 ^ k - 4 ^ k) = 1 + (multiplicity 5 2 + multiplicity 5 k);
    rw [show multiplicity 5 2 = 0 from multiplicity_eq_zero_of_not_dvd (by decide), zero_add];
    simpa [Nat.Prime.multiplicity_self] using Q
  · apply multiplicity_eq_zero_of_not_dvd; intro W; have O := Nat.not_even_iff_odd.mp E;
    have Z : (N n : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr W;
    rw [N, Nat.cast_sub (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n), Nat.cast_pow,
      Nat.cast_pow] at Z;
    change (3 : ZMod 5) ^ n - 2 ^ n = 0 at Z;
    rw [show (3 : ZMod 5) = -2 by decide, O.neg_pow] at Z;
    have U : ((2 : ZMod 5)) ^ n ≠ 0 := pow_ne_zero _ (by decide); apply U;
    have S : (2 : ZMod 5) * 2 ^ n = 0 := by linear_combination -Z
    exact (mul_eq_zero.mp S).resolve_left (by decide)

private lemma card6 (n : ℕ) (H : 0 < n) :
    Nat.card (fixed (auto (A := A) 6 (by decide) (by decide)) n) = N n :=
  cardFix _ _ H (m := N n) (g := 1) (k := 0) (by simp) (c6 n H) (by simp)

private lemma card30 (n : ℕ) (H : 0 < n) :
    Nat.card (fixed (auto (A := A) 30 (by decide) (by decide)) n) =
      N n / 5 ^ (if Even n then 1 + multiplicity 5 n else 0) := by
  let fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩; let l := multiplicity 5 (N n);
  have D : 5 ^ l ∣ N n := pow_multiplicity_dvd ..; let m := N n / 5 ^ l;
  have K : m * 5 ^ l = N n := Nat.div_mul_cancel D;
  have C : ¬5 ∣ m := by
    intro W;
    have T : 5 ^ (l + 1) ∣ N n := by
      rw [← K, pow_succ, mul_comm m];
      exact Nat.mul_dvd_mul_left _ W
    exact (pow_succ_multiplicity_not_dvd (Npos H).ne') T
  rw [← v5 n H]; apply cardFix _ _ H (g := 5 ^ l) (k := l) K.symm;
  · exact
      (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd D) (c6 n H)).mul_right
        (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5) |>.mpr C).symm
  exact pow_dvd_pow_of_dvd (by decide : 5 ∣ 30) _

private lemma concrete :
    Nat.card (exactP (auto (A := A) 6 (by decide) (by decide)) 6) = 6 * 107 ∧
      Nat.card (exactP (auto (A := A) 30 (by decide) (by decide)) 6) = 6 * 19 :=
  by
  have X := six _ (finiteFix (A := A) (by decide : 6 ≠ 0) (by decide));
  have Y := six _ (finiteFix (A := A) (by decide : 30 ≠ 0) (by decide));
  simp only [card6 1 (by decide), card6 2 (by decide), card6 3 (by decide),
    card6 6 (by decide)] at X;
  simp only [card30 1 (by decide), card30 2 (by decide), card30 3 (by decide),
    card30 6 (by decide)] at Y;
  have v1 : multiplicity 5 1 = 0 := multiplicity_eq_zero_of_not_dvd (by decide);
  have v2 : multiplicity 5 2 = 0 := multiplicity_eq_zero_of_not_dvd (by decide);
  have v6 : multiplicity 5 6 = 0 := multiplicity_eq_zero_of_not_dvd (by decide);
  norm_num [N, v1, v2, v6] at X Y ⊢; omega

private def full (q : ℚ) :
    A ⧸ (algebraMap ℚ A).range.toAddSubgroup →+ A ⧸ (algebraMap ℚ A).range.toAddSubgroup :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft (algebraMap ℚ A q))
    (by rintro _ ⟨t, rfl⟩; exact ⟨q * t, map_mul (algebraMap ℚ A) _ _⟩)

omit [Nontrivial A] in
private lemma fullIter (n : ℕ) (x : A) :
    (full (3 / 2))^[n] (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (algebraMap ℚ A ((3 / 2) ^ n) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change
      QuotientAddGroup.mk (algebraMap ℚ A (3 / 2) * (algebraMap ℚ A ((3 / 2) ^ n) * x)) = _;
    rw [← mul_assoc, ← map_mul, ← pow_succ']

omit [Nontrivial A] in
private lemma fullFixed (n : ℕ) (N : 0 < n) (x : A ⧸ (algebraMap ℚ A).range.toAddSubgroup) :
    Function.IsPeriodicPt (full (3 / 2)) n x → x = 0 := by
  induction x using Quotient.inductionOn with
  | _ x =>
    intro H; change (full (3 / 2))^[n] (QuotientAddGroup.mk x) = QuotientAddGroup.mk x at H;
    rw [fullIter, QuotientAddGroup.eq_iff_sub_mem] at H; obtain ⟨r, E⟩ := H;
    let c : ℚ := (3 / 2) ^ n - 1;
    have C : c ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by norm_num : 1 < (3 / 2 : ℚ)) N.ne'));
    have R : algebraMap ℚ A r = algebraMap ℚ A c * x := by
      change algebraMap ℚ A r = algebraMap ℚ A ((3 / 2) ^ n) * x - x at E;
      rw [show algebraMap ℚ A c = algebraMap ℚ A ((3 / 2) ^ n) - 1 by
          dsimp [c];
          rw [map_sub, map_one],
        sub_mul, one_mul];
      exact E
    apply (QuotientAddGroup.eq_zero_iff x).mpr; use c⁻¹ * r;
    rw [map_mul, R, ← mul_assoc, ← map_mul, inv_mul_cancel₀ C, map_one, one_mul]

end
end RationalSolenoid
open RationalSolenoid

/-- **Periodic points of three halves on rational local quotients.**

For a finite set of rational primes containing two and three, take the product of
the real field and the corresponding local fields, modulo the diagonal rationals whose
denominators are supported there. Multiplication by three halves is an automorphism.
For every $n>0$, the points fixed by its $n$th iterate form a cyclic group whose order
is the part of $3^n-2^n$ prime to the allowed denominators. They are represented by diagonal
fractions with this order as denominator. Möbius inversion counts the points of exact period.
For the primes two and three there are 107 cycles of length six; including five leaves 19.
On the full additive adele group modulo the diagonal rational field no nonzero periodic
point survives.

Source: Brian Conrad, [A lattice in the adele ring](https://math.stanford.edu/~conrad/248APage/handouts/adelelattice.pdf),
Stanford Math 248A, §§1–2, gives the projected local quotient. The period and cycle counts
are derived here. The additive argument also works in any nontrivial rational algebra. -/
public theorem periodic_points_of_three_halves_on_rational_s_adic_solenoids (A : Type*)
    [CommRing A] [Algebra ℚ A] [Nontrivial A] :
    ∃ lat : ℕ → AddSubgroup A,
      (∀ d : ℕ,
          ∀ x : A,
            x ∈ lat d ↔ ∃ q : ℚ, (∃ k : ℕ, ∃ a : ℤ, q * d ^ k = a) ∧ algebraMap ℚ A q = x) ∧
        ∀ d : ℕ,
          d ≠ 0 →
            6 ∣ d →
              ∃ T : (A ⧸ lat d) ≃+ (A ⧸ lat d),
                (∀ x : A,
                    T (QuotientAddGroup.mk x) =
                      QuotientAddGroup.mk (algebraMap ℚ A (3 / 2) * x)) ∧
                  (∀ n : ℕ,
                      0 < n → ∃ m g k : ℕ, 3 ^ n - 2 ^ n = m * g ∧ m.Coprime d ∧ g ∣ d ^ k) ∧
                    (∀ n m g k : ℕ,
                        0 < n →
                          3 ^ n - 2 ^ n = m * g →
                            m.Coprime d →
                              g ∣ d ^ k →
                                ∃ G : AddSubgroup (A ⧸ lat d),
                                  Nonempty (ZMod m ≃+ G) ∧
                                    (∀ x, Function.IsPeriodicPt T n x ↔ x ∈ G) ∧
                                      (∀ x,
                                        x ∈ G ↔
                                          ∃ i : ℤ,
                                            x =
                                              QuotientAddGroup.mk (algebraMap ℚ A (i / m)))) ∧
                      (∀ n : ℕ,
                          0 < n →
                            (∑ q ∈ n.divisorsAntidiagonal,
                                ArithmeticFunction.moebius q.1 *
                                  (Nat.card { x // Function.IsPeriodicPt T q.2 x } : ℤ)) =
                              Nat.card { x // Function.minimalPeriod T x = n }) ∧
                        (d = 6 →
                            (∀ n : ℕ,
                                0 < n →
                                  Nat.card { x // Function.IsPeriodicPt T n x } =
                                    3 ^ n - 2 ^ n) ∧
                              Nat.card { x // Function.minimalPeriod T x = 6 } = 6 * 107) ∧
                          (d = 30 →
                              (∀ n : ℕ,
                                  0 < n →
                                    Nat.card { x // Function.IsPeriodicPt T n x } =
                                      (3 ^ n - 2 ^ n) /
                                        5 ^ (if Even n then 1 + multiplicity 5 n else 0)) ∧
                                Nat.card { x // Function.minimalPeriod T x = 6 } = 6 * 19) ∧
                            ∃ U :
                              A ⧸ (algebraMap ℚ A).range.toAddSubgroup →+
                                A ⧸ (algebraMap ℚ A).range.toAddSubgroup,
                              (∀ x : A,
                                  U (QuotientAddGroup.mk x) =
                                    QuotientAddGroup.mk (algebraMap ℚ A (3 / 2) * x)) ∧
                                ∀ n : ℕ, 0 < n → ∀ x, Function.IsPeriodicPt U n x → x = 0 := by
  refine ⟨fun d ↦ Lat d A, fun _ _ ↦ Iff.rfl, ?_⟩; intro d D B;
  refine
    ⟨auto d D B, fun _ ↦ rfl, fun n H ↦ splitN d _ (Npos H).ne', ?_, fun n H ↦
      mob _ (finiteFix D B) n H, ?_, ?_, full (3 / 2), fun _ ↦ rfl, fullFixed⟩
  · intro n m g k H Nmg C G; obtain ⟨e, I, _⟩ := fixE (A := A) D B H Nmg C G;
    refine ⟨stab d m, ⟨e⟩, I, ?_⟩; intro x;
    have M : m ≠ 0 := by rintro rfl; have V := Npos H; change N n = 0 * g at Nmg; simp_all
    constructor
    · intro X
      induction x using Quotient.inductionOn with
      | _ a =>
        obtain ⟨q, Q, E⟩ := (mkStab a).mp X; change algebraMap ℚ A q = (m : A) * a at E;
        let t := q / m; have m0 : (m : ℚ) ≠ 0 := by exact_mod_cast M
        have L : algebraMap ℚ A t = a := by
          apply
            (show IsUnit (m : A) by
                rw [← map_natCast (algebraMap ℚ A) m];
                exact (isUnit_iff_ne_zero.mpr m0).map _).mul_left_cancel;
          rw [← E, ← map_natCast (algebraMap ℚ A) m, ← map_mul]; congr 1; dsimp [t];
          field_simp
        obtain ⟨i, I⟩ := normal D C M t (by simpa [t, m0] using Q); use i;
        rw [← L, QuotientAddGroup.eq_iff_sub_mem, ← map_sub, diag]; exact I
    · rintro ⟨i, rfl⟩; exact (liftInt (A := A) d m M i).prop
  · rintro rfl; exact ⟨card6, concrete.1⟩
  · rintro rfl; exact ⟨card30, concrete.2⟩

end MetaMathlibExt
