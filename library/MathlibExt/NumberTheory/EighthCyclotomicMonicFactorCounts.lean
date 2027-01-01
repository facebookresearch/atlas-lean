/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HenselFactorizationUniqueness
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # Monic factors of the eighth cyclotomic polynomial over residue rings -/

namespace MetaMathlibExt
open Polynomial Finset
private noncomputable abbrev F (R : Type*) [CommRing R] : R[X] :=
  X ^ 4 + 1

private abbrev D (R : Type*) [CommRing R] (d : ℕ) :=
  { g : R[X] // g.Monic ∧ g.natDegree = d ∧ g ∣ F R }

private lemma mf {R : Type*} [CommRing R] [Nontrivial R] : (F R).Monic := by
  dsimp [F];
  monicity!

private lemma degF {R : Type*} [CommRing R] [Nontrivial R] : (F R).natDegree = 4 := by
  dsimp [F]; compute_degree!

private lemma dataD {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (g : D R d) :
    let h := F R /ₘ g.val
    g.val * h = F R ∧ h.Monic ∧ d + h.natDegree = 4 :=
  by
  rcases g with ⟨g, M, D, ⟨v, V⟩⟩; dsimp only;
  rw [V, mul_divByMonic_cancel_left _ M]; have N := M.of_mul_monic_left (V ▸ mf);
  exact ⟨rfl, N, by rw [← D, ← M.natDegree_mul N, ← V, degF]⟩

private noncomputable def complementary {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ)
    (H : d ≤ 4) : D R d ≃ D R (4 - d) := by
  let div {i j : ℕ} (J : i + j = 4) (g : D R i) : D R j :=
    ⟨_, (dataD g).2.1, by have := (dataD g).2.2; omega,
      ⟨g.val, by rw [mul_comm, (dataD g).1]⟩⟩
  have T : d + (4 - d) = 4 := by omega
  have V : (4 - d) + d = 4 := by omega
  exact
    ⟨div T, div V, fun g ↦
      Subtype.ext
        (by
          change F R /ₘ (F R /ₘ g.val) = g.val; nth_rw 1 [← (dataD g).1, mul_comm];
          exact mul_divByMonic_cancel_left _ (dataD g).2.1),
      fun g ↦
      Subtype.ext
        (by
          change F R /ₘ (F R /ₘ g.val) = g.val; nth_rw 1 [← (dataD g).1, mul_comm];
          exact mul_divByMonic_cancel_left _ (dataD g).2.1)⟩

private lemma endpoint {R : Type*} [CommRing R] [Nontrivial R] : Nat.card (D R 0) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr;
  refine
    ⟨⟨fun x y ↦
        Subtype.ext
          (((x.prop.1.natDegree_eq_zero).mp x.prop.2.1).trans
            ((y.prop.1.natDegree_eq_zero).mp y.prop.2.1).symm)⟩,
      ⟨⟨1, monic_one, natDegree_one, one_dvd _⟩⟩⟩

private abbrev lin (R : Type*) [CommRing R] :=
  { a : R // a ^ 4 = -1 }

private noncomputable def linear {R : Type*} [CommRing R] [Nontrivial R] : D R 1 ≃ lin R := by
  have L (g : D R 1) := g.prop.1.eq_X_add_C g.prop.2.1
  let q (a : lin R) : D R 1 :=
    ⟨X - C a.val, monic_X_sub_C _, natDegree_X_sub_C _,
      dvd_iff_isRoot.mpr (by simp [IsRoot, F, a.prop])⟩
  let r (g : D R 1) : lin R :=
    ⟨-g.val.coeff 0, by
      have H := g.prop.2.2;
      rw [L, show X + C (g.val.coeff 0) = X - C (-g.val.coeff 0) by simp,
        dvd_iff_isRoot] at H;
      apply eq_neg_iff_add_eq_zero.mpr; simpa [IsRoot, F] using H⟩
  exact
    ⟨r, q, fun g ↦
      Subtype.ext
        (by
          change X - C (-(g.val.coeff 0)) = g.val; rw [map_neg, sub_neg_eq_add];
          exact (L g).symm),
      fun x ↦ Subtype.ext (by simp [q, r])⟩

private abbrev quad (R : Type*) [CommRing R] :=
  { v : R × R // v.1 * (v.1 ^ 2 - 2 * v.2) = 0 ∧ v.2 * (v.1 ^ 2 - v.2) = 1 }

private noncomputable def qpoly {R : Type*} [CommRing R] (a b : R) : R[X] :=
  X ^ 2 + C a * X + C b

private lemma qshape {R : Type*} [CommRing R] [Nontrivial R] {g : R[X]} (M : g.Monic)
    (D : g.natDegree = 2) : g = qpoly (g.coeff 1) (g.coeff 0) := by
  have E := g.as_sum_range_C_mul_X_pow; rw [D] at E; have T := M.coeff_natDegree; rw [D] at T;
  simp [sum_range_succ, T, qpoly] at E ⊢; linear_combination E

private lemma qeq {R : Type*} [CommRing R] [Nontrivial R] (a b c d : R) :
    qpoly a b * qpoly c d = F R ↔
      a + c = 0 ∧ b + a * c + d = 0 ∧ a * d + b * c = 0 ∧ b * d = 1 := by
  have E :
    qpoly a b * qpoly c d =
      X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 + C (a * d + b * c) * X +
        C (b * d) :=
    by dsimp [qpoly]; simp only [map_add, map_mul]; ring
  rw [E]; constructor
  · intro H; have K (i : ℕ) := congrArg (fun p : R[X] ↦ p.coeff i) H; refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [F, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one, -map_add,
        -map_mul] using K 3
    · simpa [F, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one, -map_add,
        -map_mul] using K 2
    · simpa [F, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one, -map_add,
        -map_mul] using K 1
    · simpa [F, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one, -map_add,
        -map_mul] using K 0
  · rintro ⟨A, B, C, D⟩; simp [A, B, C, D, F]

private noncomputable def quadratic {R : Type*} [CommRing R] [Nontrivial R] :
    D R 2 ≃ quad R := by
  have M (a b : R) : (qpoly a b).Monic := by dsimp [qpoly]; monicity!
  have deg (a b : R) : (qpoly a b).natDegree = 2 := by dsimp [qpoly]; compute_degree!
  let r (g : D R 2) : quad R :=
    ⟨(g.val.coeff 1, g.val.coeff 0), by
      let h := F R /ₘ g.val; have G := dataD g;
      have H : h.natDegree = 2 := by have E : 2 + h.natDegree = 4 := G.2.2; omega
      have V :=
        (qeq ..).mp
          (calc
            qpoly (g.val.coeff 1) (g.val.coeff 0) * qpoly (h.coeff 1) (h.coeff 0) =
                g.val * h :=
              congrArg₂ (· * ·) (qshape g.prop.1 g.prop.2.1).symm (qshape G.2.1 H).symm
            _ = F R := G.1);
      obtain ⟨T, W, L, B⟩ := V;
      have Tc : h.coeff 1 = -g.val.coeff 1 := by linear_combination T
      rw [Tc] at W L;
      have Td : h.coeff 0 = g.val.coeff 1 ^ 2 - g.val.coeff 0 := by linear_combination W
      rw [Td] at L B; exact ⟨by linear_combination L, B⟩⟩
  let q (v : quad R) : D R 2 :=
    ⟨qpoly v.val.1 v.val.2, M .., deg ..,
      ⟨qpoly (-v.val.1) (v.val.1 ^ 2 - v.val.2),
        ((qeq ..).mpr ⟨by ring, by ring, by linear_combination v.prop.1, v.prop.2⟩).symm⟩⟩
  exact
    ⟨r, q, fun g ↦ Subtype.ext (qshape g.prop.1 g.prop.2.1).symm, fun v ↦
      Subtype.ext (by ext <;> simp [r, q, qpoly, coeff_X_pow])⟩

private lemma mapF {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (F R).map f = F S := by simp [F]

private lemma liftCount (p k d : ℕ) [Fact p.Prime] (O : p ≠ 2) :
    Nat.card (D (ZMod (p ^ (k + 1))) d) = Nat.card (D (ZMod p) d) := by
  let π := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p);
  have surj := ZMod.castHom_surjective (dvd_pow_self p (Nat.succ_ne_zero k));
  let R := ZMod (p ^ (k + 1))
  have nil : ∃ n : ℕ, RingHom.ker π ^ n = ⊥ := by
    use k + 1;
    have L : RingHom.ker π ≤ Ideal.span {(p : R)} := by
      intro x X;
      rw [Ideal.mem_span_singleton]; rw [← ZMod.natCast_zmod_val x] at X ⊢;
      change π (x.val : R) = 0 at X; rw [map_natCast, ZMod.natCast_eq_zero_iff] at X;
      exact map_dvd (Nat.castRingHom R) X
    apply le_bot_iff.mp; apply le_trans (Ideal.pow_right_mono L _);
    rw [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self,
      Ideal.span_singleton_zero]
  have P : Squarefree (F (ZMod p)) := by
    have W2 : (2 : ZMod p) ≠ 0 := by
      change ((2 : ℕ) : ZMod p) ≠ 0;
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; intro D;
      exact O ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp D)
    have W : (4 : ZMod p) ≠ 0 := (show (4 : ZMod p) = 2 ^ 2 by norm_num) ▸ pow_ne_zero 2 W2
    simpa [F] using
      (separable_X_pow_sub_C (n := 4) (-1 : ZMod p) (by exact_mod_cast W)
          (by simp)).squarefree
  let f (g : D R d) : D (ZMod p) d :=
    ⟨g.val.map π, g.prop.1.map _, (g.prop.1.natDegree_map _).trans g.prop.2.1,
      mapF π ▸ Polynomial.map_dvd π g.prop.2.2⟩
  have ex (y : D (ZMod p) d) : ∃! g : R[X], g.Monic ∧ g.map π = y.val ∧ g ∣ F R := by
    obtain ⟨q, Q⟩ := y.prop.2.2;
    apply
      existsUnique_monic_map_eq_dvd_of_isCoprime_of_ker_pow_eq_bot π surj nil _ _ q y.prop.1
        (IsRelPrime.of_squarefree_mul (Q ▸ P)).isCoprime;
    exact (mapF π).trans Q
  apply Nat.card_congr (Equiv.ofBijective f ?_); constructor
  · intro g h E; have Y := ex (f g); obtain ⟨z, -, Z⟩ := Y; apply Subtype.ext;
    exact
      (Z _ ⟨g.prop.1, rfl, g.prop.2.2⟩).trans
        (Z _ ⟨h.prop.1, (congrArg Subtype.val E).symm, h.prop.2.2⟩).symm
  · intro y; obtain ⟨g, ⟨G, M, V⟩, -⟩ := ex y;
    exact ⟨⟨g, G, by rw [← G.natDegree_map π, M, y.prop.2.1], V⟩, Subtype.ext M⟩

private abbrev sqr {R : Type*} [CommRing R] (a : R) :=
  { x : R // x ^ 2 = a }

private lemma oddTwo {p : ℕ} [Fact p.Prime] (O : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0; rw [ne_eq, ZMod.natCast_eq_zero_iff]; intro D;
  exact O ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp D)

private lemma sqCard {p : ℕ} [Fact p.Prime] (O : p ≠ 2) (a : ZMod p) (A : a ≠ 0) :
    Nat.card (sqr a) = if IsSquare a then 2 else 0 := by
  classical
  split_ifs with H
  · obtain ⟨y, Y⟩ := H.exists_sq;
    have N : y ≠ -y := by
      intro E; apply A; have T : (2 : ZMod p) * y = 0 := by linear_combination E
      rw [(mul_eq_zero.mp T).resolve_left (oddTwo O), zero_pow (by decide)] at Y; exact Y
    change Set.ncard {x : ZMod p | x ^ 2 = a} = 2
    have S : {x : ZMod p | x ^ 2 = a} = {y, -y} :=
      Set.ext fun x ↦ by rw [Set.mem_ofPred_eq, Y, sq_eq_sq_iff_eq_or_eq_neg]; rfl
    change Set.ncard {x : ZMod p | x ^ 2 = a} = 2; rw [S, Set.ncard_pair N]
  · have E : IsEmpty (sqr a) := ⟨fun x ↦ H ⟨x.val, by simpa [pow_two] using x.prop.symm⟩⟩;
    exact Nat.card_eq_zero.mpr (.inl E)

private lemma quadField {p : ℕ} [Fact p.Prime] (O : p ≠ 2) :
    Nat.card (quad (ZMod p)) = if p % 8 = 1 then 6 else 2 := by
  let k := ZMod p; have one : (1 : k) ≠ -1 := by intro H; apply oddTwo O; linear_combination H
  let f : sqr (-1 : k) ⊕ (sqr (2 : k) ⊕ sqr (-2 : k)) → quad k := fun u ↦
    match u with
    | Sum.inl x => ⟨(0, x.val), by simp [x.prop, ← pow_two]⟩
    | Sum.inr (Sum.inl x) => ⟨(x.val, 1), by simp [x.prop]; ring⟩
    | Sum.inr (Sum.inr x) => ⟨(x.val, -1), by simp [x.prop]; ring⟩
  have Z2 (a : sqr (2 : k)) : a.val ≠ 0 := by
    intro H; have V := a.prop;
    rw [H, zero_pow (by decide)] at V; exact oddTwo O V.symm
  have Zn (a : sqr (-2 : k)) : a.val ≠ 0 := by
    intro H; have V := a.prop;
    rw [H, zero_pow (by decide)] at V; exact (neg_ne_zero.mpr (oddTwo O)) V.symm
  have inj : Function.Injective f := by
    rintro (x | x | x) (y | y | y) H <;> have E := congrArg (fun v : quad k ↦ v.val) H <;>
        simp only [f, Prod.mk.injEq] at E <;>
      first
      | congr 1; exact Subtype.ext E.2
      | congr 2; exact Subtype.ext E.1
      | grind
  have surj : Function.Surjective f := by
    rintro ⟨⟨a, b⟩, A, B⟩; change a * (a ^ 2 - 2 * b) = 0 at A;
    change b * (a ^ 2 - b) = 1 at B; rcases mul_eq_zero.mp A with rfl | X
    · exact ⟨Sum.inl ⟨b, by linear_combination -B⟩, rfl⟩
    · have H : b ^ 2 = 1 := by linear_combination B - b * X
      rcases sq_eq_one_iff.mp H with rfl | rfl
      · exact ⟨Sum.inr (.inl ⟨a, by linear_combination X⟩), rfl⟩
      · exact ⟨Sum.inr (.inr ⟨a, by linear_combination X⟩), rfl⟩
  have A : IsSquare (-1 : k) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff
  have B : IsSquare (2 : k) ↔ p % 8 = 1 ∨ p % 8 = 7 := ZMod.exists_sq_eq_two_iff O
  have C : IsSquare (-2 : k) ↔ p % 8 = 1 ∨ p % 8 = 3 := ZMod.exists_sq_eq_neg_two_iff O
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩), Nat.card_sum, Nat.card_sum,
    sqCard O _ (by simp), sqCard O _ (oddTwo O), sqCard O _ (neg_ne_zero.mpr (oddTwo O))];
  have J := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two O);
  have W := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8);
  have V := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 8)
  have R8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases R8 with h | h | h | h <;> have hh : p % 4 = (p % 8) % 4 := W.symm <;>
          rw [h] at hh <;>
        norm_num at hh <;>
      simp only [A, B, C, h, hh] <;>
    decide

private lemma linField {p : ℕ} [Fact p.Prime] (O : p ≠ 2) :
    Nat.card (lin (ZMod p)) = if p % 8 = 1 then 4 else 0 := by
  classical
  let G := (ZMod p)ˣ;
  have one : (1 : ZMod p) ≠ -1 := by intro H; apply oddTwo O; linear_combination H
  have crit (u : G) : (u.val) ^ 4 = -1 ↔ orderOf u = 8 := by
    constructor
    · intro H; apply orderOf_eq_prime_pow (p := 2) (n := 2)
      · intro E; have D := congrArg Units.val E; change u.val ^ 4 = 1 at D;
        exact one (D.symm.trans H)
      · apply Units.ext; change u.val ^ 8 = 1; rw [show 8 = 4 * 2 by decide, pow_mul, H];
        norm_num
    · intro H; have E := pow_orderOf_eq_one u; rw [H] at E; have V := congrArg Units.val E;
      change u.val ^ 8 = 1 at V; rw [show 8 = 4 * 2 by decide, pow_mul, sq_eq_one_iff] at V;
      apply V.resolve_left; intro D;
      have J := orderOf_dvd_iff_pow_eq_one.mpr (show u ^ 4 = 1 from Units.ext D); rw [H] at J;
      norm_num at J
  let T := { u : G // orderOf u = 8 };
  let e : T ≃ lin (ZMod p) :=
    Equiv.ofBijective (fun u ↦ ⟨u.val.val, (crit _).mpr u.prop⟩)
      (by
        constructor
        · intro x y H; exact Subtype.ext (Units.ext (congrArg Subtype.val H))
        · intro x;
          have N : x.val ≠ 0 := by intro E; have H := x.prop; rw [E] at H; norm_num at H
          exact ⟨⟨Units.mk0 x.val N, (crit _).mp x.prop⟩, rfl⟩)
  rw [← Nat.card_congr e]; have H := ZMod.card_units p; by_cases P : p % 8 = 1
  · rw [ite_eq_left P]; change Nat.card { u : G // orderOf u = 8 } = 4;
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      IsCyclic.card_orderOf_eq_totient (by rw [H]; omega : 8 ∣ Fintype.card G)];
    decide
  · rw [ite_eq_right P];
    have E : IsEmpty T :=
      ⟨fun u ↦ by
        have C := orderOf_dvd_card (x := u.val); rw [u.prop, H] at C;
        have := (Fact.out : p.Prime).pos; omega⟩;
    exact Nat.card_eq_zero.mpr (.inl E)

private noncomputable def prodLin {R S : Type*} [CommRing R] [CommRing S] {T : Type*}
    [CommRing T] (e : T ≃+* R × S) : lin T ≃ lin R × lin S := by
  let E (x : T) : x ^ 4 = -1 ↔ (e x).1 ^ 4 = -1 ∧ (e x).2 ^ 4 = -1 := by
    rw [← e.injective.eq_iff, map_pow, map_neg, map_one, Prod.ext_iff]; rfl
  exact
    ⟨fun x ↦ (⟨_, ((E x.val).mp x.prop).1⟩, ⟨_, ((E x.val).mp x.prop).2⟩), fun ⟨x, y⟩ ↦
      ⟨e.symm (x.val, y.val), (E _).mpr (by rw [e.apply_symm_apply]; exact ⟨x.prop, y.prop⟩)⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply _), fun x ↦ by ext <;> simp⟩

private def condQ {A : Type*} [CommRing A] (x y : A) :=
  x * (x ^ 2 - 2 * y) = 0 ∧ y * (x ^ 2 - y) = 1

private lemma prodQuad {R S : Type*} [CommRing R] [CommRing S] {T : Type*} [CommRing T]
    (e : T ≃+* R × S) : Nonempty (quad T ≃ quad R × quad S) := by
  have E (x y : T) : condQ x y ↔ condQ (e x).1 (e y).1 ∧ condQ (e x).2 (e y).2 := by
    dsimp [condQ];
    rw [← e.injective.eq_iff (a := _ * _) (b := 0), ←
      e.injective.eq_iff (a := _ * _) (b := 1)];
    simp only [map_mul, map_sub, map_pow, map_ofNat, map_zero, map_one, Prod.ext_iff,
      Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub, Prod.pow_fst, Prod.pow_snd,
      Prod.fst_ofNat, Prod.snd_ofNat, Prod.fst_zero, Prod.snd_zero, Prod.fst_one,
      Prod.snd_one];
    tauto
  let f (z : quad T) : quad R × quad S :=
    (⟨((e z.val.1).1, (e z.val.2).1), ((E ..).mp z.prop).1⟩,
      ⟨((e z.val.1).2, (e z.val.2).2), ((E ..).mp z.prop).2⟩)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x y H; have A := congrArg (fun z : quad R × quad S ↦ (z.1.val, z.2.val)) H;
    apply Subtype.ext;
    apply Prod.ext <;> apply e.injective <;> apply Prod.ext <;>
      first
      | exact congrArg (fun v ↦ v.1.1) A
      | exact congrArg (fun v ↦ v.2.1) A
      | exact congrArg (fun v ↦ v.1.2) A
      | exact congrArg (fun v ↦ v.2.2) A
  · rintro ⟨⟨⟨a, b⟩, A⟩, ⟨⟨c, d⟩, C⟩⟩;
    refine
      ⟨⟨(e.symm (a, c), e.symm (b, d)),
          (E ..).mpr (by simp only [RingEquiv.apply_symm_apply]; exact ⟨A, C⟩)⟩,
        ?_⟩;
    apply Prod.ext <;> apply Subtype.ext <;> simp [f]

private lemma nilFour (k : ℕ) (q : ℕ) (Q : k ≥ 2) :
    (q = 1 ∨ q = 2) → Nat.card (D (ZMod (2 ^ k)) q) = 0 := by
  let _ : Fact (1 < (4 : ℕ)) := ⟨by decide⟩
  intro V; let π := ZMod.castHom (show 4 ∣ 2 ^ k from pow_dvd_pow 2 Q) (ZMod 4);
  apply Nat.card_eq_zero.mpr (.inl ⟨?_⟩); intro g
  let v : D (ZMod 4) q :=
    ⟨g.val.map π, g.prop.1.map _, (g.prop.1.natDegree_map _).trans g.prop.2.1,
      mapF π ▸ Polynomial.map_dvd _ g.prop.2.2⟩
  rcases V with rfl | rfl
  · obtain ⟨x, X⟩ := linear v; exact (by decide : ∀ x : ZMod 4, x ^ 4 ≠ -1) x X
  · obtain ⟨⟨a, b⟩, H⟩ := quadratic v;
    exact (by decide : ∀ a b : ZMod 4, ¬(a * (a ^ 2 - 2 * b) = 0 ∧ b * (a ^ 2 - b) = 1)) a b H

private def localN (p e d : ℕ) :=
  if d = 0 ∨ d = 4 then 1
  else
    if p = 2 then (if e = 1 then 1 else 0)
    else if p % 8 = 1 then Nat.choose 4 d else if d = 2 then 2 else 0

private lemma twoL : Nat.card (lin (ZMod 2)) = 1 := by
  rw [Nat.card_eq_fintype_card];
  decide +kernel

private lemma twoQ : Nat.card (quad (ZMod 2)) = 1 := by
  rw [Nat.card_eq_fintype_card];
  decide +kernel

private lemma atPrime (p e d : ℕ) (P : p.Prime) (E : 0 < e) (D4 : d ≤ 4) :
    Nat.card (D (ZMod (p ^ e)) d) = localN p e d := by
  let _ : Fact p.Prime := ⟨P⟩; have N : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩;
  let K := ZMod (p ^ e);
  have NN : Nontrivial K := ZMod.nontrivial_iff.mpr (Nat.one_lt_pow E.ne' P.one_lt).ne';
  have h0 := endpoint (R := K);
  have h4 : Nat.card (D K 4) = 1 := by
    simpa using (Nat.card_congr (complementary (R := K) 0 (by decide))).symm.trans h0
  have h3 : Nat.card (D K 3) = Nat.card (D K 1) :=
    (Nat.card_congr (complementary (R := K) 1 (by decide))).symm
  by_cases two : p = 2
  · subst p; rcases eq_or_ne e 1 with rfl | T
    · have v1 : Nat.card (D (ZMod (2 ^ 1)) 1) = 1 := by rw [Nat.card_congr linear]; exact twoL
      have v2 : Nat.card (D (ZMod (2 ^ 1)) 2) = 1 := by
        rw [Nat.card_congr quadratic];
        exact twoQ
      interval_cases d <;> simp only [localN] <;>
        first
        | exact h0
        | exact v1
        | exact v2
        | exact h3.trans v1
        | exact h4
    · have C := nilFour e 1 (by omega) (.inl rfl);
      have B := nilFour e 2 (by omega) (.inr rfl);
      interval_cases d
      · simpa [localN,T] using h0
      · simpa [localN,T] using C
      · simpa [localN,T] using B
      · simpa [localN,T] using h3.trans C
      · simpa [localN,T] using h4
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero E.ne'; rw [liftCount _ _ _ two];
    have N1 := (Nat.card_congr (linear (R := ZMod p))).trans (linField two);
    have N2 := (Nat.card_congr (quadratic (R := ZMod p))).trans (quadField two);
    have N3 := (Nat.card_congr (complementary (R := ZMod p) 1 (by decide))).symm.trans N1;
    have N4 :=
      (Nat.card_congr (complementary (R := ZMod p) 0 (by decide))).symm.trans
        (endpoint (R := ZMod p));
    interval_cases d
    · simpa [localN,two, Nat.choose] using (endpoint (R := ZMod p))
    · simpa [localN,two, Nat.choose] using N1
    · simpa [localN,two, Nat.choose] using N2
    · simpa [localN,two, Nat.choose] using N3
    · simpa [localN,two, Nat.choose] using N4

private lemma productN (a b d : ℕ) (A : 1 < a) (B : 1 < b) (H : a.Coprime b) (D4 : d ≤ 4) :
    Nat.card (D (ZMod (a * b)) d) = Nat.card (D (ZMod a) d) * Nat.card (D (ZMod b) d) := by
  let _ : Fact (1 < a) := ⟨A⟩; let _ : Fact (1 < b) := ⟨B⟩;
  let _ : Fact (1 < a * b) := ⟨by nlinarith⟩
  let _ : NeZero a := ⟨by omega⟩; let _ : NeZero b := ⟨by omega⟩;
  let e := ZMod.chineseRemainder H
  have L := Nat.card_congr (prodLin e); rw [Nat.card_prod] at L;
  have Q := Nat.card_congr (prodQuad e).some; rw [Nat.card_prod] at Q
  have C (n : ℕ) [Fact (1 < n)] (i : ℕ) (Hi : i ≤ 4) :=
    Nat.card_congr (complementary (R := ZMod n) i Hi)
  interval_cases d
  · simp [endpoint]
  · rw [Nat.card_congr (linear (R := ZMod (a * b))), Nat.card_congr (linear (R := ZMod a)),
      Nat.card_congr (linear (R := ZMod b))];
    exact L
  · rw [Nat.card_congr quadratic, Nat.card_congr quadratic, Nat.card_congr quadratic]; exact Q
  · rw [← show Nat.card (D (ZMod (a * b)) 1) = _ from C _ 1 (by decide), ←
      show Nat.card (D (ZMod a) 1) = _ from C _ 1 (by decide), ←
      show Nat.card (D (ZMod b) 1) = _ from C _ 1 (by decide), Nat.card_congr linear,
      Nat.card_congr linear, Nat.card_congr linear];
    exact L
  · have E (n : ℕ) [Fact (1 < n)] : Nat.card (D (ZMod n) 4) = 1 :=
      (C n 0 (by decide)).symm.trans endpoint;
    rw [E, E, E, one_mul]

private lemma globalN (m d : ℕ) (M : 1 < m) (D4 : d ≤ 4) :
    Nat.card (D (ZMod m) d) = ∏ p ∈ m.primeFactors, localN p (m.factorization p) d := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n P N =>
    rw [atPrime p n d P N D4, Nat.primeFactors_prime_pow N.ne' P, Finset.prod_singleton,
      Nat.factorization_pow_self P]
  | zero => omega
  | one => omega
  | coprime a b A B C ha
    hb =>
    rw [productN a b d A B C D4, ha A, hb B, Nat.primeFactors_mul (by omega) (by omega),
      Finset.prod_union C.disjoint_primeFactors];
    congr 1
    · apply Finset.prod_congr rfl; intro p P;
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (show ¬p ∣ b by
            intro J;
            exact
              Finset.disjoint_left.mp C.disjoint_primeFactors P
                (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp P).1, J, by omega⟩)),
        add_zero]
    · apply Finset.prod_congr rfl; intro p P;
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (show ¬p ∣ a by
            intro J;
            exact
              Finset.disjoint_left.mp C.disjoint_primeFactors
                (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp P).1, J, by omega⟩) P),
        zero_add]

/-- **Monic factors of the eighth cyclotomic polynomial at every modulus greater than one.**

For a modulus $m>1$ count the monic divisors of $X^4+1$ by degree. Over an odd prime power their
five counts are $(1,4,6,4,1)$ when the prime is one modulo eight and $(1,0,2,0,1)$ otherwise.
Modulo two they are all one, but modulo four or any higher power of two only the two endpoint
degrees occur. At a composite modulus multiply the prime-power counts of the same degree.

Source: Keith Conrad, [Cyclotomic Extensions](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf#page=12),
Example 5.8. Conrad factors the quartic at small primes; the all-modulus counts are derived here.
-/
public theorem eighth_cyclotomic_monic_divisor_count (m d : ℕ) (M : 1 < m) :
    Nat.card { g : (ZMod m)[X] // g.Monic ∧ g.natDegree = d ∧ g ∣ X ^ 4 + 1 } =
      if 4 < d then 0
      else
        ∏ p ∈ m.primeFactors,
          if d = 0 ∨ d = 4 then 1
          else
            if p = 2 then (if m.factorization p = 1 then 1 else 0)
            else if p % 8 = 1 then Nat.choose 4 d else if d = 2 then 2 else 0 := by
  let _ : Fact (1 < m) := ⟨M⟩; let _ : NeZero m := ⟨by omega⟩; by_cases D4 : d ≤ 4
  · rw [ite_eq_right (by omega : ¬4 < d)]; exact globalN m d M D4
  · rw [ite_eq_left (by omega : 4 < d)]; apply Nat.card_eq_zero.mpr (.inl ⟨fun g ↦ ?_⟩);
    have H := (dataD (R := ZMod m) (d := d) g).2.2; omega

end MetaMathlibExt
