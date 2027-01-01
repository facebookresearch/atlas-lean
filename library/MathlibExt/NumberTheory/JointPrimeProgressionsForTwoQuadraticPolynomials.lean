/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! # Joint prime progressions for two quadratic root conditions -/

namespace MetaMathlibExt
namespace JointQuadraticProgressions
private abbrev pos8 (r : ℕ) :=
  r % 8 = 1 ∨ r % 8 = 3

private abbrev pos5 (r : ℕ) :=
  r % 5 = 1 ∨ r % 5 = 4

private abbrev sig (r : ℕ) (x y : Bool) :=
  (decide (pos8 r) = x ∧ decide (pos5 r) = y)

private abbrev good (m a : ℕ) (x y : Bool) :=
  (8 ∣ m → decide (pos8 a) = x) ∧ (5 ∣ m → decide (pos5 a) = y)

private abbrev cnt (d a : ℕ) (x y : Bool) :=
  (Finset.range 40).filter (fun r ↦ r.Coprime 40 ∧ r % d = a % d ∧ sig r x y)

private abbrev allC (d a : ℕ) :=
  (Finset.range 40).filter (fun r ↦ r.Coprime 40 ∧ r % d = a % d)

private abbrev free (m : ℕ) :=
  (if 8 ∣ m then 1 else 2) * (if 5 ∣ m then 1 else 2)

private lemma table (d : ℕ) (D : d ∣ 40) (a : ℕ) (A : a.Coprime d) (x y : Bool) :
    ((cnt d a x y).card * free d = if good d a x y then (allC d a).card else 0) ∧
      (allC d a).card > 0 := by
  let z : Fin 40 := ⟨a % 40, Nat.mod_lt _ (by decide)⟩;
  let w : Fin 41 := ⟨d, by have := Nat.le_of_dvd (by decide : 0 < 40) D; omega⟩
  have T :
    ∀ w : Fin 41,
      w.val ∣ 40 →
        ∀ z : Fin 40,
          z.val.Coprime w.val →
            ∀ x y : Bool,
              (cnt w z x y).card * free w = (if good w z x y then (allC w z).card else 0) ∧
                (allC w z).card > 0 :=
    by decide +kernel
  have C : z.val.Coprime d := ((Nat.mod_modEq a 40).of_dvd D).gcd_eq.trans A
  have V := T w D z C x y;
  simpa only [z, w, Nat.mod_mod_of_dvd _ D, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 40),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 40), cnt, allC, good, pos8, pos5] using V

private abbrev lifts (m a : ℕ) (P : ℕ → Bool) :=
  (Finset.range (m.lcm 40)).filter (fun r ↦ r.Coprime (m.lcm 40) ∧ r % m = a % m ∧ P (r % 40))

private lemma liftCount (m a : ℕ) (M : 0 < m) (A : a.Coprime m) (P : ℕ → Bool) :
    (lifts m a P).card =
      ((Finset.range 40).filter fun r ↦
          r.Coprime 40 ∧ r % (m.gcd 40) = a % (m.gcd 40) ∧ P r).card := by
  let L := m.lcm 40; let d := m.gcd 40; have LP : 0 < L := Nat.lcm_pos M (by decide);
  have MD := Nat.dvd_lcm_left m 40; have FD := Nat.dvd_lcm_right m 40;
  have D₁ := Nat.gcd_dvd_left m 40; have D₂ := Nat.gcd_dvd_right m 40
  apply Finset.card_bij (fun r _ ↦ r % 40)
  · intro r H; simp only [lifts, Finset.mem_filter, Finset.mem_range] at H ⊢
    exact
      ⟨Nat.mod_lt _ (by decide), (Nat.mod_modEq r 40).gcd_eq.trans (H.2.1.of_dvd_right FD), by
        rw [Nat.mod_mod_of_dvd _ D₂]; exact (show r ≡ a [MOD m] from H.2.2.1).of_dvd D₁,
        H.2.2.2⟩
  · intro r H s T E; obtain ⟨R, _, U, _⟩ := Finset.mem_filter.mp H;
    obtain ⟨S, _, V, _⟩ := Finset.mem_filter.mp T;
    exact
      (Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨U.trans V.symm, E⟩).eq_of_lt_of_lt
        (Finset.mem_range.mp R) (Finset.mem_range.mp S)
  · intro r H; obtain ⟨R, C, E, Q⟩ := Finset.mem_filter.mp H
    let z :=
      Nat.chineseRemainder' (n := m) (m := 40) (a := a) (b := r)
        (show a ≡ r [MOD m.gcd 40] from E.symm)
    have Zm := z.prop.1; have Zf := z.prop.2
    have CM : z.val.Coprime m := Zm.gcd_eq.trans A;
    have CF : z.val.Coprime 40 := Zf.gcd_eq.trans C
    have CL : z.val.Coprime L := (CM.mul_right CF).of_dvd_right (Nat.lcm_dvd_mul m 40)
    use z.val % L; have rL : z.val % L ≡ z.val [MOD L] := Nat.mod_modEq _ _
    have Xm := (rL.of_dvd MD).trans Zm; have Xf := (rL.of_dvd FD).trans Zf;
    have eq : z.val % L % 40 = r :=
      (show z.val % L % 40 = r % 40 from Xf).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp R))
    exact
      ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ LP), rL.gcd_eq.trans CL, Xm, by
            simpa [eq] using Q⟩,
        eq⟩

private lemma total (m a : ℕ) (M : 0 < m) (A : a.Coprime m) :
    (lifts m a (fun _ ↦ true)).card * m.totient = (m.lcm 40).totient := by
  let L := m.lcm 40; let X := (Finset.range m).filter (fun r ↦ r.Coprime m);
  let T := lifts m a (fun _ ↦ true); let Y := (Finset.range L).filter (fun r ↦ r.Coprime L)
  have C (r : ℕ) (R : r ∈ X) :
    (lifts m r (fun _ ↦ true)).card = (lifts m a (fun _ ↦ true)).card := by
    rw [liftCount m r M (Finset.mem_filter.mp R).2, liftCount m a M A]; let d := m.gcd 40;
    have D : d ∣ 40 := Nat.gcd_dvd_right m 40; have Q := Nat.gcd_dvd_left m 40
    have E :
      ∀ d : Fin 41,
        d.val ∣ 40 →
          ∀ i j : Fin 40,
            i.val.Coprime d.val → j.val.Coprime d.val → (allC d i).card = (allC d j).card :=
      by decide +kernel
    have K (v : ℕ) (H : v.Coprime m) : (v % 40).Coprime d :=
      ((Nat.mod_modEq v 40).of_dvd D).gcd_eq.trans (H.of_dvd_right Q)
    have W :=
      E ⟨d, by have := Nat.le_of_dvd (by decide : 0 < 40) D; omega⟩ D
        ⟨r % 40, Nat.mod_lt _ (by decide)⟩ ⟨a % 40, Nat.mod_lt _ (by decide)⟩
        (K r (Finset.mem_filter.mp R).2) (K a A)
    change (allC d (r % 40)).card = (allC d (a % 40)).card at W;
    simpa only [allC, Nat.mod_mod_of_dvd _ D, and_true] using W
  have eq : Y.card = ∑ i ∈ X, (lifts m i (fun _ ↦ true)).card := by
    have map : Set.MapsTo (fun v : ℕ ↦ v % m) (↑Y) (↑X) := by
      intro y h;
      obtain ⟨_, CC⟩ := Finset.mem_filter.mp h;
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ M),
            (Nat.mod_modEq y m).gcd_eq.trans (CC.of_dvd_right (Nat.dvd_lcm_left m 40))⟩
    rw [Finset.card_eq_sum_card_fiberwise map]; apply Finset.sum_congr rfl; intro i I;
    congr 1; ext v;
    simp only [Y, lifts, Finset.mem_filter, Finset.mem_range, and_true,
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp I).1)];
    tauto
  have V : ∑ i ∈ X, (lifts m i (fun _ ↦ true)).card = X.card * T.card := by
    rw [Finset.sum_congr rfl (fun i hi ↦ C i hi), Finset.sum_const, nsmul_eq_mul]; rfl
  have hX : X.card = m.totient := by simp [X, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hY : Y.card = L.totient := by simp [Y, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  rw [← hY, eq, V, hX, Nat.mul_comm]

private lemma count (m a : ℕ) (M : 0 < m) (A : a.Coprime m) (x y : Bool) :
    let F := lifts m a (fun r ↦ decide (sig r x y))
    F.card = (if good m a x y then (m.lcm 40).totient / (m.totient * free m) else 0) ∧
      (0 < F.card ↔ good m a x y) := by
  let d := m.gcd 40; have D := Nat.gcd_dvd_right m 40;
  have K := table d D a (A.of_dvd_right (Nat.gcd_dvd_left ..)) x y
  have E : 8 ∣ d ↔ 8 ∣ m := by simp [d, Nat.dvd_gcd_iff]
  have J : 5 ∣ d ↔ 5 ∣ m := by simp [d, Nat.dvd_gcd_iff]
  let F := lifts m a (fun r ↦ decide (sig r x y));
  have U : F.card = (cnt d a x y).card := by
    simpa only [F, cnt, d, decide_eq_true_eq, and_assoc] using
      liftCount m a M A (fun r ↦ decide (sig r x y))
  have T := total m a M A; rw [liftCount m a M A] at T; simp only [and_true] at T;
  change (allC d a).card * m.totient = (m.lcm 40).totient at T; change F.card = _ ∧ _; rw [U];
  have KK : (cnt d a x y).card * free m = (if good m a x y then (allC d a).card else 0) := by
    simpa only [good, free, E, J] using K.1
  have P : 0 < free m := by unfold free; split_ifs <;> decide
  by_cases G : good m a x y
  · rw [ite_eq_left G] at KK ⊢; constructor
    · symm; apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (Nat.totient_pos.mpr M) P);
      rw [← T, ← KK]; ac_rfl
    · refine ⟨fun _ ↦ G, fun _ ↦ ?_⟩; by_contra! h;
      have Z : (cnt d a x y).card = 0 := by omega
      rw [Z, zero_mul] at KK; have := K.2; omega
  · rw [ite_eq_right G] at KK ⊢; have Z := (Nat.mul_eq_zero.mp KK).resolve_right P.ne'; simp [G, Z]

private lemma squares (p : ℕ) (hp : p.Prime) (P : 5 < p) :
    (IsSquare (-2 : ZMod p) ↔ pos8 p) ∧ (IsSquare (5 : ZMod p) ↔ pos5 p) := by
  let _ : Fact p.Prime := ⟨hp⟩; let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨ZMod.exists_sq_eq_neg_two_iff (by omega), ?_⟩
  have E := @ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one 5 p _ _ (by decide) (by omega)
  rw [show (5 : ZMod p) = (↑(5 : ℕ) : ZMod p) from rfl, ← E];
  let r : Fin 5 := ⟨p % 5, Nat.mod_lt _ (by decide)⟩
  have C : r.val ≠ 0 := by
    intro H; have D : 5 ∣ p := Nat.dvd_of_mod_eq_zero H;
    have := (Nat.dvd_prime hp).mp D; omega
  have W : ∀ r : Fin 5, r.val ≠ 0 → (IsSquare (r.val : ZMod 5) ↔ r.val = 1 ∨ r.val = 4) := by
    decide
  simpa only [r, ZMod.natCast_mod] using W r C

private abbrev primeSet (m a : ℕ) (x y : Bool) :=
  {p : ℕ |
    p.Prime ∧
      5 < p ∧
        p ≡ a [MOD m] ∧
          (IsSquare (-2 : ZMod p) ↔ x = true) ∧ (IsSquare (5 : ZMod p) ↔ y = true)}

private lemma sigEq (p : ℕ) (hp : p.Prime) (P : 5 < p) (x y : Bool) :
    sig p x y ↔ (IsSquare (-2 : ZMod p) ↔ x = true) ∧ (IsSquare (5 : ZMod p) ↔ y = true) := by
  obtain ⟨V, W⟩ := squares p hp P; rw [V, W]; cases x <;> cases y <;> simp [sig]

private lemma inf (m a : ℕ) (M : 0 < m) (A : a.Coprime m) (x y : Bool) :
    (primeSet m a x y).Infinite ↔ good m a x y := by
  let F := lifts m a (fun r ↦ decide (sig r x y)); have G := (count m a M A x y).2
  constructor
  · intro I; obtain ⟨p, hp, P, Z, R, S⟩ := I.nonempty;
    obtain ⟨r, t⟩ := (sigEq p hp P x y).mpr ⟨R, S⟩; constructor
    · intro E; simpa only [pos8, (show p % 8 = a % 8 from Z.of_dvd E)] using r
    · intro E; simpa only [pos5, (show p % 5 = a % 5 from Z.of_dvd E)] using t
  · intro Q; obtain ⟨r, T⟩ := Finset.card_pos.mp (G.mpr Q);
    obtain ⟨_, h, Z, U⟩ := Finset.mem_filter.mp T; let L := m.lcm 40;
    have N := Nat.lcm_pos M (by decide : 0 < 40);
    have A := Nat.infinite_setOfPred_prime_and_modEq N.ne' h
    apply (A.sdiff (Set.finite_Iic 5)).mono; rintro p ⟨⟨P, V⟩, H⟩;
    have PP : 5 < p := lt_of_not_ge H;
    refine ⟨P, PP, (V.of_dvd (Nat.dvd_lcm_left ..)).trans Z, ?_⟩; apply (sigEq p P PP x y).mp;
    have L := V.of_dvd (Nat.dvd_lcm_right m 40); change decide (sig (r % 40) x y) = true at U;
    have W := of_decide_eq_true U
    simpa only [sig, pos8, pos5, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 40),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 40),
      show r % 8 = p % 8 from (L.of_dvd (by decide : 8 ∣ 40)).symm,
      show r % 5 = p % 5 from (L.of_dvd (by decide : 5 ∣ 40)).symm] using W

private abbrev recurring (m a : ℕ) :=
  {p : ℕ |
      p.Prime ∧ 5 < p ∧ p ≡ a [MOD m] ∧ ∃ z : ZMod p, (z ^ 2 + 2) * (z ^ 2 - 5) = 0}.Infinite

private lemma polyroot (p : ℕ) (P : p.Prime) :
    (∃ z : ZMod p, (z ^ 2 + 2) * (z ^ 2 - 5) = 0) ↔
      IsSquare (-2 : ZMod p) ∨ IsSquare (5 : ZMod p) := by
  let _ : Fact p.Prime := ⟨P⟩; constructor
  · rintro ⟨z, H⟩; rcases mul_eq_zero.mp H with H | H
    · left; use z; linear_combination -H
    · right; use z; linear_combination -H
  · rintro (⟨z, H⟩ | ⟨z, H⟩)
    · use z; apply mul_eq_zero_of_left; linear_combination -H
    · use z; apply mul_eq_zero_of_right; linear_combination -H

private lemma recurringIff (m a : ℕ) (M : 0 < m) (A : a.Coprime m) :
    recurring m a ↔ ¬(40 ∣ m ∧ (a % 40 = 7 ∨ a % 40 = 13 ∨ a % 40 = 23 ∨ a % 40 = 37)) := by
  have D : (8 ∣ m ∧ 5 ∣ m) ↔ 40 ∣ m := by omega
  have S (H : 40 ∣ m) :
    (¬pos8 a ∧ ¬pos5 a) ↔ a % 40 = 7 ∨ a % 40 = 13 ∨ a % 40 = 23 ∨ a % 40 = 37 := by
    let r : Fin 40 := ⟨a % 40, Nat.mod_lt _ (by decide)⟩;
    have := (Nat.mod_modEq a 40).gcd_eq.trans (A.of_dvd_right H)
    have E :
      ∀ r : Fin 40,
        r.val.Coprime 40 →
          ((¬pos8 r ∧ ¬pos5 r) ↔ r.val = 7 ∨ r.val = 13 ∨ r.val = 23 ∨ r.val = 37) :=
      by decide
    simpa only [r, pos8, pos5, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 40),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 40)] using E r this
  constructor
  · rintro V ⟨H, E⟩; obtain ⟨p, P, F, Z, R⟩ := V.nonempty; obtain ⟨X, Y⟩ := (S H).mpr E;
    rcases (polyroot p P).mp R with U | U
    · apply X;
      simpa only [pos8, show p % 8 = a % 8 from Z.of_dvd ((by decide : 8 ∣ 40).trans H)] using
        (squares p P F).1.mp U
    · apply Y;
      simpa only [pos5, show p % 5 = a % 5 from Z.of_dvd ((by decide : 5 ∣ 40).trans H)] using
        (squares p P F).2.mp U
  · intro V;
    have W : ∃ x y : Bool, good m a x y ∧ (x = true ∨ y = true) := by
      by_cases X : 8 ∣ m <;> by_cases Y : 5 ∣ m
      · have E := not_and.mp (fun h ↦ V ⟨D.mp ⟨X, Y⟩, (S (D.mp ⟨X, Y⟩)).mp h⟩);
        use decide (pos8 a), decide (pos5 a);
        simp only [good, implies_true, and_self, true_and, decide_eq_true_eq]; tauto
      · exact ⟨_, true, ⟨fun _ ↦ rfl, fun h ↦ (Y h).elim⟩, Or.inr rfl⟩
      · exact ⟨true, _, ⟨fun h ↦ (X h).elim, fun _ ↦ rfl⟩, Or.inl rfl⟩
      · exact ⟨true, true, ⟨fun h ↦ (X h).elim, fun h ↦ (Y h).elim⟩, Or.inl rfl⟩
    obtain ⟨x, y, H, T⟩ := W; apply ((inf m a M A x y).mpr H).mono; rintro p ⟨P, F, Z, X, Y⟩;
    exact ⟨P, F, Z, (polyroot p P).mpr (T.imp X.mpr Y.mpr)⟩

end JointQuadraticProgressions
open JointQuadraticProgressions
/-- **Joint root signatures of $X^2+2$ and $X^2-5$ above a reduced progression.**

For primes above five, the two signs record whether $-2$ and $5$ are squares. Above a reduced
class $a$ modulo a positive integer $m$, the first sign is forced exactly when $8\mid m$ and the
second when $5\mid m$. Each compatible pair occurs for infinitely many primes, and accounts for a
fraction $2^{-j}$ of the reduced lifts modulo $\operatorname{lcm}(m,40)$, where $j$ counts the free
signs. The product $(X^2+2)(X^2-5)$ has a root for infinitely many primes in every reduced class
unless $40\mid m$. In that case the missing classes reduce to $7,13,23,37$ modulo forty and the
recurring classes are not closed under multiplication.

Source: Keith Conrad, [*Euclidean Proofs of Dirichlet’s Theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dirichleteuclid.pdf#page=1),
the quadratic examples on p. 1 and the recurring-class definition on pp. 2–3. The simultaneous
counts and the recurring classes for the product are derived here. -/
public theorem joint_quadratic_root_signatures_above_progressions (m : ℕ) (M : 0 < m) :
    let L := m.lcm 40;
    let A (r : ℕ) := decide (r % 8 = 1 ∨ r % 8 = 3);
    let B (r : ℕ) := decide (r % 5 = 1 ∨ r % 5 = 4)
    let S (a : ℕ) :=
      {p : ℕ |
          p.Prime ∧
            5 < p ∧ p ≡ a [MOD m] ∧ ∃ z : ZMod p, (z ^ 2 + 2) * (z ^ 2 - 5) = 0}.Infinite
    (∀ a : ℕ,
        a.Coprime m →
          ∀ x y : Bool,
            let G := (8 ∣ m → A a = x) ∧ (5 ∣ m → B a = y)
            (((Finset.range L).filter
                    (fun r ↦ r.Coprime L ∧ r % m = a % m ∧ A r = x ∧ B r = y)).card =
                if G then
                  L.totient /
                    (m.totient * ((if 8 ∣ m then 1 else 2) * (if 5 ∣ m then 1 else 2)))
                else 0) ∧
              ({p : ℕ |
                    p.Prime ∧
                      5 < p ∧
                        p ≡ a [MOD m] ∧
                          (IsSquare (-2 : ZMod p) ↔ x = true) ∧
                            (IsSquare (5 : ZMod p) ↔ y = true)}.Infinite ↔
                G)) ∧
      (∀ a : ℕ,
          a.Coprime m →
            (S a ↔ ¬(40 ∣ m ∧ (a % 40 = 7 ∨ a % 40 = 13 ∨ a % 40 = 23 ∨ a % 40 = 37)))) ∧
        ((∀ a : ℕ, a.Coprime m → S a) ↔ ¬40 ∣ m) ∧
          (40 ∣ m → ∃ a b : ℕ, a.Coprime m ∧ b.Coprime m ∧ S a ∧ S b ∧ ¬S (a * b)) := by
  intro L A B S; have W (a : ℕ) (h : a.Coprime m) := recurringIff m a M h
  have lift (d : ℕ) (D : d.Coprime 40) (H : 40 ∣ m) : ∃ r : ℕ, r.Coprime m ∧ r ≡ d [MOD 40] := by
    let _ : NeZero m := ⟨M.ne'⟩; let z := ZMod.unitOfCoprime d D;
    obtain ⟨v, V⟩ := ZMod.unitsMap_surjective H z
    use v.val.val; constructor
    · exact (ZMod.isUnit_iff_coprime ..).mp (by simp)
    · apply (ZMod.natCast_eq_natCast_iff ..).mp; rw [← ZMod.coe_unitOfCoprime d D];
      change _ = z.val; rw [← V]; apply Eq.symm; change (ZMod.castHom H (ZMod 40)) v.val = _;
      rw [← ZMod.natCast_zmod_val v.val, map_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt v.val.val_lt]
  refine ⟨?_, W, ?_, ?_⟩
  · intro a h x y; refine ⟨?_, inf m a M h x y⟩; have V := (count m a M h x y).1;
    simpa only [lifts, decide_eq_true_eq, sig, pos8, pos5,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 40), Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 40), A,
      B] using V
  · constructor
    · intro H D; obtain ⟨r, R, E⟩ := lift 7 (by decide) D;
      exact (W r R).mp (H r R) ⟨D, Or.inl (show r % 40 = 7 from E)⟩
    · intro H a R; exact (W a R).mpr (fun h ↦ H h.1)
  · intro H; obtain ⟨r, R, T⟩ := lift 3 (by decide) H;
    obtain ⟨s, S, E⟩ := lift 21 (by decide) H; have P := T.mul E
    refine ⟨r, s, R, S, (W r R).mpr ?_, (W s S).mpr ?_, ?_⟩
    · change r % 40 = 3 % 40 at T; omega
    · change s % 40 = 21 % 40 at E; omega
    · intro Q; apply (W _ (R.mul_left S)).mp Q;
      exact
        ⟨H,
          Or.inr (Or.inr (Or.inl ((show r * s % 40 = 3 * 21 % 40 from P).trans (by decide))))⟩

end MetaMathlibExt
