/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularGroupFreeProduct
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-! # Cusp widths in a nine-letter action of the modular group -/

namespace MetaMathlibExt
open Matrix SpecialLinearGroup Equiv ModularGroup MulAction
open scoped MatrixGroups
private abbrev G :=
  SL(2, ℤ)

private abbrev P :=
  Perm (Fin 9)

private abbrev a : P :=
  Equiv.swap 0 3 * Equiv.swap 1 8 * Equiv.swap 2 6 * Equiv.swap 4 5

private abbrev b : P :=
  ([0, 1, 2] : List (Fin 9)).formPerm * ([3, 4, 5] : List (Fin 9)).formPerm *
    ([6, 7, 8] : List (Fin 9)).formPerm

private abbrev t :=
  a * b

private def cyclicMap {k : ℕ} [NeZero k] (x : P) (H : x ^ k = 1) :
    Multiplicative (ZMod k) →* P
    where
  toFun v := x ^ v.toAdd.val
  map_one' := by change x ^ (0 : ZMod k).val = 1; simp
  map_mul' u
    v := by
    change x ^ (u.toAdd + v.toAdd).val = x ^ u.toAdd.val * x ^ v.toAdd.val;
    rw [ZMod.val_add, ← pow_add]; symm; exact pow_eq_pow_mod _ H

private lemma hom : ∃ f : G →* P, f S = a ∧ f (S * T) = b ∧ f T = t := by
  obtain ⟨e, s, u⟩ := ModularGroup.exists_mulEquiv_freeProduct_quotient_center
  let D (i : Fin 2) := Multiplicative (ZMod (i.val + 2))
  let gen (i : Fin 2) : D i →* P :=
    Fin.cases (cyclicMap (k := 2) a (by decide +kernel))
      (fun j ↦ Fin.cases (cyclicMap (k := 3) b (by decide +kernel)) (fun i ↦ Fin.elim0 i) j) i
  let q := QuotientGroup.mk' (Subgroup.center G); let l := Monoid.CoprodI.lift gen
  let f := l.comp (e.symm.toMonoidHom.comp q)
  have X : f S = a := by
    change l (e.symm (QuotientGroup.mk S)) = a;
    rw [← s, e.symm_apply_apply, Monoid.CoprodI.lift_of]; rfl
  have Y : f (S * T) = b := by
    change l (e.symm (QuotientGroup.mk (S * T))) = b;
    rw [← u, e.symm_apply_apply, Monoid.CoprodI.lift_of]; rfl
  refine ⟨f, X, Y, ?_⟩; rw [map_mul, X] at Y; change _ = a * b;
  rw [← Y, ← mul_assoc, show a * a = 1 by decide +kernel, one_mul]

private lemma trans (f : G →* P) (X : f S = a) (Y : f T = t) :
    ∀ j : Fin 9, ∃ g : G, f g 7 = j := by
  intro j; fin_cases j
  · refine ⟨S * T * T * S * T, ?_⟩; simp only [map_mul, X, Y]; decide +kernel
  · refine ⟨T, ?_⟩; simp only [Y]; decide +kernel
  · refine ⟨T * S * T, ?_⟩; simp only [map_mul, X, Y]; decide +kernel
  · refine ⟨T * T * S * T, ?_⟩; simp only [map_mul, X, Y]; decide +kernel
  · refine ⟨S * T * T * T * S * T, ?_⟩; simp only [map_mul, X, Y]; decide +kernel
  · refine ⟨T * T * T * S * T, ?_⟩; simp only [map_mul, X, Y]; decide +kernel
  · refine ⟨T * T, ?_⟩; simp only [map_mul, Y]; decide +kernel
  · refine ⟨1, ?_⟩; simp only [map_one]; decide +kernel
  · refine ⟨S * T, ?_⟩; simp only [map_mul, X, Y]; decide +kernel

private lemma commGamma (N m n : ℕ) (D : N ∣ m * n) :
    (T ^ m) * (S * T ^ n * S⁻¹) * (T ^ m)⁻¹ * (S * T ^ n * S⁻¹)⁻¹ ∈
      CongruenceSubgroup.Gamma N := by
  let φ := Matrix.SpecialLinearGroup.map (n := Fin 2) (f := Int.castRingHom (ZMod N))
  have pw (k : ℕ) : ((T ^ k : G) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (k : ℤ); 0, 1] := by
    simpa only [zpow_natCast] using ModularGroup.coe_T_zpow (k : ℤ)
  have S' : ((S⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by decide +kernel
  have eq : Commute (φ (T ^ m)) (φ (S * T ^ n * S⁻¹)) := by
    have Z : (m : ZMod N) * n = 0 := by
      rw [← Nat.cast_mul];
      exact (ZMod.natCast_eq_zero_iff ..).mpr D
    change φ (T ^ m) * φ (S * T ^ n * S⁻¹) = φ (S * T ^ n * S⁻¹) * φ (T ^ m);
    rw [← map_mul, ← map_mul]; apply Subtype.ext; ext i j
    change
      (((((T ^ m : G) : Matrix (Fin 2) (Fin 2) ℤ) *
                (((S : G) : Matrix (Fin 2) (Fin 2) ℤ) *
                    ((T ^ n : G) : Matrix (Fin 2) (Fin 2) ℤ) *
                  ((S⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ)))
              i j :
            ℤ) :
          ZMod N) =
        _
    change
      _ =
        ((((((S : G) : Matrix (Fin 2) (Fin 2) ℤ) * ((T ^ n : G) : Matrix (Fin 2) (Fin 2) ℤ) *
                  ((S⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ)) *
                ((T ^ m : G) : Matrix (Fin 2) (Fin 2) ℤ))
              i j :
            ℤ) :
          ZMod N)
    rw [pw, pw, ModularGroup.coe_S, S'];
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Z, mul_comm (n : ZMod N) m]
  change φ _ = 1; rw [map_mul, map_mul, map_mul, map_inv, map_inv, eq.eq]; group

private lemma moves (f : G →* P) (X : f S = a) (Y : f T = t) (e d : ℕ) (D : ¬5 ∣ d) :
    f
        (T ^ (3 * d) * (S * T ^ (5 ^ (e + 1)) * S⁻¹) * (T ^ (3 * d))⁻¹ *
          (S * T ^ (5 ^ (e + 1)) * S⁻¹)⁻¹)
        7 ≠
      7 := by
  have P15 : t ^ 15 = 1 := by decide +kernel
  have mod (k : ℕ) : t ^ k = t ^ (k % 15) := pow_eq_pow_mod _ P15
  have n : ¬3 ∣ 5 ^ (e + 1) := fun h ↦
    (by decide : ¬3 ∣ 5) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  let u : Fin 15 := ⟨(3 * d) % 15, Nat.mod_lt _ (by decide)⟩;
  let v : Fin 15 := ⟨(5 ^ (e + 1)) % 15, Nat.mod_lt _ (by decide)⟩
  have hu : u.val = 3 ∨ u.val = 6 ∨ u.val = 9 ∨ u.val = 12 := by dsimp [u]; omega
  have hv : v.val = 5 ∨ v.val = 10 := by
    have dv : 5 ∣ 5 ^ (e + 1) := dvd_pow_self _ (by omega); dsimp [v]; omega
  simp only [map_mul, map_inv, map_pow, X, Y]; rw [mod (3 * d), mod (5 ^ (e + 1))];
  exact
    (by decide +kernel :
        ∀ (u v : Fin 15),
          (u.val = 3 ∨ u.val = 6 ∨ u.val = 9 ∨ u.val = 12) →
            (v.val = 5 ∨ v.val = 10) →
              (t ^ u.val * (a * t ^ v.val * a⁻¹) * (t ^ u.val)⁻¹ * (a * t ^ v.val * a⁻¹)⁻¹)
                  7 ≠
                7)
      u v hu hv

private abbrev width (j : Fin 9) : ℕ :=
  ![5, 3, 5, 5, 1, 5, 3, 3, 5] j

private def label (f : G →* P) (g : G) : Fin 9 :=
  (f g)⁻¹ 7

private abbrev cusp (g : G) : OnePoint ℚ :=
  Matrix.SpecialLinearGroup.mapGL ℚ g • OnePoint.infty

private lemma infinity (g : G) :
    cusp g = OnePoint.infty ↔ ∃ n : ℤ, g = T ^ n ∨ g = (-1 : G) * T ^ n := by
  have eq : cusp g = OnePoint.infty ↔ g 1 0 = 0 := by
    rw [cusp, OnePoint.smul_infty_eq_self_iff]; change ((g 1 0 : ℤ) : ℚ) = 0 ↔ _;
    exact_mod_cast Iff.rfl
  rw [eq]; constructor
  · intro h; have D := g.property; rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at D
    obtain A | A : g 0 0 = 1 ∨ g 0 0 = -1 :=
      Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left (D ▸ isUnit_one))
    · have B : g 1 1 = 1 := by simpa [A] using D
      refine ⟨g 0 1, Or.inl ?_⟩; apply Subtype.ext; rw [ModularGroup.coe_T_zpow]; ext i j;
      fin_cases i <;> fin_cases j <;> simp [A, B, h]
    · have B : g 1 1 = -1 := by rw [A, neg_one_mul] at D; omega
      refine ⟨-(g 0 1), Or.inr ?_⟩; apply Subtype.ext;
      change
        g.val =
          (-1 : Matrix (Fin 2) (Fin 2) ℤ) * ((T ^ (-(g 0 1)) : G) : Matrix (Fin 2) (Fin 2) ℤ);
      rw [ModularGroup.coe_T_zpow]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, h]
  · rintro ⟨n, rfl | rfl⟩ <;> simp [ModularGroup.coe_T_zpow]

private lemma rOrbit (j k : Fin 9) : (∃ n : ℤ, (t ^ n) j = k) ↔ width j = width k := by
  have ord : t ^ 15 = 1 := by decide +kernel
  constructor
  · rintro ⟨n, rfl⟩; have d := orderOf_dvd_iff_pow_eq_one.mpr ord
    have e : t ^ n = t ^ (n % 15) := by
      rw [← zpow_mod_orderOf t n, ← zpow_mod_orderOf t (n % 15)]; congr 1;
      exact (Int.emod_emod_of_dvd n (by exact_mod_cast d)).symm
    let i : Fin 15 := ⟨(n % 15).toNat, by omega⟩;
    have h : (i.val : ℤ) = n % 15 := by dsimp [i]; omega
    rw [e, ← h, zpow_natCast];
    exact
      (by decide +kernel : ∀ (j : Fin 9) (i : Fin 15), width j = width ((t ^ i.val) j)) j i
  · intro h;
    obtain ⟨i, e⟩ :=
      (by decide +kernel : ∀ j k : Fin 9, width j = width k → ∃ i : Fin 15, (t ^ i.val) j = k)
        j k h;
    exact ⟨i.val, by simpa using e⟩

private lemma widthPeriod (j : Fin 9) (n : ℕ) : (t ^ n) j = j ↔ width j ∣ n := by
  have H : width j ∣ 15 := (by decide : ∀ j, width j ∣ 15) j
  rw [pow_eq_pow_mod n (by decide +kernel : t ^ 15 = 1), ← Nat.dvd_mod_iff H];
  exact
    (by decide +kernel : ∀ (j : Fin 9) (i : Fin 15), (t ^ i.val) j = j ↔ width j ∣ i.val) j
      ⟨n % 15, Nat.mod_lt _ (by decide)⟩

private lemma analyze (f : G →* P) (X : f S = a) (_U : f (S * T) = b) (Y : f T = t) :
    let H := (stabilizer P (7 : Fin 9)).comap f
    H.index = 9 ∧
      (∀ g h : G, (∃ u ∈ H, cusp (u * g) = cusp h) ↔ width (label f g) = width (label f h)) ∧
        (∀ g n, g * T ^ n * g⁻¹ ∈ H ↔ width (label f g) ∣ n) ∧
          (∀ k : Fin 9, ∃ g, width (label f g) = width k) ∧
            ∀ N > 0,
              ∃ e d : ℕ,
                N = 5 ^ e * d ∧
                  ¬5 ∣ d ∧
                    let c :=
                      T ^ (3 * d) * (S * T ^ (5 ^ (e + 1)) * S⁻¹) * (T ^ (3 * d))⁻¹ *
                        (S * T ^ (5 ^ (e + 1)) * S⁻¹)⁻¹
                    c ∈ CongruenceSubgroup.Gamma N ∧ c ∉ H := by
  intro H; let action : MulAction G (Fin 9) := MulAction.compHom _ f
  have pre : MulAction.IsPretransitive G (Fin 9) :=
    ⟨fun j k ↦ by
      obtain ⟨u, A⟩ := trans f X Y j; obtain ⟨v, B⟩ := trans f X Y k;
      exact
        ⟨v * u⁻¹, by
          change f (v * u⁻¹) j = k;
          rw [map_mul, map_inv, Perm.mul_apply, ← A,
            show (f u)⁻¹ ((f u) 7) = 7 from (f u).symm_apply_apply _, B]⟩⟩
  have idx : H.index = 9 := by
    change (stabilizer G (7 : Fin 9)).index = _;
    rw [index_stabilizer_of_transitive, Nat.card_fin]
  have tr (g h : G) : cusp (g * h) = mapGL ℚ g • cusp h := by simp [cusp, mul_smul]
  have minus : f (-1) = 1 := by
    rw [← show S ^ 2 = (-1 : G) by decide +kernel, map_pow, X];
    decide +kernel
  have mem (u : G) : u ∈ H ↔ f u 7 = 7 := Iff.rfl
  refine ⟨idx, ?_, ?_, ?_, ?_⟩
  · intro g h; rw [← rOrbit]; constructor
    · rintro ⟨u, V, E⟩;
      have C : cusp (h⁻¹ * (u * g)) = OnePoint.infty := by
        rw [tr, E, ← tr, inv_mul_cancel];
        simp [cusp]
      obtain ⟨n, N | N⟩ := (infinity _).mp C
      all_goals
        have W := congrArg f N;
        simp only [map_mul, map_inv, map_zpow, Y, minus, one_mul] at W
      all_goals use n; change (t ^ n) ((f g)⁻¹ 7) = (f h)⁻¹ 7
      all_goals
        have B := congrArg (fun p : P ↦ p ((f g)⁻¹ 7)) W;
        simp only [Perm.mul_apply, show (f g) ((f g)⁻¹ 7) = 7 from (f g).apply_symm_apply _,
          (mem u).mp V] at B;
        exact B.symm
    · rintro ⟨n, N⟩; let u := h * T ^ n * g⁻¹; refine ⟨u, (mem _).mpr ?_, ?_⟩
      · change f (h * T ^ n * g⁻¹) 7 = 7;
        simp only [map_mul, map_inv, map_zpow, Y, Perm.mul_apply];
        change (f h) ((t ^ n) (label f g)) = 7; rw [N]; exact (f h).apply_symm_apply _
      · have Z : u * g = h * T ^ n := by dsimp [u]; group
        rw [Z, tr, (infinity _).mpr ⟨n, Or.inl rfl⟩]
  · intro g n;
    rw [mem, map_mul, map_mul, map_inv, map_pow, Y, Perm.mul_apply, Perm.mul_apply];
    change (f g) ((t ^ n) (label f g)) = 7 ↔ _; rw [← Equiv.eq_symm_apply];
    exact widthPeriod ..
  · intro k; obtain ⟨g, H⟩ := trans f X Y k; exact ⟨g⁻¹, by simp [label, H]⟩
  · intro N P;
    obtain ⟨e, d, free, D⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) 5 (by decide);
    refine ⟨e, d, D, free, commGamma _ _ _ ⟨15, ?_⟩, moves f X Y e d free⟩; rw [D, pow_succ];
    ring

/-- **Cusp widths and all-level noncongruence for a nine-letter modular action.**
Map the standard generators $S$ and $ST$ to $(14)(29)(37)(56)$ and $(123)(456)(789)$.
The inverse image of the stabilizer of letter 8 has index nine. Its three cusp classes
have widths 1, 3 and 5. For $N=5^ed$ with $5∤d$, the commutator of $T^{3d}$ and
$ST^{5^{e+1}}S^{-1}$ is in the principal subgroup of level $N$ but moves letter 8.
Thus no positive principal level is contained in the point stabilizer.

Source: K. Conrad, [*SL₂(ℤ)*](https://kconrad.math.uconn.edu/blurbs/grouptheory/SL%282%2CZ%29.pdf),
Example 4.4 and the paragraph following Remark 4.5, p. 13. The widths, the point stabilizer
and the explicit commutator witnesses are derived here. -/
public theorem
  cusp_widths_and_explicit_noncongruence_witnesses_for_conrads_nine_letter_action :
    ∃ f : SL(2, ℤ) →* Equiv.Perm (Fin 9),
      let a := Equiv.swap (0 : Fin 9) 3 * Equiv.swap 1 8 * Equiv.swap 2 6 * Equiv.swap 4 5
      let b :=
        ([0, 1, 2] : List (Fin 9)).formPerm * ([3, 4, 5] : List (Fin 9)).formPerm *
          ([6, 7, 8] : List (Fin 9)).formPerm
      let w : Fin 9 → ℕ := ![5, 3, 5, 5, 1, 5, 3, 3, 5];
      let W (g : SL(2, ℤ)) := w ((f g)⁻¹ 7)
      let c (g : SL(2, ℤ)) := mapGL ℚ g • (OnePoint.infty : OnePoint ℚ)
      let H := (MulAction.stabilizer (Equiv.Perm (Fin 9)) (7 : Fin 9)).comap f
      f S = a ∧
        f (S * T) = b ∧
          f T = a * b ∧
            H.index = 9 ∧
              Set.range W = ({ 1, 3, 5 } : Set ℕ) ∧
                (∀ z : OnePoint ℚ, ∃ g, c g = z) ∧
                  (∀ g h, (∃ u ∈ H, c (u * g) = c h) ↔ W g = W h) ∧
                    (∀ g (n : ℕ), g * T ^ n * g⁻¹ ∈ H ↔ W g ∣ n) ∧
                      ∀ N > 0,
                        ∃ e d : ℕ,
                          N = 5 ^ e * d ∧
                            ¬5 ∣ d ∧
                              let B :=
                                T ^ (3 * d) * (S * T ^ (5 ^ (e + 1)) * S⁻¹) *
                                    (T ^ (3 * d))⁻¹ *
                                  (S * T ^ (5 ^ (e + 1)) * S⁻¹)⁻¹
                              B ∈ CongruenceSubgroup.Gamma N ∧ B ∉ H := by
  obtain ⟨f, X, U, Y⟩ := hom; refine ⟨f, ?_⟩; intro _ _ w W c H
  obtain ⟨index, C, P, L, N⟩ := analyze f X U Y
  refine ⟨X, U, Y, index, ?_, fun z ↦ OnePoint.exists_mem_SL2 ℤ z, C, P, N⟩
  ext z; constructor
  · rintro ⟨g, rfl⟩;
    exact (by decide : ∀ n : Fin 9, width n = 1 ∨ width n = 3 ∨ width n = 5) ((f g)⁻¹ 7)
  · rintro (rfl | rfl | h)
    · exact L 4
    · exact L 1
    · obtain rfl := Set.mem_singleton_iff.mp h; exact L 0

end MetaMathlibExt
