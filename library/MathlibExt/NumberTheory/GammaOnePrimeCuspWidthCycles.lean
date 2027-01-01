/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CongruenceSubgroupReduction
public import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Tactic

/-!
# The cusp widths of the prime-level marked-point modular group

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §2, Exercise 2.24.
-/
open Matrix Matrix.SpecialLinearGroup OnePoint ModularGroup
open scoped MatrixGroups
namespace CongruenceSubgroup
private abbrev G :=
  SL(2, ℤ)

private noncomputable abbrev cusp (g : G) : OnePoint ℝ :=
  mapGL ℝ g • ∞

variable {p : ℕ} [Fact p.Prime]

private abbrev F (p : ℕ) :=
  ZMod p

private abbrev row (p : ℕ) (g : G) : F p × F p :=
  (g 1 0, g 1 1)

private abbrev signed {A : Type*} [Neg A] (a b : A) :=
  a = b ∨ a = -b

private lemma detR (g : G) :
    (g 0 0 : F p) * (g 1 1 : F p) - (g 0 1 : F p) * (g 1 0 : F p) = 1 := by
  have e := congrArg (fun z : ℤ => (z : F p)) g.det_coe
  simpa only [det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_one] using e

private lemma rowNZ (g : G) (h : (row p g).1 = 0) : (row p g).2 ≠ 0 := by
  intro k
  have v := detR (p := p) g; change (g 1 0 : F p) = 0 at h; change (g 1 1 : F p) = 0 at k
  rw [h, k] at v; simp at v

private lemma rowSur (c d : F p) (h : c ≠ 0 ∨ d ≠ 0) : ∃ g : G, row p g = (c, d) := by
  have lift (M : SL(2, F p)) : ∃ g : G, row p g = (M 1 0, M 1 1) := by
    obtain ⟨g, _, e⟩ :=
      exists_mem_Gamma_map_eq_of_not_dvd 1 p (Fact.out : p.Prime).not_dvd_one M
    exact ⟨g, congrArg (fun u : SL(2, F p) => (u 1 0, u 1 1)) e⟩
  rcases h with hc | hd
  · exact lift ⟨!![0, -c⁻¹; c, d], by simp [det_fin_two, hc]⟩
  · exact lift ⟨!![d⁻¹, 0; c, d], by simp [det_fin_two, hd]⟩

private lemma rowEq (g k : G) : (∃ h ∈ Gamma1 p, k = h * g) ↔ row p k = row p g := by
  constructor
  · rintro ⟨h, hg, rfl⟩; obtain ⟨_, d, c⟩ := (Gamma1_mem ..).mp hg
    apply Prod.ext <;>
      simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul,
        c, d, zero_mul, one_mul, zero_add]
  · intro eq; have c := congrArg Prod.fst eq; have d := congrArg Prod.snd eq
    change (k 1 0 : F p) = (g 1 0 : F p) at c; change (k 1 1 : F p) = (g 1 1 : F p) at d
    refine ⟨k * g⁻¹, (Gamma1_mem ..).mpr ?_, by group⟩
    simp only [coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg]
    constructor
    · have de := detR (p := p) k; rw [c, d] at de; linear_combination de
    · rw [c, d]; constructor
      · linear_combination detR (p := p) g
      · ring

private lemma rowNeg (g : G) : row p (-g) = -row p g := by ext <;> simp [row, coe_neg]

private lemma rowQuot (g k : G) :
    (∃ h ∈ (Gamma1 p).adjoinNegOne, k = h * g) ↔ signed (row p k) (row p g) := by
  constructor
  · rintro ⟨h, hg, rfl⟩; rcases (Subgroup.mem_adjoinNegOne_iff.mp hg) with v | v
    · left; exact (rowEq ..).mp ⟨h, v, rfl⟩
    · right; have e := (rowEq (p := p) g (-(h * g))).mp ⟨-h, v, by rw [neg_mul]⟩
      rw [rowNeg] at e; exact neg_eq_iff_eq_neg.mp e
  · rintro (e | e)
    · obtain ⟨h, hg, eq⟩ := (rowEq ..).mpr e
      exact ⟨h, Subgroup.mem_adjoinNegOne_iff.mpr (Or.inl hg), eq⟩
    · have en : row p (-k) = row p g := by rw [rowNeg, e, neg_neg]
      obtain ⟨h, hg, eq⟩ := (rowEq ..).mpr en
      exact
        ⟨-h, Subgroup.mem_adjoinNegOne_iff.mpr (Or.inr (by simpa using hg)), by
          rw [neg_mul, ← eq, neg_neg]⟩

private lemma move (g : G) (n : ℤ) :
    row p (g * T ^ n) = ((row p g).1, (row p g).1 * (n : F p) + (row p g).2) := by
  ext <;> simp [coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

private lemma stab (g : G) : cusp g = ∞ ↔ ∃ n : ℤ, g = T ^ n ∨ g = -(T ^ n) := by
  rw [cusp, smul_infty_eq_self_iff]; change ((g 1 0 : ℤ) : ℝ) = 0 ↔ _
  rw [Int.cast_eq_zero]; constructor
  · intro c; have h := g.det_coe; rw [det_fin_two, c, mul_zero, sub_zero] at h
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨a, d⟩ | ⟨a, d⟩
    · refine ⟨g 0 1, Or.inl ?_⟩; ext i j
      fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, a, c, d]
    · refine ⟨-g 0 1, Or.inr ?_⟩; ext i j
      fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, a, c, d, coe_neg]
  · rintro ⟨n, rfl | rfl⟩ <;> simp [coe_T_zpow, coe_neg]

private lemma cuspEq (g k : G) :
    (∃ h ∈ Gamma1 p, mapGL ℝ h • cusp g = cusp k) ↔
      ∃ n : ℤ, signed (row p k) (row p (g * T ^ n)) := by
  constructor
  · rintro ⟨h, hg, e⟩; let a := k⁻¹ * h * g
    have v : cusp a = ∞ := by
      change (mapGL ℝ (k⁻¹ * h * g)) • ∞ = _
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul]
      change (mapGL ℝ k)⁻¹ • (mapGL ℝ h • cusp g) = _; rw [e]; exact inv_smul_smul _ _
    obtain ⟨n, u | u⟩ := (stab a).mp v
    · refine ⟨-n, (rowQuot ..).mp ⟨h, Subgroup.mem_adjoinNegOne_iff.mpr (Or.inl hg), ?_⟩⟩
      change k⁻¹ * h * g = T ^ n at u; rw [_root_.zpow_neg, ← u]; group
    · refine
        ⟨-n,
          (rowQuot ..).mp
            ⟨-h, Subgroup.mem_adjoinNegOne_iff.mpr (Or.inr (by simpa using hg)), ?_⟩⟩
      change k⁻¹ * h * g = -(T ^ n) at u; rw [_root_.zpow_neg]
      have e' : k⁻¹ * (-h) * g = T ^ n := by rw [mul_neg, neg_mul, u, neg_neg]
      rw [← e']; group
  · rintro ⟨n, e⟩; obtain ⟨h, hg, hk⟩ := (rowQuot ..).mpr e
    have st := (stab (T ^ n)).mpr ⟨n, Or.inl rfl⟩
    have calcC : mapGL ℝ h • cusp g = cusp k := by
      rw [hk]
      change _ = (mapGL ℝ (h * (g * T ^ n))) • ∞
      rw [map_mul, map_mul, mul_smul, mul_smul]
      rw [← show cusp (T ^ n) = (mapGL ℝ (T ^ n)) • ∞ from rfl, st]
    rcases Subgroup.mem_adjoinNegOne_iff.mp hg with h1 | h1
    · exact ⟨h, h1, calcC⟩
    · exact
        ⟨-h, h1, by
          rw [show mapGL ℝ (-h) = -(mapGL ℝ h) by
              ext i j
              change ((-(h i j) : ℤ) : ℝ) = -((h i j : ℤ) : ℝ); push_cast; rfl,
            OnePoint.neg_smul]
          exact calcC⟩

private abbrev m (p : ℕ) :=
  p / 2

private noncomputable abbrev least (x : F p) :=
  min x.val (-x).val

private lemma least_eq {x y : F p} : least x = least y ↔ signed x y := by
  constructor
  · intro e
    rcases le_total x.val (-x).val with a | a <;>
          rcases le_total y.val (-y).val with b | b <;>
        dsimp only [least] at e <;>
      first
      | rw [min_eq_left a, min_eq_left b] at e; exact Or.inl (ZMod.val_injective p e)
      | rw [min_eq_left a, min_eq_right b] at e; exact Or.inr (ZMod.val_injective p e)
      | rw [min_eq_right a, min_eq_left b] at e
        exact Or.inr (neg_eq_iff_eq_neg.mp (ZMod.val_injective p e))
      | rw [min_eq_right a, min_eq_right b] at e
        exact Or.inl (neg_inj.mp (ZMod.val_injective p e))
  · rintro (rfl | rfl)
    · rfl
    · simp [least, min_comm]

private lemma limits {x : F p} (nz : x ≠ 0) : 0 < least x ∧ least x ≤ m p := by
  have v := x.val_lt
  have ne : x.val ≠ 0 := fun e => nz (ZMod.val_injective p (by simpa using e))
  dsimp [least, m]; rw [ZMod.neg_val, ite_eq_right nz]; omega

private noncomputable def label (x : F p) (nz : x ≠ 0) : Fin (m p) :=
  ⟨least x - 1, by have h := limits nz; omega⟩

private lemma same {x y : F p} (nx : x ≠ 0) (ny : y ≠ 0) :
    label x nx = label y ny ↔ signed x y := by
  rw [← least_eq, Fin.ext_iff]
  change least x - 1 = least y - 1 ↔ _; have xx := limits nx; have yy := limits ny; omega

private lemma labelSur (i : Fin (m p)) : ∃ x : F p, ∃ nx : x ≠ 0, label x nx = i := by
  have ii := i.isLt; dsimp only [m] at ii; let k := i.val + 1
  have kp : k < p := by dsimp [k]; omega
  let x : F p := k; have value : x.val = k := ZMod.val_natCast_of_lt kp
  have nz : x ≠ 0 := fun h => by rw [h, ZMod.val_zero] at value; dsimp [k] at value; omega
  refine ⟨x, nz, Fin.ext ?_⟩; change least x - 1 = i.val; dsimp only [least]
  rw [ZMod.neg_val, ite_eq_right nz, value, min_eq_left (by dsimp [k]; omega)]; omega

private noncomputable def key (p : ℕ) [Fact p.Prime] (g : G) : Bool × Fin (m p) :=
  if h : (row p g).1 = 0 then (false, label _ (rowNZ g h)) else (true, label _ h)

private lemma keySur : Function.Surjective (key p) := by
  rintro ⟨b, i⟩
  obtain ⟨x, n, e⟩ := labelSur (p := p) i
  cases b with
  | false =>
    obtain ⟨g, eq⟩ := rowSur 0 x (Or.inr n)
    exact
      ⟨g, by
        rw [key, dite_eq_left (show (row p g).1 = 0 from congrArg Prod.fst eq)]
        congr 1; apply Fin.ext; change least (row p g).2 - 1 = _; rw [eq]
        exact congrArg Fin.val e⟩
  | true =>
    obtain ⟨g, eq⟩ := rowSur x 0 (Or.inl n)
    exact
      ⟨g, by
        have ne : (row p g).1 ≠ 0 := (congrArg Prod.fst eq).trans_ne n
        rw [key, dite_eq_right ne]; congr 1; apply Fin.ext
        change least (row p g).1 - 1 = _; rw [eq]; exact congrArg Fin.val e⟩

private lemma cycle (g k : G) :
    (∃ n : ℤ, signed (row p k) (row p (g * T ^ n))) ↔ key p k = key p g := by
  let c := (row p g).1; let d := (row p g).2; let x := (row p k).1; let y := (row p k).2
  simp only [move]
  change (∃ n : ℤ, (x, y) = (c, c * n + d) ∨ (x, y) = -(c, c * n + d)) ↔ _
  by_cases cg : c = 0 <;> by_cases xk : x = 0
  · rw [key, key, dite_eq_left xk, dite_eq_left cg]
    simp only [cg, xk, zero_mul, zero_add, Prod.neg_mk, neg_zero, Prod.mk.injEq, true_and,
      exists_const, Prod.mk.injEq, true_and]
    exact (same ..).symm
  · rw [key, key, dite_eq_right xk, dite_eq_left cg]; simp [cg, xk]
  · rw [key, key, dite_eq_left xk, dite_eq_right cg]; simp [cg, xk, Ne.symm cg]
  · rw [key, key, dite_eq_right xk, dite_eq_right cg]
    simp only [Prod.neg_mk, Prod.mk.injEq, true_and, same]; constructor
    · rintro ⟨n, e | e⟩
      · exact Or.inl e.1
      · exact Or.inr e.1
    · rintro (h | h)
      · let v := (y - d) / c; refine ⟨v.val, Or.inl ⟨h, ?_⟩⟩
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; dsimp [v]; field_simp; ring
      · let v := (-y - d) / c; refine ⟨v.val, Or.inr ⟨h, ?_⟩⟩
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; dsimp [v]; field_simp; ring

private lemma period (hp : 5 ≤ p) (g : G) (n : ℕ) :
    signed (row p (g * T ^ (n : ℤ))) (row p g) ↔ (if (row p g).1 = 0 then 1 else p) ∣ n := by
  rw [move]; let c := (row p g).1; let d := (row p g).2
  change
    (c, c * (n : ℤ) + d) = (c, d) ∨ (c, c * (n : ℤ) + d) = -(c, d) ↔
      (if c = 0 then 1 else p) ∣ n
  by_cases h : c = 0
  · simp [h]
  · have two : (2 : F p) ≠ 0 := fun e => by
      have dv := (ZMod.natCast_eq_zero_iff 2 p).mp e
      have := Nat.le_of_dvd (by decide : 0 < 2) dv; omega
    have ne : c ≠ -c := fun e => mul_ne_zero two h (by linear_combination e)
    simp [h, ne, ZMod.natCast_eq_zero_iff]

private abbrev Sheet (p : ℕ) :=
  Fin (m p) ⊕ (Fin (m p) × F p)

private noncomputable def sheet (p : ℕ) [Fact p.Prime] (g : G) : Sheet p :=
  let c := (row p g).1
  let d := (row p g).2
  if h : c = 0 then .inl (label d (rowNZ g h)) else .inr (label c h, d / c)

private lemma sheetEq (g k : G) : sheet p k = sheet p g ↔ signed (row p k) (row p g) := by
  let c := (row p g).1; let d := (row p g).2; let x := (row p k).1; let y := (row p k).2
  change _ ↔ (x, y) = (c, d) ∨ (x, y) = -(c, d); dsimp only [sheet]
  by_cases cg : c = 0 <;> by_cases xk : x = 0
  · rw [dite_eq_left xk, dite_eq_left cg]
    simp only [Sum.inl.injEq, same, Prod.neg_mk, Prod.mk.injEq, xk, cg, neg_zero,
      true_and]
    rfl
  · rw [dite_eq_right xk, dite_eq_left cg]; simp [cg, xk]
  · rw [dite_eq_left xk, dite_eq_right cg]; simp [xk, cg, Ne.symm cg]
  · rw [dite_eq_right xk, dite_eq_right cg]
    simp only [Sum.inr.injEq, Prod.mk.injEq, same, Prod.neg_mk]
    change ((x = c ∨ x = -c) ∧ y / x = d / c) ↔ ((x = c ∧ y = d) ∨ (x = -c ∧ y = -d))
    constructor
    · rintro ⟨h | h, e⟩
      · left; refine ⟨h, ?_⟩; rw [h] at e; exact (div_left_inj₀ cg).mp e
      · right; refine ⟨h, ?_⟩; rw [h, div_neg, ← neg_div] at e
        exact neg_eq_iff_eq_neg.mp ((div_left_inj₀ cg).mp e)
    · rintro (⟨h, e⟩ | ⟨h, e⟩) <;> simp [h, e]

private lemma sheetSur : Function.Surjective (sheet p) := by
  rintro (i | ⟨i, t⟩)
  · obtain ⟨x, n, e⟩ := labelSur (p := p) i; obtain ⟨g, q⟩ := rowSur 0 x (Or.inr n)
    refine ⟨g, ?_⟩
    rw [sheet, dite_eq_left (show (row p g).1 = 0 from congrArg Prod.fst q)]; congr 1
    apply Fin.ext; change least (row p g).2 - 1 = _; rw [q]; exact congrArg Fin.val e
  · obtain ⟨x, n, e⟩ := labelSur (p := p) i; obtain ⟨g, q⟩ := rowSur x (t * x) (Or.inl n)
    refine ⟨g, ?_⟩; rw [sheet, dite_eq_right ((congrArg Prod.fst q).trans_ne n)]; congr 1
    apply Prod.ext
    · apply Fin.ext; change least (row p g).1 - 1 = _; rw [q]; exact congrArg Fin.val e
    · change (row p g).2 / (row p g).1 = t; rw [q]; exact mul_div_cancel_right₀ t n

private lemma idx : (Gamma1 p).adjoinNegOne.index = m p + m p * p := by
  classical
  let S := (Gamma1 p).adjoinNegOne
  have eq (a b : G) : a⁻¹ * b ∈ S ↔ sheet p a⁻¹ = sheet p b⁻¹ := by
    rw [sheetEq, ← rowQuot]; constructor
    · intro h; exact ⟨a⁻¹ * b, h, by group⟩
    · rintro ⟨h, hh, e⟩; rw [e]; simpa [S, mul_assoc] using hh
  let L : (G ⧸ S) → Sheet p :=
    Quotient.lift (fun g : G => sheet p g⁻¹)
      (fun a b h => (eq a b).mp (QuotientGroup.leftRel_apply.mp h))
  have bij : Function.Bijective L := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ e
      exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((eq a b).mpr e))
    · intro t; obtain ⟨g, e⟩ := sheetSur t
      exact ⟨(g⁻¹ : G), by change sheet p g⁻¹⁻¹ = _; rw [inv_inv, e]⟩
  rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective L bij)]
  simp [Sheet, Nat.card_eq_fintype_card, ZMod.card]

/-- **The two cusp-width families of $\Gamma_1(p)$.**
Let $p\ge5$ be prime. The cosets of $\pm\Gamma_1(p)$ in $\mathrm{SL}_2(\mathbb Z)$ correspond to the
nonzero bottom rows $\pm(c,d)$ modulo $p$. Translation by $T$ fixes those with $c=0$, and for
$c\ne0$ it moves $d$ through all residues, with period $p$. Hence $\Gamma_1(p)$ has $(p-1)/2$ cusps
of width $1$ and $(p-1)/2$ of width $p$, and the widths sum to the index $(p^2-1)/2$ of
$\pm\Gamma_1(p)$ in $\mathrm{SL}_2(\mathbb Z)$, the projective index.

Source: J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §2, Exercise 2.24 and
footnote 11, p. 39. The calculation for $\Gamma_1(p)$ is derived from the orbit
argument, without assuming the subgroup is normal.
-/
public theorem gamma_one_prime_cusp_widths_from_signed_row_cycles (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) :
    let H := Gamma1 p
    let r (g : SL(2, ℤ)) : ZMod p × ZMod p := (g 1 0, g 1 1)
    let c (g : SL(2, ℤ)) := mapGL ℝ g • (∞ : OnePoint ℝ)
    (∀ x : OnePoint ℝ, x ∈ Set.range (OnePoint.map ((↑) : ℚ → ℝ)) ↔ ∃ g, x = c g) ∧
      (∀ a b : ZMod p, a ≠ 0 ∨ b ≠ 0 → ∃ g, r g = (a, b)) ∧
        (∀ g, r g ≠ (0, 0)) ∧
          (∀ g k, (∃ h ∈ H.adjoinNegOne, k = h * g) ↔ r k = r g ∨ r k = -r g) ∧
            (∀ g (n : ℤ), r (g * T ^ n) = ((r g).1, (r g).1 * n + (r g).2)) ∧
              ∃ L : SL(2, ℤ) → Bool × Fin (p / 2),
                Function.Surjective L ∧
                  (∀ g, (L g).1 = false ↔ (r g).1 = 0) ∧
                    (∀ g k, (∃ h ∈ H, mapGL ℝ h • c g = c k) ↔ L k = L g) ∧
                      (∀ g (n : ℕ),
                          (∃ h ∈ H.adjoinNegOne, g * T ^ (n : ℤ) = h * g) ↔
                            (if (r g).1 = 0 then 1 else p) ∣ n) ∧
                        H.adjoinNegOne.index = (p / 2) + (p / 2) * p ∧
                          H.adjoinNegOne.index = (p ^ 2 - 1) / 2 := by
  intro H r c
  refine
    ⟨fun x => isCusp_SL2Z_iff.symm.trans isCusp_SL2Z_iff', fun _ _ e => rowSur _ _ e,
      fun g e => rowNZ g (congrArg Prod.fst e) (congrArg Prod.snd e), rowQuot, move,
      key p, keySur, ?_, fun g k => (cuspEq g k).trans (cycle g k), fun g n =>
      (rowQuot g _).trans (period hp g n), idx, ?_⟩
  · intro g; dsimp [key]; split <;> simp_all [r]
  · rw [idx]
    obtain ⟨v, e⟩ := (Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega : p ≠ 2))
    change p = 2 * v + 1 at e; dsimp [m]; rw [e]
    have k : (2 * v + 1) ^ 2 = 2 * (v + v * (2 * v + 1)) + 1 := by ring
    rw [k, show (2 * v + 1) / 2 = v by omega]; omega


end CongruenceSubgroup
