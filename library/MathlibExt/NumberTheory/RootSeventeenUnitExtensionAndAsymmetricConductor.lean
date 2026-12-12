/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.TwoFormula
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# A real quadratic unit and its asymmetric conductor
-/

namespace NumberField
open Polynomial Module IntermediateField Complex
open scoped IntermediateField
private noncomputable abbrev pol (R : Type*) [CommRing R] : R[X] :=
  X ^ 4 - 8 * X ^ 2 - 1

private lemma ir : Irreducible (pol ℚ) := by
  let B := ZMod 3; let x : B[X] := X; let f := pol B; let g := x ^ 4 - x ^ 2 - 1
  have c : (3 : B[X]) = 0 := CharP.cast_eq_zero _ 3
  have product : x ^ 8 + 1 = f * g := by
    dsimp [f, pol, g, x]
    linear_combination (3 * X ^ 6 - 2 * X ^ 4 - 3 * X ^ 2) * c
  have dg : f.natDegree = 4 := by dsimp [f, pol]; compute_degree!
  have iff :=
    Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (f := f) (by omega)
  have irr : Irreducible f := by
    rw [iff, dg, Nat.card_zmod]; constructor
    · let y := x ^ 8
      refine
        ⟨g *
            (x * (y ^ 9 - y ^ 8 + y ^ 7 - y ^ 6 + y ^ 5 - y ^ 4 + y ^ 3 - y ^ 2 + y - 1)),
          ?_⟩
      change x ^ 81 - x = f * (g * _); rw [← mul_assoc, ← product]; dsimp [y]; ring
    · have cp : IsCoprime f x := ⟨-1, x ^ 3 - 8 * x, by dsimp [f, pol, x]; ring⟩
      have c8 : IsCoprime f (x ^ 8 - 1) := ⟨-g, 1, by linear_combination product - c⟩
      have big : IsCoprime f (x ^ 9 - x) := by
        rw [show x ^ 9 - x = x * (x ^ 8 - 1) by ring]; exact cp.mul_right c8
      intro m dm nm; have le := Nat.le_of_dvd (by decide : 0 < 4) dm
      have hm : m = 1 ∨ m = 2 := by interval_cases m <;> norm_num at *
      rcases hm with rfl | rfl
      · exact
          big.of_isCoprime_of_dvd_right
            ⟨x ^ 6 + x ^ 4 + x ^ 2 + 1, by change x ^ 9 - x = (x ^ 3 - x) * _; ring⟩
      · exact big
  have mon : (pol ℤ).Monic := by dsimp [pol]; monicity!
  have h :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom B) (pol ℤ) mon
      (by simpa [pol, map_ofNat] using irr)
  simpa [pol, map_ofNat] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h

private lemma dyadic :
    ∃ s : ℤ_[2],
      s ^ 2 = 17 ∧
        PadicInt.toZModPow 3 s = 1 ∧
          PadicInt.toZModPow 3 (-s) = 7 ∧ (∀ t : ℤ_[2], t ^ 2 = 17 ↔ t = s ∨ t = -s) := by
  let π : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  obtain ⟨u, hu⟩ :=
    PadicInt.isSquare_of_toZModPow_three_eq_one (w := (17 : ℤ_[2]))
      (by rw [map_ofNat]; decide)
  have sq : u ^ 2 = 17 := by rw [sq, ← hu]
  let d : ZMod 32 →+* ZMod 8 := ZMod.castHom (by decide : 8 ∣ 32) _
  let φ : ℤ_[2] →+* ZMod 32 := PadicInt.toZModPow 5
  have comp : ∀ t : ℤ_[2], d (φ t) = π t := by
    intro t
    exact
      DFunLike.congr_fun
        (PadicInt.zmod_cast_comp_toZModPow (p := 2) 3 5 (show 3 ≤ 5 by decide)) t
  have rem := congrArg φ sq; rw [map_pow, map_ofNat] at rem
  have vals : π u = 1 ∨ π u = 7 := by
    rw [← comp]
    exact (by decide +kernel : ∀ r : ZMod 32, r ^ 2 = 17 → d r = 1 ∨ d r = 7) _ rem
  have build (r : ℤ_[2]) (er : r ^ 2 = 17) (red : π r = 1) :
    r ^ 2 = 17 ∧ π r = 1 ∧ π (-r) = 7 ∧ (∀ t : ℤ_[2], t ^ 2 = 17 ↔ t = r ∨ t = -r) := by
    refine ⟨er, red, by rw [map_neg, red]; decide, ?_⟩; intro t
    rw [← er, sq_eq_sq_iff_eq_or_eq_neg]
  rcases vals with a | b
  · exact ⟨u, build _ sq a⟩
  · exact ⟨-u, build _ (by rwa [even_two.neg_pow]) (by rw [map_neg, b]; decide)⟩

private noncomputable def toQ (u : ℤ_[2]ˣ) : ℚ_[2]ˣ :=
  Units.map (algebraMap ℤ_[2] ℚ_[2]).toMonoidHom u

private lemma dyadicSymbol {s : ℤ_[2]} (sq : s ^ 2 = 17)
    (one : PadicInt.toZModPow 3 s = 1) :
    ∃ P M : ℤ_[2]ˣ,
      (P : ℤ_[2]) = 4 + s ∧
        (M : ℤ_[2]) = 4 - s ∧
          (∀ u : ℤ_[2]ˣ,
            padicHilbertSymbol 2 (toQ P) (toQ u) = 1 ∧
              padicHilbertSymbol 2 (toQ M) (toQ u) =
                (if (PadicInt.toZModPow 3 (u : ℤ_[2])).val % 4 = 1 then 1 else -1)) := by
  let π : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have eq : (4 + s) * (4 - s) = -1 := by linear_combination -sq
  have unit : IsUnit ((4 + s) * (4 - s)) := eq ▸ isUnit_neg_one
  let P : ℤ_[2]ˣ :=
    ⟨4 + s, -(4 - s), by rw [mul_neg, eq, neg_neg], by
      rw [neg_mul, mul_comm, eq, neg_neg]⟩
  let M : ℤ_[2]ˣ :=
    ⟨4 - s, -(4 + s), by rw [mul_neg, mul_comm, eq, neg_neg], by
      rw [neg_mul, eq, neg_neg]⟩
  have p : (P : ℤ_[2]) = 4 + s := rfl; have m : (M : ℤ_[2]) = 4 - s := rfl
  have rp : π P = 5 := by rw [p, map_add, map_ofNat, one]; decide
  have rm : π M = 3 := by rw [m, map_sub, map_ofNat, one]; decide
  refine ⟨P, M, p, m, ?_⟩; intro u; have odd : IsUnit (π u) := u.isUnit.map π
  have calcS (v : ℤ_[2]ˣ) :
    padicHilbertSymbol 2 (toQ v) (toQ u) =
      (-1 : ℤ) ^ (((π v).val - 1) / 2 * (((π u).val - 1) / 2)) := by
    simpa only [Int.natAbs_zero, zero_mul, add_zero] using
      padicHilbertSymbol.eq_formula_two (toQ v) (toQ u) 0 0 v u (by simp [toQ])
        (by simp [toQ])
  rw [calcS, calcS, rp, rm]
  exact
    (by decide +kernel :
        ∀ t : (ZMod 8)ˣ,
          (-1 : ℤ) ^ (((5 : ZMod 8).val - 1) / 2 * ((t.val.val - 1) / 2)) = 1 ∧
            (-1 : ℤ) ^ (((3 : ZMod 8).val - 1) / 2 * ((t.val.val - 1) / 2)) =
              (if t.val.val % 4 = 1 then 1 else -1))
      odd.unit

private abbrev Dih :=
  DihedralGroup 4

private def move : Dih → Fin 4 → Fin 4
  | .r k, i => (Fin.ofNat 4 k.val) + i
  | .sr k, i => -(i + (Fin.ofNat 4 k.val))

private def action : Dih →* Equiv.Perm (Fin 4)
    where
  toFun
    g :=
    { toFun := move g, invFun := move g⁻¹,
      left_inv := fun i =>
        (by decide +kernel : ∀ g : Dih, ∀ i, move g⁻¹ (move g i) = i) g i,
      right_inv := fun i =>
        (by decide +kernel : ∀ g : Dih, ∀ i, move g (move g⁻¹ i) = i) g i }
  map_one' := Equiv.ext (by decide : ∀ i, move 1 i = i)
  map_mul' g
    f :=
    Equiv.ext
      ((by decide +kernel : ∀ g f : Dih, ∀ i, move (g * f) i = move g (move f i)) g f)

private lemma moveInj : Function.Injective action := by
  intro a b h
  exact
    (by decide +kernel : ∀ a b : Dih, move a 0 = move b 0 → move a 1 = move b 1 → a = b) _
      _ (congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h)
      (congrArg (fun p : Equiv.Perm (Fin 4) => p 1) h)

private def label {L : Type*} [Field L] (a b : L) : Fin 4 → L :=
  ![a, b, -a, -b]

private lemma realData :
    ∃ s a : ℝ,
      s ^ 2 = 17 ∧ a ^ 2 = 4 + s ∧ 0 < 4 + s ∧ 4 - s < 0 ∧ (4 + s) * (4 - s) = -1 := by
  let s := Real.sqrt 17; have hs : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have gt : 4 < s := by nlinarith [Real.sqrt_nonneg (17 : ℝ)]
  refine
    ⟨s, Real.sqrt (4 + s), hs, Real.sq_sqrt (by linarith), by linarith, by linarith, ?_⟩
  linear_combination -hs

private lemma data {L : Type} [Field L] [NumberField L] (a b : L)
    (sum : a ^ 2 + b ^ 2 = 8) (prod : (a * b) ^ 2 = -1) :
    let A := ℚ⟮a⟯
    let w := a ^ 2 - 4
    w ^ 2 = 17 ∧
      finrank ℚ A = 4 ∧
        Function.Injective (label a b) ∧
          ∀ x : L, x ^ 4 - 8 * x ^ 2 - 1 = 0 ↔ ∃ i, x = label a b i := by
  intro A w
  have r : a ^ 4 - 8 * a ^ 2 - 1 = 0 := by linear_combination a ^ 2 * sum - prod
  have root : aeval a (pol ℚ) = 0 := by simpa [pol, map_ofNat] using r
  have mon : (pol ℚ).Monic := by unfold pol; monicity!
  have mp := minpoly.eq_of_irreducible_of_monic ir root mon
  have dg : (pol ℚ).natDegree = 4 := by unfold pol; compute_degree!
  have rk : finrank ℚ A = 4 := by
    rw [adjoin.finrank (show _root_.IsIntegral ℚ a from ⟨_, mon, root⟩), ← mp, dg]
  have ws : w ^ 2 = 17 := by dsimp [w]; linear_combination r
  have ab : a ^ 2 ≠ b ^ 2 := by
    intro h; have z : w = 0 := by dsimp [w]; linear_combination (sum + h) / 2
    rw [z] at ws; norm_num at ws
  have an : a ≠ 0 := by rintro rfl; norm_num at prod
  have bn : b ≠ 0 := by rintro rfl; norm_num at prod
  have x : a ≠ b := fun h => ab (congrArg (fun y : L => y ^ 2) h)
  have y : a ≠ -b := fun h => ab (by rw [h, even_two.neg_pow])
  have neg (x : L) (hx : x ≠ 0) : x ≠ -x := fun e => hx (by linear_combination e / 2)
  refine ⟨ws, rk, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp [label] at h ⊢ <;> grind
  · intro x
    have fac : x ^ 4 - 8 * x ^ 2 - 1 = (x ^ 2 - a ^ 2) * (x ^ 2 - b ^ 2) := by
      linear_combination x ^ 2 * sum - prod
    rw [fac, mul_eq_zero, sub_eq_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg,
      sq_eq_sq_iff_eq_or_eq_neg]
    simp [Fin.exists_fin_succ, label]; tauto

private lemma notIn {L : Type} [Field L] [NumberField L] (a b : L) (σ : L →+* ℂ)
    (re : (σ a).im = 0) (prod : (a * b) ^ 2 = -1) : b ∉ ℚ⟮a⟯ := by
  have realOn (x : L) (h : x ∈ ℚ⟮a⟯) : (σ x).im = 0 := by
    apply adjoin_induction (F := ℚ) (motive := fun x _ => (σ x).im = 0) _ _ _ _ _ h
    · rintro y (rfl : y = a); exact re
    · intro z; simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro x _ hx; simp [hx, Complex.inv_im]
    · intro x y _ _ hx hy; simp [hx, hy, Complex.mul_im]
  intro hb; have e := congrArg σ prod; rw [map_pow, map_mul, map_neg, map_one] at e
  have rr := congrArg Complex.re e; have rb := realOn b hb
  simp [pow_two, Complex.mul_re, Complex.mul_im, re, rb] at rr
  nlinarith [sq_nonneg ((σ a).re * (σ b).re)]

private lemma nonnormal {L : Type} [Field L] [NumberField L] (a b : L)
    (sum : a ^ 2 + b ^ 2 = 8) (prod : (a * b) ^ 2 = -1) (nm : b ∉ ℚ⟮a⟯) :
    ¬Normal ℚ ℚ⟮a⟯ := by
  let A := ℚ⟮a⟯; let z : A := ⟨a, subset_adjoin _ _ (Set.mem_singleton _)⟩
  have r : z ^ 4 - 8 * z ^ 2 - 1 = 0 := by
    apply Subtype.ext
    change a ^ 4 - 8 * a ^ 2 - 1 = 0; linear_combination a ^ 2 * sum - prod
  have mon : (pol ℚ).Monic := by dsimp [pol]; monicity!
  have mp :=
    minpoly.eq_of_irreducible_of_monic ir
      (show aeval z (pol ℚ) = 0 by simpa [pol, map_ofNat] using r) mon
  intro nor; have spl := nor.splits z; rw [← mp] at spl
  have mem :=
    spl.mem_range_of_isRoot (Polynomial.map_ne_zero ir.ne_zero) (i := algebraMap A L)
      (x := b)
      (by
        change Polynomial.eval b _ = 0; simp [pol]
        linear_combination b ^ 2 * sum - prod)
  obtain ⟨x, hx⟩ := mem; exact nm (hx ▸ x.property)

private lemma closure {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (a b : L)
    (sum : a ^ 2 + b ^ 2 = 8) (prod : (a * b) ^ 2 = -1) (nm : b ∉ ℚ⟮a⟯)
    (ρ : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin 4)) (faith : Function.Injective ρ)
    (onRoots : ∀ σ i, σ (label a b i) = label a b (ρ σ i)) :
    ∃ E : (L ≃ₐ[ℚ] L) ≃* Dih, ∀ σ i, σ (label a b i) = label a b (move (E σ) i) := by
  classical
  obtain ⟨_, rk, inj, _⟩ := data a b sum prod
  have opp (i : Fin 4) : label a b (i + 2) = -label a b i := by
    fin_cases i <;> simp [label]
  have mem (σ : L ≃ₐ[ℚ] L) : ∃ g, action g = ρ σ := by
    apply
      (by decide +kernel :
          ∀ p : Equiv.Perm (Fin 4),
            p 2 = p 0 + 2 → p 3 = p 1 + 2 → ∃ g : Dih, action g = p)
        (ρ σ)
    all_goals apply inj; rw [opp, ← onRoots, ← onRoots]; simp [label]
  choose code hc using mem
  let f : (L ≃ₐ[ℚ] L) →* Dih :=
    { toFun := code, map_one' := moveInj (by rw [hc, map_one, map_one]),
      map_mul' := fun s t => moveInj (by rw [map_mul, hc, hc, hc, map_mul]) }
  have eq (g) : action (f g) = ρ g := hc g
  have one (x y) : f x = f y → x = y := fun h => faith (by rw [← eq, ← eq, h])
  let A := ℚ⟮a⟯
  have ne : finrank A L ≠ 1 := by
    intro d
    obtain ⟨x, h⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp d).2 b
    exact nm (h ▸ x.property)
  have two : 2 ≤ finrank A L := by have pos := Module.finrank_pos (R := A) (M := L); omega
  have size := Module.finrank_mul_finrank ℚ A L; change finrank ℚ A = 4 at rk
  rw [rk, ← IsGalois.card_aut_eq_finrank ℚ L] at size
  have sur :=
    Function.Injective.bijective_of_nat_card_le one
      (by rw [DihedralGroup.nat_card]; omega)
  let E := MulEquiv.ofBijective f sur
  exact
    ⟨E, fun σ i => by
      rw [onRoots]; change label a b (ρ σ i) = label a b (action (f σ) i)
      rw [eq]⟩

private lemma fixOne {L : Type*} [Field L] [Algebra ℚ L] (t : L) (σ : L ≃ₐ[ℚ] L) :
    σ ∈ ℚ⟮t⟯.fixingSubgroup ↔ σ t = t := by
  rw [IntermediateField.mem_fixingSubgroup_iff]; constructor
  · intro h; exact h _ (subset_adjoin _ _ (Set.mem_singleton _))
  · intro h x hx
    apply adjoin_induction (F := ℚ) (motive := fun x _ => σ x = x) _ _ _ _ _ hx
    · rintro y (rfl : y = t); exact h
    · exact σ.commutes
    · intro x y _ _ ex ey; rw [map_add, ex, ey]
    · intro x _ ex; rw [map_inv₀, ex]
    · intro x y _ _ ex ey; rw [map_mul, ex, ey]

private lemma quadraticAbelian {L : Type*} [Field L] [CharZero L] {t : L} {r : ℚ}
    (hr : ¬IsSquare r) (sq : t ^ 2 = algebraMap ℚ L r) : IsAbelianGalois ℚ ℚ⟮t⟯ := by
  let f : ℚ[X] := X ^ 2 - C r; have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have irr : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (fun z eq => hr ⟨z, by simpa [pow_two] using eq.symm⟩)
  have val : aeval t f = 0 := by simp [f, sq]
  have deg : finrank ℚ ℚ⟮t⟯ = 2 := by
    rw [adjoin.finrank (show _root_.IsIntegral ℚ t from ⟨f, mon, val⟩), ←
      minpoly.eq_of_irreducible_of_monic irr val mon]
    exact natDegree_X_pow_sub_C _
  let _rootSeventeenQuadratic : Algebra.IsQuadraticExtension ℚ ℚ⟮t⟯ := ⟨deg⟩
  let _rootSeventeenPrimeOrder : Fact (Nat.card (ℚ⟮t⟯ ≃ₐ[ℚ] ℚ⟮t⟯)).Prime :=
    ⟨by rw [IsGalois.card_aut_eq_finrank, deg]; decide⟩
  exact IsAbelianGalois.of_isCyclic _ _

private lemma subfields {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (a b : L)
    (sum : a ^ 2 + b ^ 2 = 8) (prod : (a * b) ^ 2 = -1) (E : (L ≃ₐ[ℚ] L) ≃* Dih)
    (em : ∀ σ i, σ (label a b i) = label a b (move (E σ) i)) :
    let A := ℚ⟮a⟯
    let H := ℚ⟮a ^ 2 - 4⟯ ⊔ ℚ⟮a * b⟯
    A ⊔ ℚ⟮a * b⟯ = ⊤ ∧
      IsAbelianGalois ℚ H ∧ ∀ M : IntermediateField ℚ L, IsAbelianGalois ℚ M → M ≤ H := by
  intro A H; obtain ⟨ws, _, inj, _⟩ := data a b sum prod
  have nz : a ≠ 0 := by intro z; rw [z] at prod; norm_num at prod
  have no (v : L) (n : v ≠ 0) : v ≠ -v := fun e => n (by linear_combination e / 2)
  have ident (g : Dih) (a : move g 0 = 0) (b : move g 1 = 1) : g = 1 :=
    (by decide +kernel : ∀ g : Dih, move g 0 = 0 → move g 1 = 1 → g = 1) _ a b
  have full : (A ⊔ ℚ⟮a * b⟯).fixingSubgroup = ⊥ := by
    apply bot_unique; intro σ hs
    rw [fixingSubgroup_sup] at hs; have x : σ a = a := (fixOne _ _).mp hs.1
    have y : σ (a * b) = a * b := (fixOne _ _).mp hs.2; rw [map_mul, x] at y
    have y' := mul_left_cancel₀ nz y; apply E.injective; rw [map_one]
    apply ident <;> apply inj <;> rw [← em] <;> assumption
  refine
    ⟨(IsGalois.fixedField_fixingSubgroup _).symm.trans
        (by rw [full, IntermediateField.fixedField_bot]),
      ?_, ?_⟩
  · let _rootSeventeenRealQuadratic : IsAbelianGalois ℚ ℚ⟮a ^ 2 - 4⟯ :=
      quadraticAbelian (r := 17)
        (fun h =>
          (by decide +kernel : ¬IsSquare (17 : ℕ)) (Rat.isSquare_natCast_iff.mp h))
        (by simpa only [map_ofNat] using ws)
    let _rootSeventeenImaginaryQuadratic : IsAbelianGalois ℚ ℚ⟮a * b⟯ :=
      quadraticAbelian (r := -1) (fun ⟨x, e⟩ => by nlinarith [sq_nonneg x])
        (by simpa only [map_neg, map_one] using prod)
    infer_instance
  · intro M ab; let _rootSeventeenAbelianSubfield := ab
    rw [← IsGalois.fixedField_fixingSubgroup H,
      IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    intro σ hσ
    rw [show H.fixingSubgroup = ℚ⟮a ^ 2 - 4⟯.fixingSubgroup ⊓ ℚ⟮a * b⟯.fixingSubgroup from
        fixingSubgroup_sup ..] at hσ
    have x : σ (a ^ 2 - 4) = a ^ 2 - 4 := (fixOne _ _).mp hσ.1
    have y : σ (a * b) = a * b := (fixOne _ _).mp hσ.2
    rw [map_sub, map_pow, map_ofNat] at x; rw [map_mul] at y
    have ax :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (show (σ a) ^ 2 = a ^ 2 by linear_combination x)
    rcases ax with h | h
    · rw [h] at y; have y' := mul_left_cancel₀ nz y
      have z : E σ = 1 := by apply ident <;> apply inj <;> rw [← em] <;> assumption
      exact (E.map_eq_one_iff.mp z) ▸ M.fixingSubgroup.one_mem
    · rw [h, neg_mul] at y
      have y' : σ b = -b := by apply mul_left_cancel₀ nz; linear_combination -y
      have rot : E σ = .r 2 := by
        apply (by decide +kernel : ∀ g : Dih, move g 0 = 2 → move g 1 = 3 → g = .r 2) <;>
              apply inj <;>
            rw [← em] <;>
          assumption
      let r := E.symm (.r 1); let s := E.symm (.sr 0)
      have comm : σ = r * s * r⁻¹ * s⁻¹ := by
        apply E.injective
        rw [rot, map_mul, map_mul, map_mul, map_inv, map_inv, E.apply_symm_apply,
          E.apply_symm_apply]
        decide
      let f : (L ≃ₐ[ℚ] L) →* (M ≃ₐ[ℚ] M) := AlgEquiv.restrictNormalHom M
      have z : f σ = 1 := by
        rw [comm, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm' (f r) (f s)]
        group
      rw [IntermediateField.mem_fixingSubgroup_iff]; intro k hk
      have eq := congrArg (fun τ : M ≃ₐ[ℚ] M => ((τ ⟨k, hk⟩ : M) : L)) z
      change algebraMap M L ((σ.restrictNormal M) ⟨k, hk⟩) = k at eq
      rwa [AlgEquiv.restrictNormal_commutes] at eq

private lemma localEnd :
    ∃ s : ℤ_[2],
      s ^ 2 = 17 ∧
        (∀ t : ℤ_[2], t ^ 2 = 17 ↔ t = s ∨ t = -s) ∧
          ∃ P M : ℤ_[2]ˣ,
            (P : ℤ_[2]) = 4 + s ∧
              (M : ℤ_[2]) = 4 - s ∧
                PadicInt.toZModPow 3 (P : ℤ_[2]) = 5 ∧
                  PadicInt.toZModPow 3 (M : ℤ_[2]) = 3 ∧
                    padicHilbertSymbol 2 (toQ P) (Units.mk0 2 (by norm_num)) = -1 ∧
                      (∀ u : ℤ_[2]ˣ,
                          padicHilbertSymbol 2 (toQ P) (toQ u) = 1 ∧
                            padicHilbertSymbol 2 (toQ M) (toQ u) =
                              (if (PadicInt.toZModPow 3 (u : ℤ_[2])).val % 4 = 1 then 1
                              else -1)) ∧
                        padicHilbertSymbol 2 (toQ M) (toQ (-1)) = -1 := by
  obtain ⟨s, sq, r, _, roots⟩ := dyadic; obtain ⟨P, M, hP, hM, sign⟩ := dyadicSymbol sq r
  have rp : PadicInt.toZModPow 3 (P : ℤ_[2]) = 5 := by
    rw [hP, map_add, map_ofNat, r]
    decide
  have rm : PadicInt.toZModPow 3 (M : ℤ_[2]) = 3 := by
    rw [hM, map_sub, map_ofNat, r]
    decide
  refine ⟨s, sq, roots, P, M, hP, hM, rp, rm, ?_, sign, ?_⟩
  · rw [padicHilbertSymbol.eq_formula_two _ _ 0 1 P 1 (by simp [toQ]) (by simp), rp]
    norm_num; decide +kernel
  · rw [(sign (-1)).2]; simp only [Units.val_neg, Units.val_one, map_neg, map_one]; decide

/-- **The asymmetric conductor of the unit four plus the square root of seventeen.**
The two real values of this unit have product minus one and opposite signs. Adjoining
its square root gives a quartic field with polynomial $X^4-8X^2-1$, irreducible already
modulo three. In the splitting field write the roots as $a,b,-a,-b$, with $a$ real,
$a^2+b^2=8$ and $(ab)^2=-1$. Use the faithful action on these four roots. The real
quartic is not normal, so it cannot lie in an abelian extension of the rationals,
in particular not in the compositum of $\mathbb{Q}(\sqrt{17})$ with any cyclotomic field.
Adjoining $ab$, a square root of minus one, gives the dihedral normal closure of degree
eight. Its largest abelian subfield is generated by $a^2-4$ and $ab$.

Use quadratic local reciprocity to identify the conductor exponent with the least
unit-filtration level on which the Hilbert character is trivial. The two dyadic
embeddings give radicands five and three modulo eight. The first character is trivial
on all units but nontrivial on two. On 2-adic units the second is the sign character modulo
four: it is trivial on units congruent to one modulo four but not on minus one. The finite
conductor is therefore the square of the second dyadic prime. Here one uses the
odd-residue-characteristic fact that adjoining the square root of a unit does not
ramify, and the real-place criterion that a negative radicand ramifies. Only the
real place with negative radicand occurs in the infinite part.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_artinrec.html#exc-cyclotomic-not-enough),
§2.2, Exercise 5. The particular unit, conductor and normal closure are an explicit
solution and refinement. -/
public theorem root_seventeen_unit_extension_and_asymmetric_conductor :
    Irreducible (X ^ 4 - 8 * X ^ 2 - 1 : ℚ[X]) ∧
      (∃ s a : ℝ,
          s ^ 2 = 17 ∧ a ^ 2 = 4 + s ∧ 0 < 4 + s ∧ 4 - s < 0 ∧ (4 + s) * (4 - s) = -1) ∧
        (∀ (R : Type) [CommRing R] (s : R),
            s ^ 2 = 17 → IsUnit (4 + s) ∧ IsUnit (4 - s)) ∧
          (let q := Units.map (algebraMap ℤ_[2] ℚ_[2]).toMonoidHom
            ∃ s : ℤ_[2],
              s ^ 2 = 17 ∧
                (∀ t : ℤ_[2], t ^ 2 = 17 ↔ t = s ∨ t = -s) ∧
                  ∃ P M : ℤ_[2]ˣ,
                    (P : ℤ_[2]) = 4 + s ∧
                      (M : ℤ_[2]) = 4 - s ∧
                        PadicInt.toZModPow 3 (P : ℤ_[2]) = 5 ∧
                          PadicInt.toZModPow 3 (M : ℤ_[2]) = 3 ∧
                            padicHilbertSymbol 2 (q P) (Units.mk0 2 (by norm_num)) = -1 ∧
                              (∀ u : ℤ_[2]ˣ,
                                  padicHilbertSymbol 2 (q P) (q u) = 1 ∧
                                    padicHilbertSymbol 2 (q M) (q u) =
                                      (if
                                          (PadicInt.toZModPow 3 (u : ℤ_[2])).val % 4 =
                                            1 then
                                        1
                                      else -1)) ∧
                                padicHilbertSymbol 2 (q M) (q (-1)) = -1) ∧
            ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (a b : L) (ι : L →+* ℂ),
              a ^ 2 + b ^ 2 = 8 →
                (a * b) ^ 2 = -1 →
                  (ι a).im = 0 →
                    let l : Fin 4 → L := ![a, b, -a, -b]
                    ∀ ρ : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin 4),
                      Function.Injective ρ →
                        (∀ σ i, σ (l i) = l (ρ σ i)) →
                          let A := ℚ⟮a⟯
                          let w := a ^ 2 - 4
                          let H := ℚ⟮w⟯ ⊔ ℚ⟮a * b⟯
                          w ^ 2 = 17 ∧
                            (∀ x : L, x ^ 4 - 8 * x ^ 2 - 1 = 0 ↔ ∃ i, x = l i) ∧
                              finrank ℚ A = 4 ∧
                                ¬Normal ℚ A ∧
                                  (∀ (M : Type) [Field M] [Algebra ℚ M]
                                      [IsAbelianGalois ℚ M], IsEmpty (A →ₐ[ℚ] M)) ∧
                                    finrank ℚ L = 8 ∧
                                      Nonempty ((L ≃ₐ[ℚ] L) ≃* DihedralGroup 4) ∧
                                        A ⊔ ℚ⟮a * b⟯ = ⊤ ∧
                                          IsAbelianGalois ℚ H ∧
                                            ∀ M : IntermediateField ℚ L,
                                              IsAbelianGalois ℚ M → M ≤ H := by
  refine ⟨ir, realData, ?_, localEnd, ?_⟩
  · intro R _ s h; have e : (4 + s) * (4 - s) = -1 := by linear_combination -h
    exact
      ⟨⟨⟨4 + s, -(4 - s), by rw [mul_neg, e, neg_neg], by
            rw [neg_mul, mul_comm, e, neg_neg]⟩,
          rfl⟩,
        ⟨⟨4 - s, -(4 + s), by rw [mul_neg, mul_comm, e, neg_neg], by
            rw [neg_mul, e, neg_neg]⟩,
          rfl⟩⟩
  · intro L _ _ _ a b ι sum prod re l ρ injective acts A w H
    obtain ⟨ws, rk, _, roots⟩ := data a b sum prod; have nm := notIn a b ι re prod
    have nn := nonnormal a b sum prod nm
    obtain ⟨E, em⟩ := closure a b sum prod nm ρ injective acts
    exact
      ⟨ws, roots, rk, nn, fun M _ _ _ =>
        ⟨fun f =>
          nn
            (by
              let _rootSeventeenEmbeddedAbelian := IsAbelianGalois.of_algHom f
              infer_instance)⟩,
        (IsGalois.card_aut_eq_finrank ℚ L).symm.trans
          ((Nat.card_congr E.toEquiv).trans DihedralGroup.nat_card),
        ⟨E⟩, subfields a b sum prod E em⟩


end NumberField
