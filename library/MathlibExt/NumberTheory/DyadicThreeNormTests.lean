/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.Bilinear
public import MathlibExt.NumberTheory.Padics.SquareClasses
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.NormCriterion
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# A minimal family of three quadratic norm tests over the dyadic field

## References

* J. S. Milne, *Class Field Theory*, Chapter III, §4, pp. 110–111.
-/

namespace HilbertSymbol
private abbrev F := ℚ_[2]
private noncomputable abbrev S := (powMonoidHom 2 : Fˣ →* Fˣ).range
private abbrev Q := Fˣ ⧸ S
private noncomputable def gen : Fin 3 → Fˣ :=
  ![-1,Units.mk0 2 (by norm_num),Units.mk0 5 (by norm_num)]
private noncomputable def χ (a : Fˣ) : Fˣ →* ℤˣ where
  toFun u := if padicHilbertSymbol 2 a u=1 then 1 else -1
  map_one' := by
    have h := padicHilbertSymbol.mul_right a 1 1
    have hh := padicHilbertSymbol.eq_one_or_neg_one a 1
    rcases hh with h1|h1 <;> simp_all
  map_mul' x y := by
    have h := padicHilbertSymbol.mul_right a x y
    rcases padicHilbertSymbol.eq_one_or_neg_one a x with X|X <;>
      rcases padicHilbertSymbol.eq_one_or_neg_one a y with Y|Y <;> simp [h,X,Y]
private lemma valχ (a u : Fˣ) : (χ a u : ℤ)=padicHilbertSymbol 2 a u := by
  rcases padicHilbertSymbol.eq_one_or_neg_one a u with h|h <;> simp [χ,h]
private noncomputable def character (a : Fˣ) : Q →* ℤˣ := QuotientGroup.lift S (χ a) (by
  rintro u ⟨x,rfl⟩; change χ a (x^2)=1; rw [map_pow]
  rcases Int.units_eq_one_or (χ a x) with h|h <;> simp [h])
private noncomputable def tests : Q →* (Fin 3 → ℤˣ) := MonoidHom.pi fun i => character (gen i)
private def gram (i j : Fin 3) : ℤˣ :=
  if (i,j)∈({(0,0),(1,2),(2,1)} : Finset (Fin 3 × Fin 3)) then -1 else 1
private lemma vals (i j : Fin 3) : tests (QuotientGroup.mk (gen j)) i=gram i j := by
  let u5 : ℤ_[2]ˣ := (show IsUnit (5:ℤ_[2]) by
    rw [PadicInt.isUnit_iff]
    exact (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 5)).mpr (by decide)).unit
  let U : Fin 3 → ℤ_[2]ˣ := ![-1,1,u5]; let n : Fin 3 → ℤ := ![0,1,0]
  have e (t : Fin 3) : (gen t:F)=(2:F)^(n t)*((U t:ℤ_[2]):F) := by
    fin_cases t <;> simp [gen,U,n,u5,IsUnit.unit_spec]; norm_cast
  have r (t : Fin 3) : (PadicInt.toZModPow 3 ((U t):ℤ_[2])).val=(![7,1,5]:Fin 3→ℕ) t := by
    fin_cases t <;> simp [U,u5,IsUnit.unit_spec,map_ofNat] <;> rfl
  apply Units.ext; change (χ (gen i) (gen j):ℤ)=_
  rw [valχ,padicHilbertSymbol.eq_formula_two _ _ _ _ _ _ (e i) (e j),r,r]
  fin_cases i <;> fin_cases j <;> decide +kernel
private noncomputable def testEquiv : Q ≃* (Fin 3 → ℤˣ) := by
  have onto : Function.Surjective tests := by
    intro z; let g : Fin 3 → Q := fun i => QuotientGroup.mk (gen i)
    use (if z 0=1 then 1 else g 0)*(if z 2=1 then 1 else g 1)*(if z 1=1 then 1 else g 2)
    have ev (i j : Fin 3) : tests (g j) i=gram i j := vals i j
    rcases Int.units_eq_one_or (z 0) with h0|h0 <;> rcases Int.units_eq_one_or (z 1) with h1|h1 <;>
      rcases Int.units_eq_one_or (z 2) with h2|h2 <;> funext i <;> fin_cases i <;>
      simp [h0,h1,h2,ev,gram]
  have c := Padic.card_units_quotient_squares_two
  have fin : Finite Q := (Nat.card_pos_iff.mp (c ▸ (by decide : 0<8))).2
  apply MulEquiv.ofBijective tests
  exact onto.bijective_of_nat_card_le (by
    rw [c,Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; decide)

/-- **Three quadratic norm signs detect dyadic squares, and no two tests suffice.**
Over $\mathbb Q_2$, the Hilbert symbols $(-1,\cdot)_2$, $(2,\cdot)_2$ and $(5,\cdot)_2$ identify
$\mathbb Q_2^\times/\mathbb Q_2^{\times2}$ with $\{\pm1\}^3$; on $-1,2,5$ the only values $-1$ are
$(-1,-1)_2$, $(2,5)_2$ and $(5,2)_2$. Hence $u$ is a square exactly when $u=x^2-ay^2$ is solvable
for each $a=-1,2,5$, and no two norm forms $x^2-by^2$, $x^2-cy^2$ suffice.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, III, §4, pp. 110–111, dyadic specialization of the worked quadratic norm criterion.
The three-test isomorphism, sign table and optimality are derived here. -/
public theorem dyadic_three_quadratic_norm_tests_are_minimal :
    let F := ℚ_[2]; let S := (powMonoidHom 2 : Fˣ →* Fˣ).range
    let a : Fin 3 → Fˣ :=
  ![-1,Units.mk0 2 (by norm_num),Units.mk0 5 (by norm_num)]
    ∃ e : (Fˣ ⧸ S) ≃* (Fin 3 → ℤˣ),
      (∀ u i, (e (QuotientGroup.mk u) i : ℤ) = padicHilbertSymbol 2 (a i) u) ∧
      (∀ i j, e (QuotientGroup.mk (a j)) i =
        if (i,j)∈({(0,0),(1,2),(2,1)} : Finset _) then -1 else 1) ∧
      (∀ u : Fˣ, (∀ i, ∃ x y : F, (u:F)=x^2-(a i:F)*y^2) ↔ IsSquare u) ∧
      ∀ b c : Fˣ, ∃ u : Fˣ, ¬IsSquare u ∧ (∃ x y : F, (u:F)=x^2-(b:F)*y^2) ∧
        (∃ x y : F, (u:F)=x^2-(c:F)*y^2) := by
  intro F S a; let e := testEquiv
  have norm (b u : Fˣ) : character b (QuotientGroup.mk u)=1 ↔ ∃ x y : F, (u:F)=x^2-(b:F)*y^2 := by
    rw [←Units.val_inj]; change (χ b u:ℤ)=1 ↔ _; rw [valχ]
    simpa [padicHilbertSymbol,hilbertSymbol.comm] using
      hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq (F := F) (by norm_num) u b
  have sq (u : Fˣ) : QuotientGroup.mk' S u=1 ↔ IsSquare u := by
    change (QuotientGroup.mk u : Fˣ ⧸ S)=1 ↔ _; rw [QuotientGroup.eq_one_iff]
    change (∃ x : Fˣ,x^2=u) ↔ _; simp [isSquare_iff_exists_sq,eq_comm]
  refine ⟨e,fun u i => valχ (a i) u,vals,?_,?_⟩
  · intro u; rw [←sq,←e.map_eq_one_iff]; change (∀ i, _) ↔ tests (QuotientGroup.mk u)=1
    constructor
    · intro h; funext i; exact (norm _ _).mpr (h i)
    · intro h i; exact (norm _ _).mp (congrFun h i)
  · intro b c; let pair := (character b).prod (character c)
    have ni : ¬Function.Injective pair := fun inj => by
      have h := Nat.card_le_card_of_injective pair inj
      rw [Padic.card_units_quotient_squares_two,Nat.card_prod] at h; norm_num at h
    have ex : ∃ g, pair g=1 ∧ g≠1 := by
      by_contra! h; exact ni ((injective_iff_map_eq_one pair).mpr h)
    obtain ⟨g,hg,ne⟩ := ex
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective S g
    exact ⟨u,fun h => ne ((sq u).mpr h),(norm _ _).mp (congrArg Prod.fst hg),
      (norm _ _).mp (congrArg Prod.snd hg)⟩

end HilbertSymbol
