/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.JExpansion
import Mathlib.Tactic

/-!
# Consecutive integral Fourier coordinates at full level

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §4, Examples 4.14–4.21.
-/
namespace ModularForm
open UpperHalfPlane EisensteinSeries ModularFormClass
open scoped MatrixGroups
private abbrev M (w : ℕ) :=
  ModularForm 𝒮ℒ (w : ℤ)

private noncomputable abbrev dim (w : ℕ) :=
  Module.finrank ℂ (M w)

private noncomputable def qs (w : ℕ) : M w →ₗ[ℂ] PowerSeries ℂ
    where
  toFun f := qExpansion 1 f
  map_add' f g := (qExpansionAddHom one_pos one_mem_strictPeriods_SL (w : ℤ)).map_add f g
  map_smul' a f := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL a f

private noncomputable abbrev cf {w : ℕ} (n : ℕ) :=
  (PowerSeries.coeff (R := ℂ) n).comp (qs w)

private noncomputable def lattice (w : ℕ) : Submodule ℤ (M w)
    where
  carrier := {f | ∀ n, ∃ z : ℤ, (z : ℂ) = cf n f}
  zero_mem' := fun n => ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy n; obtain ⟨a, ha⟩ := hx n; obtain ⟨b, hb⟩ := hy n
    exact ⟨a + b, by rw [Int.cast_add, ha, hb, map_add]⟩
  smul_mem' := by
    intro a x hx n; obtain ⟨b, hb⟩ := hx n
    exact ⟨a * b, by rw [Int.cast_mul, hb, map_zsmul]; simp⟩

private lemma weightSplit {w : ℕ} (hw : Even w) {i : ℕ} (hi : i < dim w) :
    ∃ a b : ℕ, 12 * i + 4 * a + 6 * b = w := by
  have hdim := dimension_level_one w hw; rw [← Module.finrank_eq_rank] at hdim
  change i < Module.finrank ℂ (M w) at hi
  have d : Module.finrank ℂ (M w) = if w % 12 = 2 then w / 12 else w / 12 + 1 := by
    split_ifs with e
    · simp only [show w ≡ 2 [MOD 12] from e, ite_true] at hdim; exact_mod_cast hdim
    · simp only [show ¬w ≡ 2 [MOD 12] from e, ite_false] at hdim; exact_mod_cast hdim
  obtain ⟨v, hv⟩ := hw; rw [d] at hi; by_cases h : (w - 12 * i) % 4 = 0
  · exact ⟨(w - 12 * i) / 4, 0, by split_ifs at hi <;> omega⟩
  · exact ⟨(w - 12 * i - 6) / 4, 1, by split_ifs at hi <;> omega⟩

set_option maxHeartbeats 1600000 in
-- Normalizing q-expansions of the three weight-dependent powers is expensive.
private lemma raw {w : ℕ} (hw : Even w) (i : Fin (dim w)) :
    ∃ f : lattice w, cf i.val f.val = 1 ∧ ∀ j < i.val, cf j f.val = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := weightSplit hw i.isLt
  let D : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  let F := ((D.pow i.val).mul (E₄.pow a)).mul (E₆.pow b)
  have weight : (i.val : ℤ) * 12 + a * 4 + b * 6 = w := by
    exact_mod_cast (show i.val * 12 + a * 4 + b * 6 = w by omega)
  let f : M w := mcast weight F
  let P :=
    ModularCurve.dedekindEtaUnit ^ i.val * ModularCurve.eisenstein4 ^ a *
      TateCurve.eisenstein6 ^ b
  have qf : qs w f = PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ i.val * P) := by
    change qExpansion 1 F = _
    rw [show qExpansion 1 F = _ from
        ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL _ _,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    change
      (qExpansion 1 ModularForm.discriminant) ^ _ * (qExpansion 1 E₄) ^ _ *
          (qExpansion 1 E₆) ^ _ =
        _
    rw [ModularCurve.qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit,
      ModularCurve.qExpansion_E4_eq_map_eisenstein4,
      ModularCurve.qExpansion_E6_eq_map_eisenstein6]
    simp only [map_mul, map_pow, P, mul_pow]; ring
  have coeff (n : ℕ) :
    cf n f = ((PowerSeries.coeff n (PowerSeries.X ^ i.val * P) : ℤ) : ℂ) := by
    change PowerSeries.coeff n (qs w f) = _; rw [qf, PowerSeries.coeff_map]; rfl
  refine ⟨⟨f, fun n => ⟨_, (coeff n).symm⟩⟩, ?_, ?_⟩
  · change cf i.val f = 1; rw [coeff, PowerSeries.coeff_X_pow_mul']
    simp [P, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ModularCurve.constantCoeff_dedekindEtaUnit, ModularCurve.constantCoeff_eisenstein4,
      TateCurve.constantCoeff_eisenstein6]
  · intro j hj; rw [coeff, PowerSeries.coeff_X_pow_mul']; simp [hj.not_ge]

private noncomputable def ints {w : ℕ} (f : lattice w) (n : ℕ) : ℤ :=
  (f.property n).choose

private lemma castInts {w : ℕ} (f : lattice w) (n : ℕ) : (ints f n : ℂ) = cf n f.val :=
  (f.property n).choose_spec

private noncomputable def jets (w : ℕ) : lattice w →ₗ[ℤ] (Fin (dim w) → ℤ)
    where
  toFun f i := ints f i
  map_add' f
    g := by
    funext i; apply Int.cast_injective (α := ℂ)
    change (ints (f + g) i : ℂ) = ((ints f i + ints g i : ℤ) : ℂ)
    rw [Int.cast_add, castInts, castInts, castInts]; exact map_add ..
  map_smul' a
    f := by
    funext i; apply Int.cast_injective (α := ℂ)
    change (ints _ _ : ℂ) = ((a * ints f i : ℤ) : ℂ)
    rw [Int.cast_mul, castInts, castInts]; change cf i.val (a • f.val) = _
    rw [map_zsmul]; simp

private lemma liftJets {w : ℕ} (hw : Even w) : Function.Surjective (jets w) := by
  intro v
  have step (k : ℕ) (hk : k ≤ dim w) :
    ∃ f : lattice w, ∀ i : Fin (dim w), i.val < k → jets w f i = v i := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      let i : Fin (dim w) := ⟨k, by omega⟩; obtain ⟨g, hg⟩ := ih (by omega)
      obtain ⟨b, hb, lb⟩ := raw hw i
      refine ⟨g + (v i - jets w g i) • b, ?_⟩; intro j hj; rw [map_add, map_smul]
      change jets w g j + (v i - jets w g i) * jets w b j = v j
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
      · have zero : jets w b j = 0 :=
          Int.cast_injective (α := ℂ)
            (by change (ints b j : ℂ) = (0 : ℤ); rw [castInts, lb _ lt]; simp)
        rw [zero, hg j lt]; ring
      · have id : j = i := Fin.ext eq
        have one : jets w b i = 1 :=
          Int.cast_injective (α := ℂ)
            (by change (ints b i : ℂ) = (1 : ℤ); rw [castInts, hb]; simp)
        rw [id, one]; ring
  obtain ⟨f, hf⟩ := step _ le_rfl; exact ⟨f, funext (fun i => hf i i.isLt)⟩

private noncomputable def cj (w : ℕ) : M w →ₗ[ℂ] (Fin (dim w) → ℂ) :=
  LinearMap.pi fun i => cf i.val

private lemma inj {w : ℕ} (hw : Even w) : Function.Injective (cj w) := by
  apply
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [dim] : Module.finrank ℂ (M w) = Module.finrank ℂ (Fin (dim w) → ℂ))).mpr
  classical
  intro v
  choose u hu using fun i : Fin (dim w) => liftJets hw (Pi.single i (1 : ℤ))
  refine ⟨∑ i, v i • (u i).val, ?_⟩; rw [map_sum]; funext j
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have ev (i : Fin (dim w)) : cj w (u i).val j = if j = i then 1 else 0 := by
    have e := congrArg (Int.cast (R := ℂ)) (congrFun (hu i) j)
    change ((ints _ _ : ℤ) : ℂ) = _ at e; rw [castInts] at e; change cf j.val _ = _
    rw [e]; by_cases h : j = i <;> simp_all
  simp [ev]

/--
**The first consecutive Fourier coefficients are integral coordinates in every even weight.**
At full level the first d coefficients, starting at the constant term, identify forms with
integral Fourier expansion with the free integer module of rank d, the complex dimension.
In particular those d coefficients already detect integrality of every coefficient.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, Example 4.14 and Proposition 4.16, pp. 54–55, Proposition 4.20 and Theorem 4.21, pp. 56–57; Proposition 5.26, p. 79, for the forms with integral Fourier coefficients being a free integer module generated by a complex basis, hence of rank d.
That the first d coefficients are the coordinates and detect integrality is the Miller basis:
W. Stein, *Modular Forms: A Computational Approach*, §2.3, Lemma 2.20, p. 20, and Remark 2.21
with the extension to all forms of the weight that follows it, p. 21.
-/
public theorem level_one_integral_forms_consecutive_fourier_coordinates (w : ℕ)
    (hw : Even w) :
    let M := ModularForm 𝒮ℒ (w : ℤ)
    let d := Module.finrank ℂ M
    ∃ (S : Submodule ℤ M) (e : S ≃ₗ[ℤ] (Fin d → ℤ)),
      (∀ f : M, f ∈ S ↔ ∀ n, ∃ a : ℤ, (a : ℂ) = (qExpansion 1 f).coeff n) ∧
        (∀ f i, ((e f i : ℤ) : ℂ) = (qExpansion 1 f.val).coeff i.val) ∧
          ∀ f : M, f ∈ S ↔ ∀ i : Fin d, ∃ a : ℤ, (a : ℂ) = (qExpansion 1 f).coeff i.val := by
  have hi : Function.Injective (jets w) := by
    intro f g h; apply Subtype.ext
    apply inj hw; funext i
    exact
      (castInts f i).symm.trans
        ((congrArg (Int.cast (R := ℂ)) (congrFun h i)).trans (castInts g i))
  refine
    ⟨lattice w, LinearEquiv.ofBijective _ ⟨hi, liftJets hw⟩, fun _ => Iff.rfl, fun f i =>
      castInts f i, ?_⟩
  intro f; constructor
  · intro hf i; exact hf i.val
  · intro h; choose v hv using h; obtain ⟨g, hg⟩ := liftJets hw v
    have id : g.val = f :=
      inj hw
        (funext
          (fun i =>
            (castInts g i).symm.trans
              ((congrArg (Int.cast (R := ℂ)) (congrFun hg i)).trans (hv i))))
    exact id ▸ g.property


end ModularForm
