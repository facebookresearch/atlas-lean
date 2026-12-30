/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash
public import MathlibExt.NumberTheory.ModularForms.CharacterTwist
public import MathlibExt.NumberTheory.ModularForms.FrickeGamma0
public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0

/-!
# The Fricke involution on a quadratic twist of a weight-two cusp form

Let `N = A B` with `A` coprime to `d` and `B ∣ d`, let `f` be a weight-two cusp form on `Γ₀(N)`,
and let `χ` be a primitive Dirichlet character modulo `d` with values in `{0, 1, -1}`, the trivial
character included when `d = 1`. For an Atkin–Lehner matrix `W` at `A`, the slash `f ∣ W` is a
cusp form `g` on `Γ₀(N)`, and the Fricke matrix of level `A d²` takes the finite sum of translates
`CuspForm.twistFun 2 f χ` to `χ(-A)` times `CuspForm.twistFun 2 g χ`.

## Main results

* `CuspForm.twistFun_slash_frickeGL`: the statement above.

## Proof

Write `W = [[A a, b], [A B, A]]` with `A a - B b = 1`, `T(x) = [[1, x], [0, 1]]`, and
`F = [[0, -1], [A d², 0]]`. An explicit integral matrix shows `W Γ₀(N) W⁻¹ ⊆ Γ₀(N)`, so
`g = f ∣ W` is a cusp form on `Γ₀(N)`. If `A r s + 1 = d t`, then `T(r/d) F = d γ W T(s/d)` with
`γ = [[A r + B t, -r b - a t], [A d + A B s, -d b - A a s]]`, which lies in `Γ₀(N)` as `B ∣ d`.
The scalar `d` acts trivially in weight two, so `F` takes the translate of `f` by `r/d` to the
translate of `g` by `s/d`. The sums run over the units modulo `d`, where `r ↦ s = -(A r)⁻¹` is a
bijection and `χ(r) = χ(-A) χ(s)`, as `χ` is quadratic. The argument does not use that `χ` is
primitive.

## References

The motivation is the quadratic twist formula in
[J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*
(§2.2, p. 313)][oesterle1985nombres] (not read; unverified). The result below is not attributed
to that survey as a separate result.
-/

open CongruenceSubgroup ModularFormClass
open scoped ModularForm MatrixGroups

namespace CuspForm

section Matrices

variable {N A : ℕ}

-- Conjugation inclusion `W Γ₀(N) W⁻¹ ⊆ Γ₀(N)`: `W γ = γ' W` with `γ'` in `Γ₀(N)`.
private lemma exists_alGL_mul_mapGL [NeZero N] (W : ModularForm.AtkinLehnerDatum N A)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ γ' ∈ Gamma0 N, W.alGL * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ γ' * W.alGL := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (Gamma0_mem.mp hγ)
  have hN := W.hM_int
  have hb := W.bezout
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    !![A * W.a * γ 0 0 + W.b * N * m - W.R * (A * W.a * γ 0 1 + W.b * γ 1 1),
      W.a * (A * W.a * γ 0 1 + W.b * γ 1 1) - W.b * (W.a * γ 0 0 + W.b * W.R * m);
      N * (γ 0 0 + A * m - W.R * γ 0 1 - γ 1 1),
      N * (W.a * γ 0 1 - W.b * m) + A * W.a * γ 1 1 - W.R * W.b * γ 0 0]
  have hmul : M * W.mat = W.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, ModularForm.AtkinLehnerDatum.mat, Matrix.mul_apply, Fin.sum_univ_two, hm, hN]
    · linear_combination (A * W.a * γ 0 0 + W.b * (A * W.R) * m) * hb
    · linear_combination (A * W.a * γ 0 1 + W.b * γ 1 1) * hb
    · linear_combination (A * W.R * (γ 0 0 + A * m)) * hb
    · linear_combination (A * W.R * γ 0 1 + A * γ 1 1) * hb
  have hdet : M.det = 1 := by
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, W.det_mat, γ.det_coe, mul_one] at h
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr W.q_pos.ne') (h.trans (one_mul _).symm)
  let γ' : SL(2, ℤ) := ⟨M, hdet⟩
  refine ⟨γ', Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr ⟨_, rfl⟩), Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, W.alGL_coe, Matrix.SpecialLinearGroup.mapGL_coe_matrix γ,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix γ', Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.SpecialLinearGroup.map_apply_coe, ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (Matrix.map · (algebraMap ℤ ℝ)) hmul.symm

-- The Atkin–Lehner slash of a cusp form on `Γ₀(N)` is a cusp form on `Γ₀(N)`.
private lemma exists_coe_eq_alSlash [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N) k)
    (W : ModularForm.AtkinLehnerDatum N A) :
    ∃ g : CuspForm (Gamma0 N) k, ⇑g = ModularForm.alSlash W k ⇑f := by
  refine ⟨CuspForm.restrict ?_ (CuspForm.translate f W.alGL), rfl⟩
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨γ', hγ', h⟩ := exists_alGL_mul_mapGL W hγ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  exact ⟨γ', hγ', (mul_inv_eq_of_eq_mul h).symm⟩

-- For `d ∣ A r s + 1` and `R ∣ d`, the translation by `r / d` times the Fricke matrix of level
-- `A d²` is `d` times an element of `Γ₀(N)` times `W` times the translation by `s / d`.
private lemma exists_twistTranslate_mul_frickeGL [NeZero N] [NeZero A] {d : ℕ} [NeZero d]
    (W : ModularForm.AtkinLehnerDatum N A) (hR : W.R ∣ d) (hd : (d : ℝ) ≠ 0) {r s : ℕ}
    (hrs : (d : ℤ) ∣ A * r * s + 1) :
    ∃ γ ∈ Gamma0 N, twistTranslate ((r : ℚ) / d) * ModularForm.frickeGL (A * d ^ 2) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (d : ℝ) hd) *
        (Matrix.SpecialLinearGroup.mapGL ℝ γ * (W.alGL * twistTranslate ((s : ℚ) / d))) := by
  obtain ⟨t, ht⟩ := hrs
  obtain ⟨e, he⟩ := hR
  have hb := W.bezout
  let γ : SL(2, ℤ) :=
    ⟨!![A * r + W.R * t, -r * W.b - W.a * t; A * d + A * W.R * s, -d * W.b - A * W.a * s], by
      rw [Matrix.det_fin_two_of]
      linear_combination hb - (A * W.a - W.R * W.b) * ht⟩
  refine ⟨γ, Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr ⟨e + s, ?_⟩),
    Units.ext ?_⟩
  · have he' : (d : ℤ) = W.R * e := by exact_mod_cast he
    change (A * d + A * W.R * s : ℤ) = N * (e + s)
    rw [W.hM_int, he']
    ring
  have hb' : (A : ℝ) * W.a - W.R * W.b = 1 := by exact_mod_cast hb
  have ht' : (A : ℝ) * r * s + 1 = d * t := by exact_mod_cast ht
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, twistTranslate_val,
    twistTranslate_val, ModularForm.val_frickeGL, W.alGL_coe,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix γ, Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [γ, ModularForm.AtkinLehnerDatum.mat, Matrix.mul_apply, Matrix.natCast_apply,
      Fin.sum_univ_two] <;> field_simp
  · linear_combination (-(r * A : ℝ)) * hb'
  · linear_combination hb' - (A * W.a - W.R * W.b : ℝ) * ht'
  · linear_combination (-(A * d : ℝ)) * hb'
  · exact Or.inr (by ring)

end Matrices

-- A sum weighted by a Dirichlet character runs over the units.
private lemma sum_smul_eq_sum_units {d : ℕ} [NeZero d] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (χ : DirichletCharacter ℂ d) (F : ZMod d → E) :
    ∑ u : ZMod d, χ u • F u = ∑ u : (ZMod d)ˣ, χ u • F u := by
  refine (Fintype.sum_of_injective ((↑) : (ZMod d)ˣ → ZMod d) Units.val_injective _ _
    (fun u hu => ?_) fun _ => rfl).symm
  rw [χ.map_nonunit fun h => hu ⟨h.unit, h.unit_spec⟩, zero_smul]

/-- **Fricke action on the sum of translates.** Let $N=AB$ and $d$ be positive integers with
$A$ coprime to $d$ and $B\mid d$. Let $f$ be a weight-two cusp form for $\Gamma_0(N)$ and
$\chi$ a primitive Dirichlet character modulo $d$ taking values in $\{0,1,-1\}$, including
the trivial character for $d=1$. For a function $h$ put

$$D_\chi h(z)=\frac{\sum_{u\bmod d}\chi(u)h(z+u/d)}{\sum_{u\bmod d}\chi(u)e^{2\pi i u/d}}.$$

For integers $a,b$ with $Aa-Bb=1$, there exists a weight-two cusp form $g$ on $\Gamma_0(N)$
given by $g(z)=A(Nz+A)^{-2}f((Aa z+b)/(Nz+A))$. With $L=Ad^2$, for all $z$ in the upper
half-plane,

$$\frac{1}{Lz^2}(D_\chi f)(-1/(Lz))=\chi(-A)(D_\chi g)(z).$$ -/
public theorem twistFun_slash_frickeGL
    {N A d : ℕ} [NeZero N] [NeZero A] [NeZero d] (f : CuspForm (Gamma0 N) 2)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (W : ModularForm.AtkinLehnerDatum N A) (hA : A.Coprime d) (hB : W.R ∣ d) :
    ∃ g : CuspForm (Gamma0 N) 2, ⇑g = ModularForm.alSlash W 2 ⇑f ∧
      twistFun 2 f χ ∣[(2 : ℤ)] ModularForm.frickeGL (A * d ^ 2) =
        χ (-(A : ZMod d)) • twistFun 2 g χ := by
  -- The identity holds without primitivity: if the Gauss sum vanishes, both sides are zero.
  have _ := hχ
  obtain ⟨g, hg⟩ := exists_coe_eq_alSlash f W
  refine ⟨g, hg, ?_⟩
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hσ : UpperHalfPlane.σ (ModularForm.frickeGL (A * d ^ 2)) = .refl ℝ ℂ := by
    have hpos : 0 < ((ModularForm.frickeGL (A * d ^ 2)).det : ℝ) := by
      rw [ModularForm.det_frickeGL]
      exact_mod_cast NeZero.pos (A * d ^ 2)
    simp only [UpperHalfPlane.σ, hpos, ↓reduceIte]
  have hslash : ∀ r s : ℕ, (d : ℤ) ∣ A * r * s + 1 →
      (⇑f ∣[(2 : ℤ)] twistTranslate ((r : ℚ) / d)) ∣[(2 : ℤ)] ModularForm.frickeGL (A * d ^ 2) =
        ⇑g ∣[(2 : ℤ)] twistTranslate ((s : ℚ) / d) := by
    intro r s hrs
    obtain ⟨γ, hγ, h⟩ := exists_twistTranslate_mul_frickeGL W hB hd hrs
    rw [← SlashAction.slash_mul, h, SlashAction.slash_mul, ModularForm.slash_scalar_natCast,
      sub_self, zpow_zero, one_smul, SlashAction.slash_mul, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ), hg,
      ModularForm.alSlash_def]
  let α : (ZMod d)ˣ := ZMod.unitOfCoprime A hA
  have hα : (α : ZMod d) = A := ZMod.coe_unitOfCoprime A hA
  rw [twistFun, twistFun, smul_comm (χ _), ModularForm.smul_slash, hσ, SlashAction.sum_slash,
    hquad.inv]
  simp only [ModularForm.smul_slash, hσ, ContinuousAlgEquiv.refl_apply]
  congr 1
  rw [sum_smul_eq_sum_units, sum_smul_eq_sum_units, Finset.smul_sum]
  refine Fintype.sum_equiv ((Equiv.mulLeft (-α)).trans (Equiv.inv _)) _ _ fun u => ?_
  set v : (ZMod d)ˣ := (-α * u)⁻¹ with hv
  have huv : (A : ZMod d) * u * v = -1 := by
    have h : -α * u * v = 1 := mul_inv_cancel _
    have h' := congrArg (Units.val : (ZMod d)ˣ → ZMod d) h
    simp only [Units.val_mul, Units.val_neg, hα, Units.val_one] at h'
    linear_combination -h'
  have hdvd : (d : ℤ) ∣ A * ((u : ZMod d).val : ℤ) * ((v : ZMod d).val : ℤ) + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, huv, neg_add_cancel]
  have hχu : χ (-(A : ZMod d)) * χ v = χ u := by
    have hu : χ u * χ u = 1 := by
      rw [← sq, ← MulChar.pow_apply_coe, hquad.sq_eq_one, MulChar.one_apply_coe]
    have h1 : χ (-(A : ZMod d)) * χ v * χ u = 1 := by
      rw [← map_mul, ← map_mul, show -(A : ZMod d) * v * u = 1 by linear_combination -huv,
        map_one]
    linear_combination χ u * h1 - χ (-(A : ZMod d)) * χ v * hu
  change χ u • ((⇑f ∣[(2 : ℤ)] twistTranslate (((u : ZMod d).val : ℚ) / d)) ∣[(2 : ℤ)]
      ModularForm.frickeGL (A * d ^ 2)) =
    χ (-(A : ZMod d)) • χ v • (⇑g ∣[(2 : ℤ)] twistTranslate (((v : ZMod d).val : ℚ) / d))
  rw [hslash _ _ hdvd, smul_smul, hχu]

end CuspForm
