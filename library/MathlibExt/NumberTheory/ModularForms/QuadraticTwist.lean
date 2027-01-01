/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CharacterTwist
public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0
import MathlibExt.NumberTheory.ModularForms.QCoeffExt
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# The quadratic twist of a weight-two newform

Let `N, d ≥ 1`, let `f` be a normalized newform of weight `2` on `Γ₀(N)`
(`CuspForm.IsGamma0Newform`) and let `χ` be a primitive quadratic character modulo `d`. The
normalized sum of translates `CuspForm.twistFun 2 f χ` is a cusp form of weight `2` on
`Γ₀(lcm(N, d²))` with `n`-th coefficient `χ(n) aₙ(f)` for `n ≥ 1`, and `T_p` multiplies it by
`χ(p) a_p(f)` for every prime `p` not dividing `lcm(N, d²)`
(`CuspForm.IsGamma0Newform.exists_twistFun_heckeTLin`).

## References

The result is classical; see, for example, A. O. L. Atkin and J. Lehner, *Hecke operators on
`Γ₀(m)`*, Math. Ann. 185 (1970), 134–160, and G. Shimura, *Introduction to the Arithmetic Theory
of Automorphic Functions* (1971). This formalisation makes no claim of independence or priority.
-/

@[expose] public section

open CongruenceSubgroup ModularFormClass ModularForm UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace CuspForm

-- Let `d ≥ 1`, let `γ = [[a, b], [c, e]] ∈ Γ₀(N)` with `d² ∣ c`, and let `x, y` be natural numbers
-- with `y ≡ e² x` modulo `d`. Then `[[1, x/d], [0, 1]] γ [[1, y/d], [0, 1]]⁻¹` lies in `Γ₀(N)`.
private lemma exists_twistTranslate_mul_mapGL {N d : ℕ} [NeZero d] {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (hγd : γ ∈ Gamma0 (d ^ 2)) {x y : ℕ}
    (hxy : (y : ZMod d) = (γ 1 1 : ZMod d) ^ 2 * x) :
    ∃ γ' ∈ Gamma0 N, twistTranslate (x / d) * mapGL ℝ γ =
      mapGL ℝ γ' * twistTranslate (y / d) := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγd)
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - γ 1 1 ^ 2 * x) d).1
    (by push_cast; rw [hxy, sub_self])
  push_cast at hm
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * (d ^ 2 * m) = 1 := by
    rw [← hm, ← Matrix.det_fin_two, γ.det_coe]
  obtain ⟨γ', hγ'⟩ : ∃ γ' : SL(2, ℤ), (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0 + x * d * m, γ 0 1 - x * γ 1 1 * γ 0 1 * d * m - γ 0 0 * t - x * y * m;
        γ 1 0, γ 1 1 - d * m * y] := by
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [Matrix.det_fin_two_of, hm]
    linear_combination (1 - x * d * m * γ 1 1) * hdet - γ 0 0 * d * m * ht
  refine ⟨γ', by simpa [Gamma0_mem, hγ'] using hγ, ?_⟩
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  replace hm : (γ 1 0 : ℝ) = d ^ 2 * m := by exact_mod_cast hm
  replace ht : (y : ℝ) - γ 1 1 ^ 2 * x = d * t := by exact_mod_cast ht
  replace hdet : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * (d ^ 2 * m) = 1 := by exact_mod_cast hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twistTranslate_val, Matrix.mul_apply, hγ', hm] <;> field_simp
  · linear_combination -(x * γ 1 1 * hdet) - γ 0 0 * ht
  · ring

-- Let `d ≥ 1`, let `f` be invariant of weight `k` under `Γ₀(N)`, and let `χ` be a character modulo
-- `d` with values in `{0, 1, -1}`. Then `twistFun k f χ` is invariant of weight `k` under
-- `Γ₀(lcm(N, d²))`.
private lemma twistFun_slash_eq_self {N d : ℕ} [NeZero d] {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F (Gamma0 N) k] (f : F) {χ : DirichletCharacter ℂ d}
    (hquad : χ.IsQuadratic) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (Nat.lcm N (d ^ 2))) :
    twistFun k f χ ∣[k] γ = twistFun k f χ := by
  have hγN : γ ∈ Gamma0 N := Gamma0_le_Gamma0_of_dvd (Nat.dvd_lcm_left _ _) hγ
  have hγd : γ ∈ Gamma0 (d ^ 2) := Gamma0_le_Gamma0_of_dvd (Nat.dvd_lcm_right _ _) hγ
  -- the lower right entry of `γ`, a unit modulo `d`
  let e : (ZMod d)ˣ := gamma0Units d ⟨γ, Gamma0_le_Gamma0_of_dvd (dvd_pow_self d two_ne_zero) hγd⟩
  have hχ (u : ZMod d) : χ⁻¹ ((e ^ 2 : (ZMod d)ˣ) * u) = χ⁻¹ u := by
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow, ← MulChar.pow_apply_coe, hquad.inv,
      hquad.sq_eq_one, MulChar.one_apply_coe, one_mul]
  rw [twistFun, SL_smul_slash, SlashAction.sum_slash]
  congr 1
  refine Fintype.sum_equiv (Units.mulLeft (e ^ 2)) _ _ fun u => ?_
  obtain ⟨γ', hγ', h⟩ := exists_twistTranslate_mul_mapGL hγN hγd
    (x := u.val) (y := ((e ^ 2 : (ZMod d)ˣ) * u).val) (by simp [e, Gamma0Map])
  rw [SL_smul_slash, Units.mulLeft_apply, hχ]
  change χ⁻¹ u • (_ ∣[k] mapGL ℝ γ) = _
  rw [← SlashAction.slash_mul, h, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ')]

/-- **The explicit quadratic twist at the least common multiple.** Let $N,d\ge 1$ be integers.
Let $f$ be a weight-two cusp form on $\Gamma_0(N)$ orthogonal to the old forms, with
$a_1(f)=1$ and $T_p f=a_p(f)f$ at each prime $p\nmid N$. Here $a_n$ is the coefficient of
$q^n$ at infinity, $q=e^{2\pi i z}$. Let $\chi$ be a primitive Dirichlet character modulo $d$
with values in $\{0,1,-1\}$, including the trivial character when $d=1$. Put
$L=\operatorname{lcm}(N,d^2)$ and $G=\sum_{u\bmod d}\chi(u)e^{2\pi i u/d}$.
There is a weight-two cusp form $h$ on $\Gamma_0(L)$ given by

$$h(z)=G^{-1}\sum_{u\bmod d}\chi(u) f(z+u/d).$$

It satisfies $a_n(h)=\chi(n)a_n(f)$ for every integer $n\ge 1$ and
$T_p h=\chi(p)a_p(f)h$ for every prime $p\nmid L$. This does not assert newness at $L$. -/
theorem IsGamma0Newform.exists_twistFun_heckeTLin
    {N d : ℕ} [NeZero N] [NeZero d] {f : CuspForm (Gamma0 N) 2} (hf : IsGamma0Newform f)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃ h : CuspForm (Gamma0 (Nat.lcm N (d ^ 2))) 2, ⇑h = twistFun 2 f χ ∧
      (∀ n : ℕ, 1 ≤ n → qCoeff ⇑h n = χ n * qCoeff ⇑f n) ∧
      ∀ (p : ℕ) (hp : p.Prime) (hpL : ¬ p ∣ Nat.lcm N (d ^ 2)),
        heckeTLin 2 hp hpL h = (χ p * qCoeff ⇑f p) • h := by
  have : NeZero (Nat.lcm N (d ^ 2)) :=
    ⟨Nat.lcm_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne d))⟩
  let h : CuspForm (Gamma0 (Nat.lcm N (d ^ 2))) 2 :=
    { toFun := twistFun 2 f χ
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        exact twistFun_slash_eq_self f hquad hγ
      holo' := twistFun_mdifferentiable f χ
      zero_at_cusps' := fun hc =>
        twistFun_isZeroAt f χ ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).1 hc) }
  have hcoeff (n : ℕ) : qCoeff ⇑h n = χ n * qCoeff ⇑f n :=
    (ModularFormClass.qExpansion_coeff_unique (f := h) one_pos (one_mem_strictPeriods_Gamma0 _)
      (twistFun_hasSum f (one_mem_strictPeriods_Gamma0 N) hχ) n).symm
  refine ⟨h, rfl, fun n _ => hcoeff n, fun p hp hpL => ?_⟩
  have hpN : ¬ p ∣ N := fun hd => hpL (hd.trans (Nat.dvd_lcm_left _ _))
  have hpd : ¬ p ∣ d := fun hd =>
    hpL ((hd.trans (dvd_pow_self d two_ne_zero)).trans (Nat.dvd_lcm_right _ _))
  have hχp : χ p ^ 2 = 1 := by
    have hu : IsUnit (p : ZMod d) :=
      (ZMod.isUnit_iff_coprime p d).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd)
    rw [← hu.unit_spec, ← MulChar.pow_apply_coe, hquad.sq_eq_one, MulChar.one_apply_coe]
  refine eq_of_forall_qCoeff_eq (one_mem_strictPeriods_Gamma0 _) fun n => ?_
  -- `a_{np}(f) + p a_{n/p}(f) = a_p(f) a_n(f)`, where the second term is there only if `p ∣ n`
  have hfn := congrArg (fun g : CuspForm (Gamma0 N) 2 => qCoeff ⇑g n) (hf.2.2 p hp hpN)
  rw [coe_heckeTLin_apply, qCoeff_heckeT _ (one_mem_strictPeriods_Gamma0 _) hp.ne_zero,
    coeffHeckeT_apply, qCoeff_smul] at hfn ⊢
  rw [hcoeff, hcoeff, hcoeff, Nat.cast_mul, map_mul]
  by_cases hpn : p ∣ n
  · obtain ⟨m, rfl⟩ := hpn
    rw [ite_eq_left (Dvd.intro m rfl), Nat.mul_div_cancel_left _ hp.pos] at hfn ⊢
    rw [Nat.cast_mul, map_mul]
    linear_combination χ m * hfn +
      (χ m * qCoeff ⇑f (p * m * p) - χ m * qCoeff ⇑f p * qCoeff ⇑f (p * m)) * hχp
  · rw [ite_eq_right hpn, add_zero] at hfn ⊢
    linear_combination χ n * χ p * hfn

end CuspForm

end
