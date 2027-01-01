/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.TraceGamma0Cosets
public import MathlibExt.NumberTheory.ModularForms.HeckeOperator
public import MathlibExt.NumberTheory.ModularForms.FrickeCuspForm

/-!
# The Fricke-conjugated trace from `Γ₀(pM)` to `Γ₀(M)`

Let `p` be a prime, `M` a positive integer, `N = pM`, and `f ∈ S₂(Γ₀(N))`. Write
`W_N = !![0, -1; N, 0]` (`ModularForm.frickeGL`). Conjugating the trace of `W_N f` to level `M` by
`W_M` gives:

* if `p ∣ M`, the Hecke operator `U_p f`
  (`CuspForm.trace_fricke_slash_frickeGL_of_sq_dvd`);
* if `p ∤ M`, so that `p a - M b = 1` for an Atkin–Lehner datum `W`, `U_p f` plus the
  Atkin–Lehner slash `f ∣ W` (`CuspForm.trace_fricke_slash_frickeGL_of_atkinLehnerDatum`).

Both follow from the coset representatives `L_j = !![1, 0; -M j, 1]` and `δ = !![a, b; M, p]` of
`CuspForm.coe_trace_Gamma0_of_dvd_div` and `CuspForm.coe_trace_Gamma0_of_atkinLehnerDatum`, and
two matrix identities:

* `W_N L_j W_M = (-1) · !![1, j; 0, p] · M`;
* `W_N δ W_M = γ' · W · M` with `γ' = !![-p - M, a + b; N (a + b), -M b² - p a²] ∈ Γ₀(N)`.

The scalar `M` acts trivially in weight two.

## References

* S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level with applications to
  Monsky's Hecke-stable filtration*, arXiv:1808.04588v2 (2018), §4, p. 8: the trace (4.1) from
  level `Nℓ` to level `N`, `ℓ ∤ N`, and the formula `Tr_ℓ f = f + ℓ^{1−k/2} U_ℓ w_ℓ f` stated
  after it. The identities here are formulas of the same kind, proved directly from the coset
  representatives.
-/

@[expose] public section

set_option autoImplicit false

open Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace CuspForm

-- `W_N L_j W_M = (-1) · !![1, j; 0, p] · M` for `N = pM`.
private lemma frickeGL_mul_lower_mul_frickeGL {p M N : ℕ} [NeZero N] [NeZero M] (hp0 : p ≠ 0)
    (hNM : N = p * M) (j : ℕ) (g : SL(2, ℤ))
    (hg : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -((M : ℤ) * j), 1]) :
    frickeGL N * (SpecialLinearGroup.mapGL ℝ g * frickeGL M) =
      SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) * heckeUpperMatrix p j *
        GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (M : ℝ) (Nat.cast_ne_zero.2 (NeZero.ne M))) := by
  have hN : (N : ℝ) = p * M := by exact_mod_cast hNM
  ext a b
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, val_frickeGL, val_frickeGL,
    val_heckeUpperMatrix hp0, SpecialLinearGroup.mapGL_coe_matrix,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe,
    SpecialLinearGroup.map_apply_coe, hg,
    show ((GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (M : ℝ)
      (Nat.cast_ne_zero.2 (NeZero.ne M))) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.scalar (Fin 2) (M : ℝ) from rfl]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.natCast_apply, hN, mul_comm]

-- `γ' = !![-p - M, a + b; pM (a + b), -M b² - p a²] ∈ SL(2, ℤ)`.
private def frickeConjSL {N p : ℕ} (W : AtkinLehnerDatum N p) : SL(2, ℤ) :=
  ⟨!![-(p : ℤ) - W.R, W.a + W.b; (p : ℤ) * W.R * (W.a + W.b), -(W.R : ℤ) * W.b ^ 2 - p * W.a ^ 2],
    by rw [det_fin_two_of]; linear_combination ((p : ℤ) * W.a - W.R * W.b + 1) * W.bezout⟩

private lemma coe_frickeConjSL {N p : ℕ} (W : AtkinLehnerDatum N p) :
    ((frickeConjSL W : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-(p : ℤ) - W.R, W.a + W.b; (p : ℤ) * W.R * (W.a + W.b),
        -(W.R : ℤ) * W.b ^ 2 - p * W.a ^ 2] := rfl

private lemma frickeConjSL_mem {N p : ℕ} [NeZero N] (W : AtkinLehnerDatum N p) :
    frickeConjSL W ∈ Gamma0 N := by
  have hNZ : (N : ℤ) = p * W.R := by exact_mod_cast W.hM
  refine Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ?_)
  rw [coe_frickeConjSL, hNZ]
  exact ⟨W.a + W.b, rfl⟩

-- `W_N δ W_M = γ' · W · M` for `N = pM`, `δ = !![a, b; M, p]`.
private lemma frickeGL_mul_alCoset_mul_frickeGL {N p : ℕ} [NeZero N] (W : AtkinLehnerDatum N p)
    [NeZero W.R] (g : SL(2, ℤ))
    (hg : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![W.a, W.b; (W.R : ℤ), (p : ℤ)]) :
    frickeGL N * (SpecialLinearGroup.mapGL ℝ g * frickeGL W.R) =
      SpecialLinearGroup.mapGL ℝ (frickeConjSL W) * W.alGL *
        GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (W.R : ℝ) (Nat.cast_ne_zero.2 (NeZero.ne W.R))) := by
  have hN : (N : ℝ) = p * W.R := by exact_mod_cast W.hM
  have hb : (p : ℝ) * W.a - W.R * W.b = 1 := by exact_mod_cast W.bezout
  ext a b
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, val_frickeGL, val_frickeGL,
    AtkinLehnerDatum.alGL_coe, AtkinLehnerDatum.mat.eq_1, SpecialLinearGroup.mapGL_coe_matrix,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe,
    SpecialLinearGroup.map_apply_coe, hg, coe_frickeConjSL,
    show ((GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (W.R : ℝ)
      (Nat.cast_ne_zero.2 (NeZero.ne W.R))) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.scalar (Fin 2) (W.R : ℝ) from rfl]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.natCast_apply, hN]
  · linear_combination ((p : ℝ) * W.R) * hb
  · linear_combination (-(W.R : ℝ)) * hb
  · linear_combination (-(p : ℝ) * W.R ^ 2 * W.b) * hb
  · linear_combination ((p : ℝ) * W.R * W.a) * hb

-- `(f ∣ W_N) ∣ δ ∣ W_M = f ∣ W` in weight two.
private lemma fricke_slash_alCoset_slash_frickeGL {N p : ℕ} [NeZero N]
    (W : AtkinLehnerDatum N p) [NeZero W.R] (f : CuspForm (Gamma0 N) 2) (g : SL(2, ℤ))
    (hg : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![W.a, W.b; (W.R : ℤ), (p : ℤ)]) :
    (⇑(fricke N 2 f) ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ g) ∣[(2 : ℤ)] frickeGL W.R =
      alSlash W 2 ⇑f := by
  rw [coe_fricke, ← SlashAction.slash_mul, ← SlashAction.slash_mul,
    frickeGL_mul_alCoset_mul_frickeGL W g hg, SlashAction.slash_mul, slash_scalar_natCast,
    SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _
      (frickeConjSL_mem W)), sub_self, zpow_zero, one_smul, alSlash_def]

-- `(f ∣ W_N) ∣ L_j ∣ W_M = f ∣ !![1, j; 0, p]` in weight two.
private lemma fricke_slash_lower_slash_frickeGL {p M N : ℕ} [NeZero N] [NeZero M]
    (hp0 : p ≠ 0) (hNM : N = p * M) (f : CuspForm (Gamma0 N) 2) (j : ℕ) (g : SL(2, ℤ))
    (hg : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -((M : ℤ) * j), 1]) :
    (⇑(fricke N 2 f) ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ g) ∣[(2 : ℤ)] frickeGL M =
      ⇑f ∣[(2 : ℤ)] heckeUpperMatrix p j := by
  rw [coe_fricke, ← SlashAction.slash_mul, ← SlashAction.slash_mul,
    frickeGL_mul_lower_mul_frickeGL hp0 hNM j g hg, SlashAction.slash_mul, slash_scalar_natCast,
    SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _
      (Gamma0_mem.2 (by simp))), sub_self, zpow_zero, one_smul]

/-- **The Fricke-conjugated trace for `p ∣ M`.** Let `p` be a prime, `M` a positive integer with
`p ∣ M`, `N = pM` and `f ∈ S₂(Γ₀(N))`. Then `(Tr_{Γ₀(N)}^{Γ₀(M)} (W_N f)) ∣ W_M = U_p f` in weight
two. -/
theorem trace_fricke_slash_frickeGL_of_sq_dvd {p M N : ℕ} [NeZero N] [NeZero M]
    (hp : p.Prime) (hNM : N = p * M) (hpM : p ∣ M) (f : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) (fricke N 2 f))
        ∣[(2 : ℤ)] frickeGL M = ⇑(heckeULin 2 (Dvd.intro M hNM.symm) f) := by
  rw [coe_trace_Gamma0_of_dvd_div hp hNM hpM, SlashAction.sum_slash, coe_heckeULin_apply,
    heckeU_def, ← Fin.sum_univ_eq_sum_range (fun j => ⇑f ∣[(2 : ℤ)] heckeUpperMatrix p j) p]
  exact Finset.sum_congr rfl fun j _ =>
    fricke_slash_lower_slash_frickeGL hp.ne_zero hNM f j _ rfl

/-- **The Fricke-conjugated trace for `p ∤ M`.** Let `p` be a prime, `M` a positive integer,
`N = pM`, `f ∈ S₂(Γ₀(N))` and `W` an Atkin–Lehner datum, `p a - M b = 1`. Then
`(Tr_{Γ₀(N)}^{Γ₀(M)} (W_N f)) ∣ W_M = U_p f + f ∣ W` in weight two. -/
theorem trace_fricke_slash_frickeGL_of_atkinLehnerDatum {p N : ℕ} [NeZero N] (hp : p.Prime)
    (W : AtkinLehnerDatum N p) [NeZero W.R] (f : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 W.R)) (fricke N 2 f))
        ∣[(2 : ℤ)] frickeGL W.R =
      ⇑(heckeULin 2 (Dvd.intro W.R W.hM.symm) f) + alSlash W 2 ⇑f := by
  rw [coe_trace_Gamma0_of_atkinLehnerDatum hp W, SlashAction.add_slash, SlashAction.sum_slash,
    coe_heckeULin_apply, heckeU_def,
    ← Fin.sum_univ_eq_sum_range (fun j => ⇑f ∣[(2 : ℤ)] heckeUpperMatrix p j) p]
  congr 1
  · exact Finset.sum_congr rfl fun j _ =>
      fricke_slash_lower_slash_frickeGL hp.ne_zero W.hM f j _ rfl
  · exact fricke_slash_alCoset_slash_frickeGL W f _ rfl

end CuspForm

end
