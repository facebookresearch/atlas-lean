/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.JExpansion
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# The integral index of the Eisenstein monomials

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §§4–5, Propositions 4.16 and 5.26.
-/
open ModularFormClass UpperHalfPlane EisensteinSeries Finset
open scoped MatrixGroups
namespace ModularForm
private abbrev M (w : ℕ) :=
  ModularForm 𝒮ℒ (w : ℤ)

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
  zero_mem' := by intro n; exact ⟨0, by simp⟩
  add_mem' := by
    intro f g h k n; obtain ⟨i, e⟩ := h n; obtain ⟨j, u⟩ := k n
    exact ⟨i + j, by rw [Int.cast_add, e, u, map_add]⟩
  smul_mem' := by
    intro a f h n; obtain ⟨i, e⟩ := h n
    exact ⟨a * i, by rw [Int.cast_mul, e, map_zsmul]; simp⟩

private abbrev wt (a b m : ℕ) :=
  4 * a + 6 * b + 12 * m

private noncomputable abbrev delta : M 12 :=
  CuspForm.discriminant

private noncomputable def mon (a b j w : ℕ) (h : 12 * j + 4 * a + 6 * b = w) : M w :=
  mcast
    (by exact_mod_cast (show j * 12 + a * 4 + b * 6 = w by omega) :
      (j : ℤ) * 12 + a * 4 + b * 6 = w)
    (((delta.pow j).mul (E₄.pow a)).mul (E₆.pow b))

private lemma monVal (a b j w h z) :
    mon a b j w h z = discriminant z ^ j * E₄ z ^ a * E₆ z ^ b := by simp [mon, delta]

private lemma monQ (a b j w h) :
    qs w (mon a b j w h) =
      PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.X ^ j *
          (ModularCurve.dedekindEtaUnit ^ j * ModularCurve.eisenstein4 ^ a *
            TateCurve.eisenstein6 ^ b)) := by
  let F := ((delta.pow j).mul (E₄.pow a)).mul (E₆.pow b); change qExpansion 1 F = _
  rw [show qExpansion 1 F = _ from
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL _ _,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  change
    (qExpansion 1 discriminant) ^ _ * (qExpansion 1 E₄) ^ _ * (qExpansion 1 E₆) ^ _ = _
  rw [ModularCurve.qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit,
    ModularCurve.qExpansion_E4_eq_map_eisenstein4,
    ModularCurve.qExpansion_E6_eq_map_eisenstein6]
  simp only [map_mul, map_pow, mul_pow]; ring

private noncomputable def monZ (a b j w : ℕ) (h : 12 * j + 4 * a + 6 * b = w) :
    lattice w :=
  ⟨mon a b j w h, by
    change ∀ n, ∃ z : ℤ, (z : ℂ) = _; intro n
    refine
      ⟨(PowerSeries.X ^ j *
              (ModularCurve.dedekindEtaUnit ^ j * ModularCurve.eisenstein4 ^ a *
                TateCurve.eisenstein6 ^ b)).coeff
          n,
        ?_⟩
    change _ = PowerSeries.coeff n (qs w (mon a b j w h))
    rw [monQ, PowerSeries.coeff_map]; rfl⟩

private noncomputable abbrev fam (a b m : ℕ) (i : Fin (m + 1)) :=
  monZ (a + 3 * (m - i)) b i (wt a b m) (by dsimp [wt]; have := i.isLt; omega)

private noncomputable abbrev old (a b m : ℕ) (i : Fin (m + 1)) :=
  monZ (a + 3 * (m - i)) (b + 2 * i) 0 (wt a b m) (by dsimp [wt]; have := i.isLt; omega)

private lemma pivot (a b m : ℕ) (i : Fin (m + 1)) (n : ℕ) (h : n ≤ i) :
    cf n (fam a b m i).val = if n = i then 1 else 0 := by
  change
    PowerSeries.coeff n (qs _ (mon _ _ _ _ (by dsimp [wt]; have := i.isLt; omega))) = _
  rw [monQ, PowerSeries.coeff_map, PowerSeries.coeff_X_pow_mul']
  rcases lt_or_eq_of_le h with lt | rfl
  · simp [lt.ne, lt.not_ge]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ModularCurve.constantCoeff_dedekindEtaUnit, ModularCurve.constantCoeff_eisenstein4,
      TateCurve.constantCoeff_eisenstein6]

private lemma dim (a b m : ℕ) (ha : a ≤ 2) (hb : b ≤ 1) :
    Module.finrank ℂ (M (wt a b m)) = m + 1 := by
  have ev : Even (wt a b m) := ⟨2 * a + 3 * b + 6 * m, by dsimp [wt]; omega⟩
  have h := dimension_level_one _ ev; rw [← Module.finrank_eq_rank] at h
  have d :
    Module.finrank ℂ (M (wt a b m)) =
      if (wt a b m) % 12 = 2 then (wt a b m) / 12 else (wt a b m) / 12 + 1 := by
    split_ifs with e
    · simp only [show wt a b m ≡ 2 [MOD 12] from e, ite_true] at h; exact_mod_cast h
    · simp only [show ¬wt a b m ≡ 2 [MOD 12] from e, ite_false] at h; exact_mod_cast h
  rw [d]; dsimp [wt]; interval_cases a <;> interval_cases b <;> split_ifs <;> omega

private noncomputable def intcf {w : ℕ} (n : ℕ) (f : lattice w) : ℤ :=
  (f.property n).choose

private lemma castcf {w : ℕ} (n : ℕ) (f : lattice w) : (intcf n f : ℂ) = cf n f.val :=
  (f.property n).choose_spec

private noncomputable def jets (a b m : ℕ) : lattice (wt a b m) →ₗ[ℤ] (Fin (m + 1) → ℤ)
    where
  toFun f i := intcf i f
  map_add' f
    g := by
    funext i; apply Int.cast_injective (α := ℂ)
    change (intcf i (f + g) : ℂ) = ((intcf i f + intcf i g : ℤ) : ℂ)
    rw [Int.cast_add, castcf, castcf, castcf]; exact map_add ..
  map_smul' c
    f := by
    funext i; apply Int.cast_injective (α := ℂ)
    change (intcf i (c • f) : ℂ) = ((c * intcf i f : ℤ) : ℂ)
    rw [Int.cast_mul, castcf, castcf]; change cf i (c • f.val) = _; rw [map_zsmul]; simp

private lemma jval (a b m : ℕ) (i j : Fin (m + 1)) (h : j ≤ i) :
    jets a b m (fam a b m i) j = if j = i then 1 else 0 := by
  apply Int.cast_injective (α := ℂ); change (intcf j _ : ℂ) = _
  rw [castcf, pivot _ _ _ _ _ h]; by_cases u : j = i <;> simp [u, Fin.val_inj]

private noncomputable abbrev lin (a b m : ℕ) :=
  (Module.Basis.constr (Pi.basisFun ℤ (Fin (m + 1))) ℤ (fam a b m))

private lemma atOne (a b m : ℕ) (i : Fin (m + 1)) :
    lin a b m (Pi.single i 1) = fam a b m i := by
  simpa only [Pi.basisFun_apply] using
    (Module.Basis.constr_basis (Pi.basisFun ℤ (Fin (m + 1))) ℤ (fam a b m) i)

private lemma solve (a b m : ℕ) : Function.Surjective ((jets a b m).comp (lin a b m)) := by
  intro v; let A := (jets a b m).comp (lin a b m)
  have step (k : ℕ) (hk : k ≤ m + 1) : ∃ u, ∀ i : Fin (m + 1), i.val < k → A u i = v i := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      let i : Fin (m + 1) := ⟨k, by omega⟩; obtain ⟨u, hu⟩ := ih (by omega)
      refine ⟨u + (v i - A u i) • Pi.single i 1, ?_⟩; intro j jh; rw [map_add, map_smul]
      change A u j + (v i - A u i) * A (Pi.single i 1) j = _
      have ev : A (Pi.single i 1) j = if j = i then 1 else 0 := by
        change jets a b m (lin a b m _) j = _
        rw [atOne, jval _ _ _ _ _ (show j ≤ i by exact Nat.le_of_lt_succ jh)]
      by_cases ji : j = i
      · rw [ev, ite_eq_left ji, ji]; ring
      · rw [ev, ite_eq_right ji,
          hu j (by have ne : j.val ≠ k := fun e => ji (Fin.ext e); omega)]
        ring
  obtain ⟨u, h⟩ := step (m + 1) le_rfl; exact ⟨u, funext fun i => h _ i.isLt⟩

private noncomputable abbrev cj (a b m : ℕ) : M (wt a b m) →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
  LinearMap.pi fun i => cf i.val

private lemma ji (a b m : ℕ) (ha : a ≤ 2) (hb : b ≤ 1) :
    Function.Injective (jets a b m) := by
  classical
  have js : Function.Surjective (jets a b m) := fun v => by
    obtain ⟨u, e⟩ := solve a b m v; exact ⟨lin a b m u, e⟩
  have ij : Function.Injective (cj a b m) := by
    apply
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [dim a b m ha hb] :
            Module.finrank ℂ (M (wt a b m)) = Module.finrank ℂ (Fin (m + 1) → ℂ))).mpr
    intro v; choose u hu using fun i : Fin (m + 1) => js (Pi.single i 1)
    refine ⟨∑ i, v i • (u i).val, ?_⟩; rw [map_sum]; funext j
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have ev (i : Fin (m + 1)) : cj a b m (u i).val j = if j = i then 1 else 0 := by
      have e := congrArg (Int.cast (R := ℂ)) (congrFun (hu i) j)
      change ((intcf j (u i) : ℤ) : ℂ) = _ at e; rw [castcf] at e; change cf j.val _ = _
      rw [e]; by_cases h : j = i <;> simp_all
    simp [ev]
  intro x y e; apply Subtype.ext; apply ij; funext i
  exact
    (castcf i x).symm.trans
      ((congrArg (Int.cast (R := ℂ)) (congrFun e i)).trans (castcf i y))

private noncomputable def basis (a b m : ℕ) (ha : a ≤ 2) (hb : b ≤ 1) :
    Module.Basis (Fin (m + 1)) ℤ (lattice (wt a b m)) :=
  (Pi.basisFun ℤ _).map
    (LinearEquiv.ofBijective (lin a b m)
      ⟨fun _ _ e =>
        IsNoetherian.injective_of_surjective_endomorphism _ (solve a b m)
          (congrArg (jets a b m) e),
        fun f => by
        obtain ⟨v, e⟩ := solve a b m (jets a b m f)
        exact ⟨v, ji a b m ha hb e⟩⟩)

private lemma bas (a b m ha hb i) : basis a b m ha hb i = fam a b m i := by
  simp only [basis, Module.Basis.map_apply, Pi.basisFun_apply]; exact atOne ..

private noncomputable abbrev scaled (a b m : ℕ) (i : Fin (m + 1)) : lattice (wt a b m) :=
  (1728 ^ (i : ℕ) : ℤ) • fam a b m i

private lemma swap {w m : ℕ} (U V : Fin (m + 1) → lattice w) (h z t : ℍ → ℂ)
    (eu : ∀ i x, (U i).val x = h x * z x ^ (m - i) * t x ^ (i : ℕ))
    (ev : ∀ i x, (V i).val x = h x * z x ^ (m - i) * (z x - t x) ^ (i : ℕ)) :
    Submodule.span ℤ (Set.range V) ≤ Submodule.span ℤ (Set.range U) := by
  classical
  apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩
  let ix (i : Fin (j.val + 1)) : Fin (m + 1) :=
    ⟨i.val, by have := j.isLt; have := i.isLt; omega⟩
  let c (i : Fin (j.val + 1)) : ℤ := (-1) ^ i.val * (j.val.choose i.val : ℤ)
  have e : V j = ∑ i, c i • U (ix i) := by
    apply Subtype.ext; apply DFunLike.ext; intro x
    rw [Submodule.coe_sum, FunLike.coe_sum]
    simp only [Finset.sum_apply, Submodule.coe_smul_of_tower, FunLike.coe_smul,
      zsmul_eq_mul, ev]
    rw [show z x - t x = -t x + z x by ring, add_pow, ← Fin.sum_univ_eq_sum_range,
      Finset.mul_sum]
    apply sum_congr rfl; intro i _; dsimp [ix, c]; push_cast; rw [neg_pow]
    have e : m - j + (j - i) = m - i := by have := j.isLt; have := i.isLt; omega
    rw [eu]; dsimp only; rw [← e, pow_add]; ring
  rw [e]
  exact
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma spans (a b m : ℕ) :
    Submodule.span ℤ (Set.range (old a b m)) =
      Submodule.span ℤ (Set.range (scaled a b m)) := by
  let h (x : ℍ) := E₄ x ^ a * E₆ x ^ b; let z (x : ℍ) := E₄ x ^ 3
  let t (x : ℍ) := E₆ x ^ 2
  have u (i : Fin (m + 1)) (x : ℍ) :
    (old a b m i).val x = h x * z x ^ (m - i) * t x ^ (i : ℕ) := by
    change mon _ _ _ _ (by dsimp [wt]; have := i.isLt; omega) x = _; rw [monVal]
    dsimp only [h, z, t]; rw [pow_add, pow_add, pow_mul, pow_mul]; ring
  have v (i : Fin (m + 1)) (x : ℍ) :
    (scaled a b m i).val x = h x * z x ^ (m - i) * (z x - t x) ^ (i : ℕ) := by
    change ((1728 ^ i.val : ℤ) • (fam a b m i).val) x = _
    simp only [FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul]
    change _ * (mon _ _ _ _ (by dsimp [wt]; have := i.isLt; omega) x) = _; rw [monVal]
    dsimp [h, z, t]; push_cast
    rw [pow_add, pow_mul,
      show E₄ x ^ 3 - E₆ x ^ 2 = 1728 * discriminant x by
        rw [discriminant_eq_E₄_cube_sub_E₆_sq]; ring,
      mul_pow]
    ring
  apply le_antisymm
  · apply swap (scaled a b m) (old a b m) h z (fun x => z x - t x) v; intro i x
    simp only [sub_sub_cancel]; exact u i x
  · exact swap _ _ h z t u v

private noncomputable def red {m : ℕ} {V : Type*} [AddCommGroup V]
    (b : Module.Basis (Fin (m + 1)) ℤ V) :
    V →ₗ[ℤ] ((i : Fin (m + 1)) → ZMod (1728 ^ i.val))
    where
  toFun x i := (b.repr x i : ℤ)
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp [zsmul_eq_mul]

private lemma surRed {m : ℕ} {V : Type*} [AddCommGroup V]
    (b : Module.Basis (Fin (m + 1)) ℤ V) : Function.Surjective (red b) := by
  intro v
  choose c hc using fun i => ZMod.intCast_surjective (v i)
  refine ⟨b.equivFun.symm c, ?_⟩; funext i
  change ((b.equivFun _ i : ℤ) : ZMod (1728 ^ i.val)) = _
  rw [b.equivFun.apply_symm_apply, hc]

private lemma kerRed {m : ℕ} {V : Type*} [AddCommGroup V]
    (b : Module.Basis (Fin (m + 1)) ℤ V) :
    (red b).ker = Submodule.span ℤ (Set.range fun i => (1728 ^ i.val : ℤ) • b i) := by
  classical
  apply le_antisymm
  · intro x hx; have eq : red b x = 0 := hx; rw [← b.sum_repr x]; apply Submodule.sum_mem
    intro i _; have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun eq i)
    change ((1728 ^ i.val : ℕ) : ℤ) ∣ b.repr x i at d; push_cast at d
    obtain ⟨c, hc⟩ := d; rw [hc, mul_comm]
    have mem :
      (1728 ^ i.val : ℤ) • b i ∈
        Submodule.span ℤ (Set.range fun i : Fin (m + 1) => (1728 ^ i.val : ℤ) • b i) :=
      Submodule.subset_span ⟨i, rfl⟩
    simpa only [smul_smul] using Submodule.smul_mem _ c mem
  · apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩; apply LinearMap.mem_ker.mpr; funext j
    change (((b.repr ((1728 ^ i.val : ℤ) • b i)) j : ℤ) : ZMod (1728 ^ j.val)) = 0
    by_cases eq : i = j
    · subst j; apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr; simp
    · simp [Ne.symm eq]

/-- **The integral Eisenstein-monomial lattice in a full-level weight space.** Let $E_4,E_6$ be
the Eisenstein series with constant term $1$, $\Delta=(E_4^3-E_6^2)/1728$ the normalized
discriminant, and for $k=12m+4a+6b$ with $0\le a\le2$, $0\le b\le1$, let $M_k(\mathbb Z)$ be the
weight-$k$ forms of level one with integral Fourier coefficients. The forms
$\Delta^iE_4^{a+3(m-i)}E_6^b$, $0\le i\le m$, are a $\mathbb Z$-basis of $M_k(\mathbb Z)$. The
monomials $E_4^{a+3(m-i)}E_6^{b+2i}$ span the sublattice with basis
$1728^i\Delta^iE_4^{a+3(m-i)}E_6^b$, so the quotient is $\bigoplus_{i=1}^m\mathbb Z/1728^i$, of
order $1728^{m(m+1)/2}$.

Source: J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, Example 4.14 and
Proposition 4.16, pp. 54–55, and Proposition 5.26, pp. 78–79. The invariant factors and
index are derived here.
-/
public theorem integral_eisenstein_monomial_lattice_smith_quotient (a b m : ℕ)
    (ha : a ≤ 2) (hb : b ≤ 1) :
    let w := 4 * a + 6 * b + 12 * m
    let V := ModularForm 𝒮ℒ (w : ℤ)
    ∃ (S : Submodule ℤ V) (B : Module.Basis (Fin (m + 1)) ℤ S) (u : Fin (m + 1) → S),
      (∀ f : V, f ∈ S ↔ ∀ n, ∃ t : ℤ, (t : ℂ) = (qExpansion 1 f).coeff n) ∧
        (∀ i z,
            (B i).val z =
              discriminant z ^ (i : ℕ) * E₄ z ^ (a + 3 * (m - i)) * E₆ z ^ b) ∧
          (∀ i z, (u i).val z = E₄ z ^ (a + 3 * (m - i)) * E₆ z ^ (b + 2 * i)) ∧
            let A := Submodule.span ℤ (Set.range u)
            let c := fun i : Fin (m + 1) => (1728 ^ i.val : ℤ) • B i
            A = Submodule.span ℤ (Set.range c) ∧
              LinearIndependent ℤ c ∧
                Nonempty ((S ⧸ A) ≃ₗ[ℤ] ((i : Fin (m + 1)) → ZMod (1728 ^ i.val))) ∧
                  A.toAddSubgroup.index = 1728 ^ (m * (m + 1) / 2) := by
  classical
  intro w V; let S := lattice (wt a b m); let B := basis a b m ha hb
  let A := Submodule.span ℤ (Set.range (old a b m))
  let c := fun i : Fin (m + 1) => (1728 ^ i.val : ℤ) • B i
  have sub : A = Submodule.span ℤ (Set.range c) := by
    dsimp only [A, c, B]; simp_rw [bas]
    exact spans ..
  have li : LinearIndependent ℤ c :=
    B.linearIndependent.smul_of_isRightRegular (w := fun i => (1728 ^ i.val : ℤ))
      fun i _ _ h => mul_right_cancel₀ (by positivity : (1728 ^ i.val : ℤ) ≠ 0) h
  have ker : A = (red B).ker := sub.trans (kerRed B).symm
  let e :=
    (Submodule.quotEquivOfEq A _ ker).trans ((red B).quotKerEquivOfSurjective (surRed B))
  refine ⟨S, B, old a b m, fun _ => Iff.rfl, ?_, ?_, sub, li, ⟨e⟩, ?_⟩
  · intro i z; change (basis a b m ha hb i).val z = _; rw [bas]
    exact monVal (a + 3 * (m - i)) b i (wt a b m) (by dsimp [wt]; have := i.isLt; omega) z
  · intro i z; change mon _ _ 0 _ (by dsimp [wt]; have := i.isLt; omega) z = _
    simpa only [pow_zero, one_mul] using
      monVal (a + 3 * (m - i)) (b + 2 * i) 0 w (by dsimp [w, wt]; have := i.isLt; omega) z
  · rw [AddSubgroup.index_eq_card]; change Nat.card (S ⧸ A) = _
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]; simp only [Nat.card_zmod]
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i),
      Finset.sum_range_id]
    simp [Nat.mul_comm]


end ModularForm
