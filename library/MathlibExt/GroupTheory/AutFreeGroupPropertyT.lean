/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# On property (T) for Aut(F_n) and SL_n(Z)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.GroupTheory.OnPropertyT` —
annals_on_property_t (manifest `manifests/problems/annals_on_property_t.toml`, rev 1, submitter
Thomas Browning, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.GroupTheory.OnPropertyTWanted` namespace.
Mathematical statements are unchanged. Source: M. Kaluba, D. Kielak, and P. W. Nowak, `On property
(T) for Aut(F_n) and SL_n(Z)`, Annals of Math, 193 (2) 2021. Statement taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2021-193-2-OnPropertyT.lean
The present module holds the statement `theorem_1`, moved here from the wanted library with its
statement and documentation unchanged, and supplies its proof.
-/

module

public import MathlibExt.GroupTheory.OnPropertyT
import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Gap
import MathlibExt.GroupTheory.OzawaPropertyT

/-!
# Property (T) for automorphism groups of free groups

For every `n ≥ 6` the automorphism group of the free group of rank `n` has property (T).

## Main results

* `MathlibExt.GroupTheory.OnPropertyTWanted.OnPropertyT.theorem_1`: property (T) for
  `MulAut (FreeGroup (Fin n))` with `n ≥ 6`.

## References

* M. Kaluba, D. Kielak, and P. W. Nowak,
  `On property (T) for Aut(F_n) and SL_n(Z)`, Annals of Math, 193 (2) 2021.
-/

public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

open NielsenGeneration
open scoped InnerProductSpace

/-! ### The spectral gap -/

section Real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : MulAut (FreeGroup (Fin n)) →* (E ≃ₗᵢ[ℝ] E))

/-- The Laplacian of all transvections as an operator. -/
private noncomputable def lapOp : E →L[ℝ] E :=
  ∑ i, ∑ j, ∑ e, (ContinuousLinearMap.id ℝ E - (ρ (transv i j e) : E →L[ℝ] E))

private theorem lapOp_apply (x : E) : lapOp ρ x = ∑ i, ∑ j, ∑ e, (x - ρ (transv i j e) x) := by
  simp [lapOp]

/-- The vectors fixed by the signed permutations. -/
private def fixedSub : Submodule ℝ E where
  carrier := {x | ∀ h ∈ signedPerm (Fin n), ρ h x = x}
  add_mem' := fun hx hy h hh => by rw [map_add, hx h hh, hy h hh]
  zero_mem' := fun h _ => map_zero _
  smul_mem' := fun c x hx h hh => by rw [map_smul, hx h hh]

private theorem isClosed_fixedSub : IsClosed (fixedSub ρ : Set E) := by
  have : (fixedSub ρ : Set E) = ⋂ h ∈ signedPerm (Fin n), {x | ρ h x = x} := by
    ext x; simp [fixedSub]
  rw [this]
  exact isClosed_biInter fun h _ => isClosed_eq (ρ h).continuous continuous_id

private theorem isOrbitMap {x : E} (hx : x ∈ fixedSub ρ) : IsOrbitMap fun g => ρ g x where
  mul_right g h hh := by rw [map_mul]; exact congrArg (ρ g) (hx h hh)
  inner_mul_left a g h := by
    simp only [map_mul]
    exact (ρ a).inner_map_map _ _

/-- The energy of a vector is half the sum of its squared displacements. -/
private theorem energy (x : E) :
    2 * ⟪lapOp ρ x, x⟫_ℝ = ∑ i, ∑ j, ∑ e, ‖ρ (transv i j e) x - x‖ ^ 2 := by
  simp only [lapOp_apply, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun e _ => ?_
  rw [norm_sub_sq_real, (ρ _).norm_map, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

private theorem energy_nonneg (x : E) : 0 ≤ ⟪lapOp ρ x, x⟫_ℝ := by
  have h := energy ρ x
  have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ e, ‖ρ (transv i j e) x - x‖ ^ 2 := by positivity
  linarith

/-- The Laplacian is symmetric. -/
private theorem lapOp_symm (x y : E) : ⟪lapOp ρ x, y⟫_ℝ = ⟪x, lapOp ρ y⟫_ℝ := by
  simp only [lapOp_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp flipE]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← transv_inv, inner_sub_left, inner_sub_right]
  congr 1
  rw [← (ρ (transv i j e)).inner_map_map (ρ (transv i j e)⁻¹ x) y, map_inv]
  congr 1
  exact (ρ (transv i j e)).apply_symm_apply x

/-- The Laplacian preserves the vectors fixed by the signed permutations. -/
private theorem lapOp_mem {x : E} (hx : x ∈ fixedSub ρ) : lapOp ρ x ∈ fixedSub ρ := by
  intro h hh
  obtain ⟨σ, π, hσ⟩ := exists_conj hh
  have e1 (i j : Fin n) (e : Fin 4) :
      ρ h (x - ρ (transv i j e) x) = x - ρ (transv (σ i) (σ j) (π i j e)) x := by
    have e2 : ρ h (ρ (transv i j e) x) = ρ (transv (σ i) (σ j) (π i j e)) (ρ h x) := by
      change (ρ h * ρ (transv i j e)) x = (ρ (transv (σ i) (σ j) (π i j e)) * ρ h) x
      rw [← map_mul, ← map_mul, hσ]
    rw [map_sub, e2, hx h hh]
  rw [lapOp_apply]
  simp only [map_sum, e1]
  rw [← Equiv.sum_comp σ fun i => ∑ j, ∑ e, (x - ρ (transv i j e) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ fun j => ∑ e, (x - ρ (transv (σ i) j e) x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Equiv.sum_comp (π i j) fun e => x - ρ (transv (σ i) (σ j) e) x

variable (hn : 6 ≤ n)
include hn

private theorem lapOp_ineq {x : E} (hx : x ∈ fixedSub ρ) :
    ⟪lapOp ρ x, x⟫_ℝ ≤ 16 * ⟪lapOp ρ x, lapOp ρ x⟫_ℝ := by
  have h := lap_ineq (isOrbitMap ρ hx) hn
  have h1 : ρ 1 x = x := by rw [map_one]; rfl
  simpa only [lap, h1, ← lapOp_apply] using h

/-- The Laplacian is bounded below on its range. -/
private theorem gap_range {x : E} (hx : x ∈ fixedSub ρ) :
    ‖lapOp ρ x‖ ^ 2 ≤ 16 * ⟪lapOp ρ (lapOp ρ x), lapOp ρ x⟫_ℝ := by
  have h0 := energy_nonneg ρ (x - (16 : ℝ) • lapOp ρ x)
  have h1 := lapOp_ineq ρ hn hx
  have h2 := lapOp_symm ρ (lapOp ρ x) x
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right] at h0
  rw [← real_inner_self_eq_norm_sq]
  linarith

omit hn in
/-- A vector fixed by all transvections and all signed permutations is invariant. -/
private theorem invariant_of_fixed {x : E} (hx : x ∈ fixedSub ρ)
    (h : ∀ i j e, ρ (transv i j e) x = x) (g : MulAut (FreeGroup (Fin n))) : ρ g x = x := by
  have hg : g ∈ Subgroup.closure (transvections (Fin n) ∪
      (signedPerm (Fin n) : Set (MulAut (FreeGroup (Fin n))))) := by
    rw [closure_transvections_union_signedPerm]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with hg | hg
    · obtain ⟨i, j, e, rfl⟩ := exists_transv hg
      exact h i j e
    · exact hx g hg
  | one => rw [map_one]; rfl
  | mul a b _ _ ha hb =>
    rw [map_mul]
    change ρ a (ρ b x) = x
    rw [hb, ha]
  | inv a _ ha =>
    rw [map_inv]
    exact (ρ a).symm_apply_eq.mpr ha.symm

/-- **A Kazhdan pair.** A unit vector that all transvections and signed permutations move by less
than `1 / (40 n)` gives a non-zero invariant vector. -/
private theorem exists_invariant [CompleteSpace E] {v : E} (hv : ‖v‖ = 1)
    (h1 : ∀ h ∈ signedPerm (Fin n), ‖ρ h v - v‖ < 1 / (40 * n))
    (h2 : ∀ i j e, ‖ρ (transv i j e) v - v‖ < 1 / (40 * n)) :
    ∃ w : E, w ≠ 0 ∧ ∀ g, ρ g w = w := by
  have hN : (6 : ℝ) ≤ n := by exact_mod_cast hn
  set ε : ℝ := 1 / (40 * n) with hε
  have hε0 : 0 < ε := by positivity
  have hεn : ε * n = 1 / 40 := by rw [hε]; field_simp
  -- average over the signed permutations
  have := Fintype.ofFinite (signedPerm (Fin n))
  have hc : (0 : ℝ) < Fintype.card (signedPerm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  let v₀ : E := (Fintype.card (signedPerm (Fin n)) : ℝ)⁻¹ • ∑ h : signedPerm (Fin n), ρ h v
  have hv₀ : v₀ ∈ fixedSub ρ := by
    intro h hh
    simp only [v₀, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft (⟨h, hh⟩ : signedPerm (Fin n)))
      fun g : signedPerm (Fin n) => ρ g v]
    refine Finset.sum_congr rfl fun g _ => ?_
    change (ρ h * ρ g) v = ρ (h * g) v
    rw [map_mul]
  have hd : ‖v₀ - v‖ ≤ ε := by
    have e : v₀ - v = (Fintype.card (signedPerm (Fin n)) : ℝ)⁻¹ •
        ∑ h : signedPerm (Fin n), (ρ h v - v) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
    calc _ ≤ ∑ h : signedPerm (Fin n), ‖ρ h v - v‖ := norm_sum_le _ _
      _ ≤ ∑ _ : signedPerm (Fin n), ε := Finset.sum_le_sum fun h _ => (h1 h h.2).le
      _ = _ := by simp
  have hs (i j : Fin n) (e : Fin 4) : ‖ρ (transv i j e) v₀ - v₀‖ ≤ 3 * ε := by
    have e1 : ρ (transv i j e) v₀ - v₀ =
        ρ (transv i j e) (v₀ - v) + (ρ (transv i j e) v - v) + (v - v₀) := by
      rw [map_sub]; abel
    calc _ ≤ ‖ρ (transv i j e) (v₀ - v)‖ + ‖ρ (transv i j e) v - v‖ + ‖v - v₀‖ := by
          rw [e1]; exact norm_add₃_le
      _ ≤ ε + ε + ε := by
          rw [(ρ _).norm_map, norm_sub_rev v]
          exact add_le_add (add_le_add hd (h2 i j e).le) hd
      _ = 3 * ε := by ring
  -- split off the closed range of the Laplacian
  let V := fixedSub ρ
  let S : Submodule ℝ E := (V.map (lapOp ρ : E →ₗ[ℝ] E)).topologicalClosure
  have hSV : S ≤ V := Submodule.topologicalClosure_minimal _
    (Submodule.map_le_iff_le_comap.mpr fun x hx => lapOp_mem ρ hx) (isClosed_fixedSub ρ)
  have hgap : ∀ x ∈ S, ‖x‖ ^ 2 ≤ 16 * ⟪lapOp ρ x, x⟫_ℝ := by
    have hcl : IsClosed {x : E | ‖x‖ ^ 2 ≤ 16 * ⟪lapOp ρ x, x⟫_ℝ} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine fun x hx => hcl.closure_subset_iff.mpr ?_ hx
    rintro _ ⟨y, hy, rfl⟩
    exact gap_range ρ hn hy
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨r, hr, r', hr', hrr⟩ := S.exists_add_mem_mem_orthogonal v₀
  have hr'V : r' ∈ V := by
    have : r' = v₀ - r := by rw [hrr]; abel
    rw [this]; exact V.sub_mem hv₀ (hSV hr)
  have hzero : ⟪lapOp ρ r', r'⟫_ℝ = 0 :=
    hr' _ (Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hr'V))
  have hfix (i j : Fin n) (e : Fin 4) : ρ (transv i j e) r' = r' := by
    have h := energy ρ r'
    rw [hzero, mul_zero] at h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp h.symm i
      (Finset.mem_univ i)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp h3 j
      (Finset.mem_univ j)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => by positivity).mp h4 e
      (Finset.mem_univ e)
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h5))
  refine ⟨r', fun h0 => ?_, invariant_of_fixed ρ hr'V hfix⟩
  rw [h0, add_zero] at hrr
  rw [← hrr] at hr
  have hg := hgap v₀ hr
  have hen : 2 * ⟪lapOp ρ v₀, v₀⟫_ℝ ≤ 4 * n ^ 2 * (3 * ε) ^ 2 := by
    rw [energy]
    calc _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, ∑ _ : Fin 4, (3 * ε) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun e _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hs i j e) 2
      _ = _ := by simp; ring
  have hlow : 1 - ε ≤ ‖v₀‖ := by
    have := norm_sub_norm_le v v₀
    rw [norm_sub_rev, hv] at this
    linarith
  have hεs : ε ≤ 1 / 240 := by nlinarith
  have e2 : (n : ℝ) ^ 2 * (3 * ε) ^ 2 = 9 / 1600 := by
    calc _ = 9 * (ε * n) ^ 2 := by ring
      _ = _ := by rw [hεn]; norm_num
  nlinarith

end Real

/-! ### Property (T) -/

/-- The generating set: all transvections and all signed permutations. -/
private noncomputable def gens (n : ℕ) : Finset (MulAut (FreeGroup (Fin n))) := by
  classical
  have h : (signedPerm (Fin n) : Set (MulAut (FreeGroup (Fin n)))).Finite :=
    Set.finite_coe_iff.mp (inferInstanceAs (Finite (signedPerm (Fin n))))
  exact h.toFinset ∪
    Finset.univ.image fun p : Fin n × Fin n × Fin 4 => transv p.1 p.2.1 p.2.2

private theorem mem_gens {n : ℕ} {g : MulAut (FreeGroup (Fin n))} :
    g ∈ gens n ↔ g ∈ signedPerm (Fin n) ∨ ∃ i j e, transv i j e = g := by
  simp [gens]

private theorem kazhdan {n : ℕ} (hn : 6 ≤ n) :
    OzawaPropertyTWanted.OzawaPropertyT.KazhdanPropertyT.{0, 0} (MulAut (FreeGroup (Fin n))) := by
  refine ⟨gens n, 1 / (40 * n), by positivity, ?_⟩
  intro E _ _ _ ρ ⟨v, hv, h⟩
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let ρ' : MulAut (FreeGroup (Fin n)) →* (E ≃ₗᵢ[ℝ] E) :=
    { toFun := fun g =>
        { toFun := ρ g
          invFun := (ρ g).symm
          left_inv := (ρ g).symm_apply_apply
          right_inv := (ρ g).apply_symm_apply
          map_add' := map_add (ρ g)
          map_smul' := fun r x => (ρ g).map_smul (r : ℂ) x
          norm_map' := (ρ g).norm_map }
      map_one' := by ext x; change ρ 1 x = x; rw [map_one]; rfl
      map_mul' := fun a b => by ext x; change ρ (a * b) x = ρ a (ρ b x); rw [map_mul]; rfl }
  exact exists_invariant ρ' hn hv (fun g hg => h g (mem_gens.mpr (.inl hg)))
    fun i j e => h _ (mem_gens.mpr (.inr ⟨i, j, e, rfl⟩))

end MathlibExt.GroupTheory.AutFreeGroupPropertyT

namespace MathlibExt.GroupTheory.OnPropertyTWanted

set_option autoImplicit false

namespace OnPropertyT

open AutFreeGroupPropertyT NielsenGeneration
open scoped Pointwise

/--
**Property (T) for automorphism groups of free groups of rank at least 6.** For every natural
number $n \ge 6$, the automorphism group $\operatorname{Aut}(F_n)$ of the free group $F_n$ on $n$
generators has property (T).

Source: M. Kaluba, D. Kielak, and P. W. Nowak, `On property (T) for Aut(F_n) and SL_n(Z)`, Annals of Math, 193 (2) 2021. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2021-193-2-OnPropertyT.lean Via leanprover/lean-eval@38361be, problem `annals_on_property_t`.
-/
public theorem theorem_1 (n : ℕ) (hn : n ≥ 6) : PropertyT (MulAut (FreeGroup (Fin n))) := by
  have hsymm : (gens n : Set (MulAut (FreeGroup (Fin n))))⁻¹ = gens n := by
    have h : ∀ g ∈ gens n, g⁻¹ ∈ gens n := by
      intro g hg
      rcases mem_gens.mp hg with hg | ⟨i, j, e, rfl⟩
      · exact mem_gens.mpr (.inl (inv_mem hg))
      · exact mem_gens.mpr (.inr ⟨i, j, flipE e, (transv_inv i j e).symm⟩)
    ext g
    exact ⟨fun hg => by simpa using h _ hg, fun hg => h g hg⟩
  have hgen : Subgroup.closure (gens n : Set (MulAut (FreeGroup (Fin n)))) = ⊤ := by
    rw [eq_top_iff, ← closure_transvections_union_signedPerm, Subgroup.closure_le]
    rintro g (hg | hg)
    · exact Subgroup.subset_closure (mem_gens.mpr (.inr (exists_transv hg)))
    · exact Subgroup.subset_closure (mem_gens.mpr (.inl hg))
  have hfg : Group.FG (MulAut (FreeGroup (Fin n))) :=
    Group.fg_iff.mpr ⟨_, hgen, (gens n).finite_toSet⟩
  obtain ⟨Λ, hΛ, ξ, hξ⟩ :=
    (OzawaPropertyTWanted.OzawaPropertyT.ozawa_propertyT_iff_sum_of_squares hfg (gens n) hsymm
      hgen).mp (kazhdan hn)
  exact ⟨gens n, hsymm, hgen, Λ, hΛ, ξ, hξ⟩

end OnPropertyT

end MathlibExt.GroupTheory.OnPropertyTWanted
