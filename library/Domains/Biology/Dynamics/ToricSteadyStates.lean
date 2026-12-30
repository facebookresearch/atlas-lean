/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Positive toric steady states of mass-action systems

For finitely many complexes and species, arbitrary real reaction rates, and a basis of the
complex-to-species rate matrix's kernel whose supports partition the complexes (Condition 3.1),
`exists_pos_steadyState_iff` characterizes existence of a positive steady state. Each support
block must have a common sign (Condition 3.4), and the linear system for the logarithms of the
concentrations must have a real solution (Condition 3.6). Zero rates encode absent reactions;
self-pairs contribute zero. The proof uses the disjoint supports to compute kernel membership
directly, the pointwise counterpart of the binomial description in Theorem 3.3.

For a positive reference steady state, `pos_solutions_eq_monomial_image` gives a monomial
parametrization of the positive binomial solutions assuming Condition 3.1 alone. The
integer exponent matrix has independent rows and kernel spanned by the within-block exponent
differences. The parametrization is injective on the positive parameter space.

## References

* Mercedes Pérez Millán, Alicia Dickenstein, Anne Shiu, and Carsten Conradi,
  *Chemical Reaction Systems with Toric Steady States*, Bulletin of Mathematical Biology
  74 (2012), 1027–1065, Section 2, Conditions 3.1, 3.4 and 3.6, and Theorems 3.3, 3.8 and 3.11.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.ToricSteadyStatesWanted

variable {C S : Type*} [Fintype C] [Fintype S]

/-- For finitely many complexes (`[Fintype C]`) and species (`[Fintype S]`), the mass-action
vector field `f(x) = ∑_{c, c' : C} κ_{cc'} x^{y_c} (y_{c'} - y_c)`, with
`x^{y_c} = ∏_{s : S} x_s ^ (y_c s)`, of complexes `y : C → S → ℕ` and rate constants `κ`, equal
to `Σ Ψ(x)` with `Σ = Yᵗ A_κᵗ`. -/
noncomputable def massActionField (y : C → S → ℕ) (κ : C → C → ℝ) (x : S → ℝ) : S → ℝ :=
  fun s => ∑ c, ∑ c', κ c c' * (∏ s', x s' ^ y c s') * ((y c' s : ℝ) - y c s)

/-- For finitely many complexes (`[Fintype C]`), the matrix `Σ = Yᵗ A_κᵗ`, with entries
`Σ_{sc} = ∑_{c' : C} κ_{cc'} (y_{c'} s - y_c s)`; the vector field is `Σ Ψ(x)`. -/
def sigmaMatrix (y : C → S → ℕ) (κ : C → C → ℝ) : Matrix S C ℝ :=
  fun s c => ∑ c', κ c c' * ((y c' s : ℝ) - y c s)

/-- For finitely many complexes (`[Fintype C]`), the linear map `Σ : ℝ^C → ℝ^S`,
`v ↦ (∑_{c : C} Σ_{sc} v_c)_s`. -/
noncomputable def sigmaMap (y : C → S → ℕ) (κ : C → C → ℝ) : (C → ℝ) →ₗ[ℝ] (S → ℝ) :=
  (sigmaMatrix y κ).mulVecLin

/-- **Condition 3.1**: `b` is a basis of `ker Σ` and the support of `b i` is the block
`{c | part c = i}` of the partition `part` of the complexes. -/
def Condition31 (y : C → S → ℕ) (κ : C → C → ℝ) {ι : Type*}
    (b : Module.Basis ι ℝ (LinearMap.ker (sigmaMap y κ))) (part : C → ι) : Prop :=
  ∀ i c, (b i : C → ℝ) c ≠ 0 ↔ part c = i

/-- **Condition 3.4**: the nonzero entries of each basis vector `b i` (the entries on its block)
have the same sign. -/
def Condition34 {M : Submodule ℝ (C → ℝ)} {ι : Type*} (b : Module.Basis ι ℝ M)
    (part : C → ι) : Prop :=
  ∀ i c c', part c = i → part c' = i → 0 < (b i : C → ℝ) c * (b i : C → ℝ) c'

/-- **Condition 3.6**: for finitely many species (`[Fintype S]`), the linear system
`(ln x) · (y_c - y_{c'}) = ln (b^i_c / b^i_{c'})`, with `(ln x) · y = ∑_{s : S} (ln x)_s y_s`,
for `c, c'` in the block of `i`, has a real solution `ln x = v`. -/
def Condition36 (y : C → S → ℕ) {M : Submodule ℝ (C → ℝ)} {ι : Type*}
    (b : Module.Basis ι ℝ M) (part : C → ι) : Prop :=
  ∃ v : S → ℝ, ∀ i c c', part c = i → part c' = i →
    ∑ s, v s * ((y c s : ℝ) - y c' s) = Real.log ((b i : C → ℝ) c / (b i : C → ℝ) c')

omit [Fintype S] in
/-- **Reaction-sum formula for the rate map.** On weights `w` for finitely many complexes,
`Σ w` is the sum of all reaction vectors weighted by their rates and source weights. -/
theorem sigmaMap_apply (y : C → S → ℕ) (κ : C → C → ℝ) (w : C → ℝ) (s : S) :
    sigmaMap y κ w s = ∑ c, ∑ c', κ c c' * w c * ((y c' s : ℝ) - y c s) := by
  simp only [sigmaMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sigmaMatrix,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
    mul_right_comm _ _ _

/-- **Mass action as a linear map on monomials.** For finitely many complexes and species,
the rate map takes the vector of concentration monomials to the mass-action vector field. -/
theorem massActionField_eq_sigmaMap (y : C → S → ℕ) (κ : C → C → ℝ) (x : S → ℝ) :
    massActionField y κ x = sigmaMap y κ (fun c => ∏ s, x s ^ y c s) :=
  funext fun s => (sigmaMap_apply y κ _ s).symm

omit [Fintype S] in
private theorem mem_ker_iff_ratios {y : C → S → ℕ} {κ : C → C → ℝ} {ι : Type*}
    (b : Module.Basis ι ℝ (LinearMap.ker (sigmaMap y κ))) {part : C → ι}
    (h31 : Condition31 y κ b part) (w : C → ℝ) :
    w ∈ LinearMap.ker (sigmaMap y κ) ↔
      ∀ i c c', part c = i → part c' = i →
        w c / (b i : C → ℝ) c = w c' / (b i : C → ℝ) c' := by
  classical
  have hsurj : Function.Surjective part := by
    intro i
    by_contra hi
    apply b.ne_zero i
    apply Subtype.ext
    funext c
    exact not_ne_iff.mp (fun hc => hi ⟨c, (h31 i c).mp hc⟩)
  let : Finite ι := Finite.of_surjective part hsurj
  let := Fintype.ofFinite ι
  have hsum (a : ι → ℝ) (c : C) :
      (↑(∑ i, a i • b i) : C → ℝ) c = a (part c) * (b (part c) : C → ℝ) c := by
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_single (part c)
    · intro i _ hi
      rw [not_ne_iff.mp (fun h => hi ((h31 i c).mp h).symm), mul_zero]
    · simp
  constructor
  · intro hw i c c' hc hc'
    let z : LinearMap.ker (sigmaMap y κ) := ⟨w, hw⟩
    have hw' (d : C) (hd : part d = i) : w d = b.repr z i * (b i : C → ℝ) d := by
      simpa only [b.sum_repr, hd, z] using hsum (b.repr z) d
    rw [hw' c hc, hw' c' hc', mul_div_cancel_right₀ _ ((h31 i c).mpr hc),
      mul_div_cancel_right₀ _ ((h31 i c').mpr hc')]
  · intro hrat
    let r := Function.surjInv hsurj
    have hr (i : ι) : part (r i) = i := Function.rightInverse_surjInv hsurj i
    let a : ι → ℝ := fun i => w (r i) / (b i : C → ℝ) (r i)
    have heq : (↑(∑ i, a i • b i) : C → ℝ) = w := by
      funext c
      rw [hsum]
      dsimp only [a]
      rw [← hrat (part c) c (r (part c)) rfl (hr (part c))]
      exact div_mul_cancel₀ _ ((h31 (part c) c).mpr rfl)
    rw [← heq]
    exact (∑ i, a i • b i).property

/-- For a finite index type `S` (`[Fintype S]`) and pointwise positive `x : S → ℝ`,
the monomial `∏ s, x s ^ p s` is positive for every `p : S → ℕ`. -/
private theorem monomial_pos {x : S → ℝ} (hx : ∀ s, 0 < x s) (p : S → ℕ) : 0 < ∏ s, x s ^ p s :=
  Finset.prod_pos fun s _ => pow_pos (hx s) _

private theorem log_monomial_div {x : S → ℝ} (hx : ∀ s, 0 < x s) (p q : S → ℕ) :
    Real.log ((∏ s, x s ^ p s) / (∏ s, x s ^ q s)) =
      ∑ s, Real.log (x s) * ((p s : ℝ) - q s) := by
  have hp (u : S → ℕ) (s : S) : x s ^ u s ≠ 0 := (pow_pos (hx s) _).ne'
  rw [Real.log_div (monomial_pos hx p).ne' (monomial_pos hx q).ne',
    Real.log_prod (fun s _ => hp p s), Real.log_prod (fun s _ => hp q s)]
  simp only [Real.log_pow, mul_comm (Real.log _), sub_mul, Finset.sum_sub_distrib]

/-- **Existence of positive toric steady states** (Pérez Millán–Dickenstein–Shiu–Conradi 2012,
Theorem 3.8). For finitely many complexes (`[Fintype C]`) and species (`[Fintype S]`), complexes
`y`, arbitrary real rate constants `κ` (no nonnegativity assumption on `κ` is needed), and a
partition `part` with a basis `b` of `ker Σ` satisfying Condition 3.1, the mass-action system has
a positive steady state if and only if Conditions 3.4 and 3.6 hold.

Pérez Millán, Dickenstein, Shiu and Conradi (2012, Theorem 3.8) assume nonnegative rate
constants `κ`; the general statement for arbitrary real rate constants `κ` is derived here.

Source: M. Pérez Millán, A. Dickenstein, A. Shiu, C. Conradi, Bull. Math. Biol. 74 (2012)
1027–1065, Theorem 3.8. -/
theorem exists_pos_steadyState_iff (y : C → S → ℕ) {κ : C → C → ℝ}
    {ι : Type*} (b : Module.Basis ι ℝ (LinearMap.ker (sigmaMap y κ)))
    (part : C → ι) (h31 : Condition31 y κ b part) :
    (∃ x : S → ℝ, (∀ s, 0 < x s) ∧ massActionField y κ x = 0) ↔
      Condition34 b part ∧ Condition36 y b part := by
  let w (x : S → ℝ) (c : C) : ℝ := ∏ s, x s ^ y c s
  have hwLog {x : S → ℝ} (hx : ∀ s, 0 < x s) (c c' : C) :
      Real.log (w x c / w x c') = ∑ s, Real.log (x s) * ((y c s : ℝ) - y c' s) :=
    log_monomial_div hx (y c) (y c')
  have hrat {x : S → ℝ} (hx : ∀ s, 0 < x s) {i : ι} {c c' : C} (hc : part c = i) :
      w x c / (b i : C → ℝ) c = w x c' / (b i : C → ℝ) c' ↔
        w x c / w x c' = (b i : C → ℝ) c / (b i : C → ℝ) c' :=
    div_eq_div_iff_div_eq_div' ((h31 i c).mpr hc) (monomial_pos hx (y c')).ne'
  constructor
  · rintro ⟨x, hx, hs⟩
    rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker] at hs
    have heq (i : ι) (c c' : C) (hc : part c = i) (hc' : part c' = i) :
        w x c / w x c' = (b i : C → ℝ) c / (b i : C → ℝ) c' :=
      (hrat hx hc).mp ((mem_ker_iff_ratios b h31 (w x)).mp hs i c c' hc hc')
    refine ⟨?_, ⟨fun s => Real.log (x s), ?_⟩⟩
    · intro i c c' hc hc'
      have hp := div_pos (monomial_pos hx (y c)) (monomial_pos hx (y c'))
      rw [heq i c c' hc hc'] at hp
      exact mul_pos_iff.mpr (div_pos_iff.mp hp)
    · intro i c c' hc hc'
      rw [← hwLog hx c c', heq i c c' hc hc']
  · rintro ⟨h34, v, hv⟩
    let x (s : S) := Real.exp (v s)
    have hx (s : S) : 0 < x s := Real.exp_pos _
    refine ⟨x, hx, ?_⟩
    rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker]
    apply (mem_ker_iff_ratios b h31 (w x)).mpr
    intro i c c' hc hc'
    apply (hrat hx hc).mpr
    apply Real.log_injOn_pos (div_pos (monomial_pos hx (y c)) (monomial_pos hx (y c')))
      (div_pos_iff.mpr (mul_pos_iff.mp (h34 i c c' hc hc')))
    simpa only [log_monomial_div hx, x, Real.log_exp] using hv i c c' hc hc'

/-- For finitely many species (`[Fintype S]`), `x` solves the binomial system (3.1):
`b^i_c x^{y_{c'}} = b^i_{c'} x^{y_c}` for all `c, c'` in the block of `i`, where
`x^{y_c} = ∏_{s : S} x_s ^ (y_c s)`. -/
def SolvesBinomials (y : C → S → ℕ) {M : Submodule ℝ (C → ℝ)} {ι : Type*}
    (b : Module.Basis ι ℝ M) (part : C → ι) (x : S → ℝ) : Prop :=
  ∀ i c c', part c = i → part c' = i →
    (b i : C → ℝ) c * ∏ s, x s ^ y c' s = (b i : C → ℝ) c' * ∏ s, x s ^ y c s

end WantedExt.Biology.Biophysics.ToricSteadyStatesWanted

namespace Domains.Biology.Dynamics.ToricSteadyStates

open WantedExt.Biology.Biophysics.ToricSteadyStatesWanted

variable {C S : Type*} [Fintype C] [Fintype S]

omit [Fintype C] in
/-- **Monomial ratios in a binomial block.** For positive concentrations of finitely many
species and a nonzero basis coefficient at each complex in its block, the binomial equations
hold exactly when the ratios of concentration monomials equal the corresponding basis ratios. -/
theorem solvesBinomials_iff_monomial_ratios (y : C → S → ℕ) {M : Submodule ℝ (C → ℝ)}
    {ι : Type*} (b : Module.Basis ι ℝ M) (part : C → ι) (x : S → ℝ) (hx : ∀ s, 0 < x s)
    (hb : ∀ c, (b (part c) : C → ℝ) c ≠ 0) :
    SolvesBinomials y b part x ↔ ∀ c c', part c = part c' →
      (∏ s, x s ^ y c' s) / (∏ s, x s ^ y c s) =
        (b (part c) : C → ℝ) c' / (b (part c) : C → ℝ) c := by
  have hp (c : C) : (∏ s, x s ^ y c s) ≠ 0 := (monomial_pos hx (y c)).ne'
  unfold SolvesBinomials
  constructor
  · intro h c c' hc
    apply (div_eq_div_iff (hp c) (hb c)).mpr
    simpa only [mul_comm] using h (part c) c c' rfl hc.symm
  · intro h i c c' hc hc'
    have heq := (div_eq_div_iff (hp c) (hb c)).mp (h c c' (hc.trans hc'.symm))
    simpa only [hc, mul_comm] using heq

/-- Under Condition 3.1, a concentration solves the block binomials exactly when its vector of
complex monomials is in the kernel of the rate map. -/
theorem solvesBinomials_iff_mem_ker (y : C → S → ℕ) {κ : C → C → ℝ} {ι : Type*}
    (b : Module.Basis ι ℝ (LinearMap.ker (sigmaMap y κ))) {part : C → ι}
    (h31 : Condition31 y κ b part) (x : S → ℝ) :
    SolvesBinomials y b part x ↔ (fun c => ∏ s, x s ^ y c s) ∈ LinearMap.ker (sigmaMap y κ) := by
  rw [SolvesBinomials, mem_ker_iff_ratios b h31]
  constructor <;> intro h i c c' hc hc'
  · rw [div_eq_div_iff ((h31 i c).mpr hc) ((h31 i c').mpr hc')]
    simpa only [mul_comm] using (h i c c' hc hc').symm
  · have h' := (div_eq_div_iff ((h31 i c).mpr hc) ((h31 i c').mpr hc')).mp (h i c c' hc hc')
    simpa only [mul_comm] using h'.symm

/-- **Monomial parametrization of the positive steady states** (Pérez Millán–Dickenstein–Shiu–
Conradi 2012, Theorem 3.11). For finitely many complexes (`[Fintype C]`) and species
(`[Fintype S]`), assume Condition 3.1 (given a positive steady state `x̃`, neither rate
nonnegativity nor separate Conditions 3.4 and 3.6 are needed), let `A : W → S → ℤ`, for a finite
index set
`W` (`[Fintype W]`), have linearly independent rows (rank `w = card W`) and kernel equal to the
span of the differences `y_{c'} - y_c` for `c, c'` in a common block, and let `x̃` be a positive
steady state. Then a positive `x` solves the binomial system (3.1) if and only if
`x = (x̃_s ∏_{w : W} t_w ^ A_{ws})_s` for some positive `t : W → ℝ`, and this monomial map is
injective on positive `t`.

Pérez Millán, Dickenstein, Shiu and Conradi (2012, Theorem 3.11) assume nonnegative rate
constants `κ` and Conditions 3.1, 3.4 and 3.6; the general statement assuming Condition 3.1
alone (given a positive steady state `x̃`) for arbitrary real rate constants is derived here.

Source: M. Pérez Millán, A. Dickenstein, A. Shiu, C. Conradi, Bull. Math. Biol. 74 (2012)
1027–1065, Theorem 3.11. -/
theorem pos_solutions_eq_monomial_image (y : C → S → ℕ) {κ : C → C → ℝ}
    {ι : Type*} (b : Module.Basis ι ℝ (LinearMap.ker (sigmaMap y κ)))
    (part : C → ι) (h31 : Condition31 y κ b part) {W : Type*} [Fintype W] (A : W → S → ℤ)
    (hA : LinearIndependent ℝ fun w s => (A w s : ℝ))
    (hker : ∀ v : S → ℝ, (∀ w, ∑ s, (A w s : ℝ) * v s = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧ u = fun s => (y c' s : ℝ) - y c s})
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) (hss : massActionField y κ x₀ = 0) :
    (∀ x : S → ℝ, (∀ s, 0 < x s) →
      (SolvesBinomials y b part x ↔
        ∃ t : W → ℝ, (∀ w, 0 < t w) ∧ x = fun s => x₀ s * ∏ w, t w ^ A w s)) ∧
    ∀ t t' : W → ℝ, (∀ w, 0 < t w) → (∀ w, 0 < t' w) →
      (fun s => x₀ s * ∏ w, t w ^ A w s) = (fun s => x₀ s * ∏ w, t' w ^ A w s) → t = t' := by
  classical
  let M : Matrix W S ℝ := fun w s => (A w s : ℝ)
  let dprod (v : S → ℝ) : Module.Dual ℝ (S → ℝ) := dotProductBilin ℝ ℝ v
  let rows (u : W → ℝ) (s : S) := ∑ w, u w * (A w s : ℝ)
  let diff (x : S → ℝ) (s : S) := Real.log (x s) - Real.log (x₀ s)
  let weight (x : S → ℝ) (c : C) : ℝ := ∏ s, x s ^ y c s
  let ratio (x : S → ℝ) (c c' : C) := weight x c' / weight x c
  have hratio {x : S → ℝ} (hx : ∀ s, 0 < x s) :
      SolvesBinomials y b part x ↔ ∀ c c', part c = part c' →
        ratio x c c' = (b (part c) : C → ℝ) c' / (b (part c) : C → ℝ) c := by
    exact solvesBinomials_iff_monomial_ratios y b part x hx (fun c => (h31 (part c) c).mpr rfl)
  have hss' : SolvesBinomials y b part x₀ := by
    rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker] at hss
    exact (solvesBinomials_iff_mem_ker y b h31 x₀).mpr hss
  have hker' (v : S → ℝ) : v ∈ M.mulVecLin.ker ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧ u = fun s => (y c' s : ℝ) - y c s} := by
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ w, ∑ s, (A w s : ℝ) * v s = 0) ↔ _
    exact hker v
  have horth {x : S → ℝ} (hx : ∀ s, 0 < x s) :
      SolvesBinomials y b part x ↔ dprod (diff x) ∈ M.mulVecLin.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator, hratio hx]
    simp_rw [hker']
    have hlog (c c' : C) :
        dprod (diff x) (fun s => (y c' s : ℝ) - y c s) =
          Real.log (ratio x c c') - Real.log (ratio x₀ c c') := by
      rw [show Real.log (ratio x c c') = _ from log_monomial_div hx (y c') (y c),
        show Real.log (ratio x₀ c c') = _ from log_monomial_div hx₀ (y c') (y c)]
      change (∑ s, (Real.log (x s) - Real.log (x₀ s)) * ((y c' s : ℝ) - y c s)) = _
      simp only [sub_mul, Finset.sum_sub_distrib]
    have href := (hratio hx₀).mp hss'
    constructor
    · intro hs v hv
      refine Submodule.span_induction (p := fun z _ => dprod (diff x) z = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨c, c', hc, rfl⟩
        rw [hlog, hs c c' hc, href c c' hc, sub_self]
      · simp
      · intro a b _ _ ha hb
        rw [map_add, ha, hb, add_zero]
      · intro r a _ ha
        rw [map_smul, ha, smul_zero]
    · intro hs c c' hc
      have hz := hs _ (Submodule.subset_span ⟨c, c', hc, rfl⟩)
      rw [hlog, sub_eq_zero] at hz
      rw [← href c c' hc]
      exact Real.log_injOn_pos (div_pos (monomial_pos hx (y c')) (monomial_pos hx (y c)))
        (div_pos (monomial_pos hx₀ (y c')) (monomial_pos hx₀ (y c))) hz
  have hrows (u : W → ℝ) (v : S → ℝ) :
      dprod (rows u) v = ∑ w, u w * (M.mulVecLin v) w := by
    change (∑ s, (∑ w, u w * (A w s : ℝ)) * v s) = ∑ w, u w * ∑ s, (A w s : ℝ) * v s
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  let param (t : W → ℝ) (s : S) := x₀ s * ∏ w, t w ^ A w s
  have hp_pos {t : W → ℝ} (ht : ∀ w, 0 < t w) (s : S) : 0 < param t s :=
    mul_pos (hx₀ s) (Finset.prod_pos fun w _ => zpow_pos (ht w) _)
  have hp_log {t : W → ℝ} (ht : ∀ w, 0 < t w) : diff (param t) = rows (Real.log ∘ t) := by
    funext s
    dsimp only [diff, param, rows, Function.comp_apply]
    have hpow (w : W) : 0 < t w ^ A w s := zpow_pos (ht w) _
    rw [Real.log_mul (hx₀ s).ne' (Finset.prod_pos fun w _ => hpow w).ne',
      add_sub_cancel_left, Real.log_prod (fun w _ => (hpow w).ne')]
    simp only [Real.log_zpow, mul_comm (Real.log _)]
  refine ⟨?_, ?_⟩
  · intro x hx
    constructor
    · intro hs
      have ha := (horth hx).mp hs
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at ha
      obtain ⟨g, hg⟩ := ha
      let u (w : W) := g (Pi.single w 1)
      have hu : diff x = rows u := by
        funext s
        have hgs := LinearMap.congr_fun hg (Pi.single s 1)
        change g (Matrix.mulVec M (Pi.single s 1)) = dotProduct (diff x) (Pi.single s 1) at hgs
        rw [Matrix.mulVec_single_one, dotProduct_single_one] at hgs
        rw [← hgs]
        have hsum : (∑ w, Pi.single w (M.col s w)) = M.col s := Finset.univ_sum_single (M.col s)
        calc
          g (M.col s) = g (∑ w, Pi.single w (M.col s w)) := congrArg g hsum.symm
          _ = rows u s := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro w _
            have hw : Pi.single w (M.col s w) = M.col s w • Pi.single w (1 : ℝ) := by
              ext k
              by_cases hk : k = w <;> simp [hk]
            rw [hw, map_smul]
            change (A w s : ℝ) * u w = u w * (A w s : ℝ)
            exact mul_comm _ _
      let t := Real.exp ∘ u
      have ht (w : W) : 0 < t w := Real.exp_pos _
      refine ⟨t, ht, funext fun s => ?_⟩
      have heq : diff x = diff (param t) := by
        rw [hu, hp_log ht]
        simp only [t, Real.log_exp, Function.comp_def]
      apply Real.log_injOn_pos (hx s) (hp_pos ht s)
      exact sub_left_inj.mp (congrFun heq s)
    · rintro ⟨t, ht, rfl⟩
      refine (horth hx).mpr ((Submodule.mem_dualAnnihilator _).mpr ?_)
      intro v hv
      rw [hp_log ht, hrows]
      rw [LinearMap.mem_ker] at hv
      simp [hv]
  · intro t t' ht ht' h
    have hh : rows (Real.log ∘ t) = rows (Real.log ∘ t') := by
      rw [← hp_log ht, ← hp_log ht', show param t = param t' from h]
    have hu : Real.log ∘ t = Real.log ∘ t' := by
      apply (linearIndependent_iff_injective_fintypeLinearCombination.mp hA)
      funext s
      simpa only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, rows] using congrFun hh s
    exact funext fun w => Real.log_injOn_pos (ht w) (ht' w) (congrFun hu w)

end Domains.Biology.Dynamics.ToricSteadyStates
