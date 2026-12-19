/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Analysis.Normed.Series.NormalConvergence

/-!
# The periodic pendulum forcing map

For a real number `T`, `PeriodicC2 T` is the space of twice continuously differentiable
`T`-periodic real functions on `ℝ` and `PeriodicContinuous T` that of continuous ones. For `T > 0`
the first carries the norm `‖u‖∞ + ‖u'‖∞ + ‖u''‖∞` and the second the supremum norm, with suprema
over one period (`PeriodicC2.norm_eq_supNormOn`, `PeriodicContinuous.norm_eq_supNormOn`). The
norms are induced by the injective linear maps `PeriodicContinuous.toBCFLinear`, into bounded
continuous functions, and `PeriodicC2.jetLinear`, into the `ℓ¹` product of three copies of them.
`pendulumForcing` is the map `u ↦ u'' + sin ∘ u` from the first space to the second.

## Implementation notes

Mathlib models continuous `T`-periodic functions as `C(AddCircle T, ℝ)`, and `main`'s
`liftPeriodicContinuousMap` (`MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable`) carries a
continuous periodic function to `C(AddCircle T, ℂ)`. Both spaces here stay spaces of functions on
`ℝ` instead: `pendulumForcing` takes the derivatives `deriv` of functions on `ℝ`, and Mathlib has no
`C²` structure on `AddCircle T`. They are structures rather than subtypes of `ℝ → ℝ`, which would
carry the topology of pointwise convergence alongside the norm's.

## References

* [J. K. Hunter and B. Nachtergaele, *Applied Analysis* (Chapter 13, §13.4, Example 13.21,
  pp. 397–398)][hunter2001applied]
* [J. K. Hunter and B. Nachtergaele, *Applied Analysis* (Chapter 5, §5.1, Examples 5.3–5.4,
  p. 92)][hunter2001applied]
-/

@[expose] public section

namespace MathlibExt.Analysis.Calculus.PendulumForcing

open Function Set
open scoped ENNReal BoundedContinuousFunction

/-- **Periodic twice continuously differentiable functions.** For a real number $T$, the real
functions $u$ on $\mathbb{R}$ that are twice continuously differentiable and satisfy
$u(t + T) = u(t)$ for every $t$. For $T > 0$ they carry the norm
$\|u\|_{C^2} = \|u\|_\infty + \|u'\|_\infty + \|u''\|_\infty$, with suprema over one period
(`PeriodicC2.norm_eq_supNormOn`).

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis* (Chapter 13, §13.4, Example 13.21,
p. 397)][hunter2001applied] and [J. K. Hunter and B. Nachtergaele,
*Applied Analysis* (Chapter 5, §5.1, Example 5.4, p. 92)][hunter2001applied].
The space is defined for every real $T$. For $T > 0$ its norm uses one period. -/
structure PeriodicC2 (T : ℝ) where
  /-- The underlying real function. -/
  toFun : ℝ → ℝ
  /-- The function is twice continuously differentiable. -/
  contDiff_toFun : ContDiff ℝ 2 toFun
  /-- The function has period `T`. -/
  periodic_toFun : Periodic toFun T

/-- **Periodic continuous functions.** For a real number $T$, the continuous real functions $u$ on
$\mathbb{R}$ with $u(t + T) = u(t)$ for every $t$. For $T > 0$ they carry the supremum norm,
which is the supremum over one period (`PeriodicContinuous.norm_eq_supNormOn`).

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis* (Chapter 13, §13.4, Example 13.21,
p. 397)][hunter2001applied] and [J. K. Hunter and B. Nachtergaele,
*Applied Analysis* (Chapter 5, §5.1, Example 5.3, p. 92)][hunter2001applied].
The space is defined for every real $T$. For $T > 0$ its norm uses one period. -/
structure PeriodicContinuous (T : ℝ) where
  /-- The underlying real function. -/
  toFun : ℝ → ℝ
  /-- The function is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The function has period `T`. -/
  periodic_toFun : Periodic toFun T

namespace PeriodicContinuous

variable {T : ℝ}

instance : FunLike (PeriodicContinuous T) ℝ ℝ where
  coe := toFun
  coe_injective u v h := by
    cases u
    cases v
    congr

@[ext]
theorem ext {u v : PeriodicContinuous T} (h : ∀ t, u t = v t) : u = v :=
  DFunLike.ext _ _ h

theorem continuous (u : PeriodicContinuous T) : Continuous u :=
  u.continuous_toFun

theorem periodic (u : PeriodicContinuous T) : Periodic u T :=
  u.periodic_toFun

@[simp]
theorem coe_mk (f : ℝ → ℝ) (hc : Continuous f) (hp : Periodic f T) :
    ⇑(⟨f, hc, hp⟩ : PeriodicContinuous T) = f :=
  rfl

instance : Zero (PeriodicContinuous T) :=
  ⟨⟨0, continuous_const, fun _ => rfl⟩⟩

instance : Add (PeriodicContinuous T) :=
  ⟨fun u v => ⟨u + v, u.continuous.add v.continuous, u.periodic.add v.periodic⟩⟩

instance : Neg (PeriodicContinuous T) :=
  ⟨fun u => ⟨-u, u.continuous.neg, fun t => by simp [u.periodic t]⟩⟩

instance : Sub (PeriodicContinuous T) :=
  ⟨fun u v => ⟨u - v, u.continuous.sub v.continuous, u.periodic.sub v.periodic⟩⟩

instance {R : Type*} [SMul R ℝ] [ContinuousConstSMul R ℝ] : SMul R (PeriodicContinuous T) :=
  ⟨fun c u => ⟨c • ⇑u, u.continuous.const_smul c, u.periodic.smul c⟩⟩

@[simp] theorem coe_zero : ⇑(0 : PeriodicContinuous T) = 0 := rfl
@[simp] theorem coe_add (u v : PeriodicContinuous T) : ⇑(u + v) = u + v := rfl
@[simp] theorem coe_neg (u : PeriodicContinuous T) : ⇑(-u) = -u := rfl
@[simp] theorem coe_sub (u v : PeriodicContinuous T) : ⇑(u - v) = u - v := rfl
@[simp] theorem coe_smul {R : Type*} [SMul R ℝ] [ContinuousConstSMul R ℝ] (c : R)
    (u : PeriodicContinuous T) : ⇑(c • u) = c • ⇑u := rfl

instance : AddCommGroup (PeriodicContinuous T) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub (fun _ _ => rfl)
    (fun _ _ => rfl)

instance : Module ℝ (PeriodicContinuous T) :=
  DFunLike.coe_injective.module ℝ
    ({ toFun := (⇑), map_zero' := coe_zero, map_add' := coe_add } : PeriodicContinuous T →+ (ℝ → ℝ))
    coe_smul

/-- **Bounded continuous function of a periodic continuous function.** For $T > 0$, a continuous
$T$-periodic real function is bounded, so it is a bounded continuous function on $\mathbb{R}$.

Source: introduced here. -/
noncomputable def toBCF [Fact (0 < T)] (u : PeriodicContinuous T) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨u, u.continuous⟩
    (Classical.choose (Metric.isBounded_range_iff.mp
      (u.periodic.isBounded_of_continuous (Fact.out : 0 < T).ne' u.continuous)))
    (Classical.choose_spec (Metric.isBounded_range_iff.mp
      (u.periodic.isBounded_of_continuous (Fact.out : 0 < T).ne' u.continuous)))

@[simp]
theorem toBCF_apply [Fact (0 < T)] (u : PeriodicContinuous T) (t : ℝ) : u.toBCF t = u t :=
  rfl

/-- **Bounded continuous functions of periodic continuous functions, as a linear map.** For
$T > 0$, the map sending a continuous $T$-periodic real function to itself as a bounded continuous
function on $\mathbb{R}$; it is linear and injective.

Source: introduced here. -/
noncomputable def toBCFLinear (T : ℝ) [Fact (0 < T)] :
    PeriodicContinuous T →ₗ[ℝ] (ℝ →ᵇ ℝ) where
  toFun := toBCF
  map_add' u v := by
    ext t
    rfl
  map_smul' c u := by
    ext t
    rfl

theorem toBCFLinear_injective (T : ℝ) [Fact (0 < T)] : Injective (toBCFLinear T) :=
  fun _ _ h => ext fun t => DFunLike.congr_fun h t

noncomputable instance [Fact (0 < T)] : NormedAddCommGroup (PeriodicContinuous T) :=
  NormedAddCommGroup.induced _ _ (toBCFLinear T) (toBCFLinear_injective T)

noncomputable instance [Fact (0 < T)] : NormedSpace ℝ (PeriodicContinuous T) :=
  NormedSpace.induced ℝ _ _ (toBCFLinear T)

theorem norm_def [Fact (0 < T)] (u : PeriodicContinuous T) : ‖u‖ = ‖u.toBCF‖ :=
  rfl

theorem norm_apply_le [Fact (0 < T)] (u : PeriodicContinuous T) (t : ℝ) : ‖u t‖ ≤ ‖u‖ := by
  rw [norm_def, ← toBCF_apply]
  exact u.toBCF.norm_coe_le_norm t

/-- **Supremum norm of a periodic continuous function over one period.** For $T > 0$, the norm of
a continuous $T$-periodic real function $u$ is $\sup_{0 \le t \le T} |u(t)|$, the supremum over
one period, read in $\mathbb{R}$ from the extended supremum norm `supNormOn` on $[0, T]$.

Source: derived here. -/
theorem norm_eq_supNormOn [Fact (0 < T)] (u : PeriodicContinuous T) :
    ‖u‖ = (supNormOn (⇑u) (Icc 0 T)).toReal := by
  have hle : supNormOn (⇑u) (Icc 0 T) ≤ ENNReal.ofReal ‖u‖ :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (norm_apply_le u x)
  have hne : supNormOn (⇑u) (Icc 0 T) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  apply le_antisymm
  · rw [norm_def, BoundedContinuousFunction.norm_le ENNReal.toReal_nonneg]
    intro t
    obtain ⟨y, hy, hty⟩ := u.periodic.exists_mem_Ico₀ (Fact.out : 0 < T) t
    rw [toBCF_apply, hty, ← ENNReal.ofReal_le_iff_le_toReal hne]
    exact le_iSup (fun x : Icc 0 T => ENNReal.ofReal ‖u x‖) ⟨y, Ico_subset_Icc_self hy⟩
  · rw [← ENNReal.toReal_ofReal (norm_nonneg u)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

end PeriodicContinuous

namespace PeriodicC2

variable {T : ℝ}

instance : FunLike (PeriodicC2 T) ℝ ℝ where
  coe := toFun
  coe_injective u v h := by
    cases u
    cases v
    congr

@[ext]
theorem ext {u v : PeriodicC2 T} (h : ∀ t, u t = v t) : u = v :=
  DFunLike.ext _ _ h

theorem contDiff (u : PeriodicC2 T) : ContDiff ℝ 2 u :=
  u.contDiff_toFun

theorem periodic (u : PeriodicC2 T) : Periodic u T :=
  u.periodic_toFun

theorem differentiable (u : PeriodicC2 T) : Differentiable ℝ u :=
  ContDiff.differentiable u.contDiff two_ne_zero

theorem contDiff_deriv (u : PeriodicC2 T) : ContDiff ℝ 1 (deriv u) :=
  ContDiff.deriv' (by rw [one_add_one_eq_two]; exact u.contDiff)

theorem differentiable_deriv (u : PeriodicC2 T) : Differentiable ℝ (deriv u) :=
  ContDiff.differentiable u.contDiff_deriv one_ne_zero

@[simp]
theorem coe_mk (f : ℝ → ℝ) (hc : ContDiff ℝ 2 f) (hp : Periodic f T) :
    ⇑(⟨f, hc, hp⟩ : PeriodicC2 T) = f :=
  rfl

instance : Zero (PeriodicC2 T) :=
  ⟨⟨0, contDiff_const, fun _ => rfl⟩⟩

instance : Add (PeriodicC2 T) :=
  ⟨fun u v => ⟨u + v, ContDiff.add u.contDiff v.contDiff, u.periodic.add v.periodic⟩⟩

instance : Neg (PeriodicC2 T) :=
  ⟨fun u => ⟨-u, ContDiff.neg u.contDiff, fun t => by simp [u.periodic t]⟩⟩

instance : Sub (PeriodicC2 T) :=
  ⟨fun u v => ⟨u - v, ContDiff.sub u.contDiff v.contDiff, u.periodic.sub v.periodic⟩⟩

instance {R : Type*} [Semiring R] [Module R ℝ] [SMulCommClass ℝ R ℝ] [ContinuousConstSMul R ℝ] :
    SMul R (PeriodicC2 T) :=
  ⟨fun c u => ⟨c • ⇑u, ContDiff.const_smul c u.contDiff, u.periodic.smul c⟩⟩

@[simp] theorem coe_zero : ⇑(0 : PeriodicC2 T) = 0 := rfl
@[simp] theorem coe_add (u v : PeriodicC2 T) : ⇑(u + v) = u + v := rfl
@[simp] theorem coe_neg (u : PeriodicC2 T) : ⇑(-u) = -u := rfl
@[simp] theorem coe_sub (u v : PeriodicC2 T) : ⇑(u - v) = u - v := rfl
@[simp] theorem coe_smul {R : Type*} [Semiring R] [Module R ℝ] [SMulCommClass ℝ R ℝ]
    [ContinuousConstSMul R ℝ] (c : R) (u : PeriodicC2 T) : ⇑(c • u) = c • ⇑u := rfl

instance : AddCommGroup (PeriodicC2 T) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub (fun _ _ => rfl)
    (fun _ _ => rfl)

instance : Module ℝ (PeriodicC2 T) :=
  DFunLike.coe_injective.module ℝ
    ({ toFun := (⇑), map_zero' := coe_zero, map_add' := coe_add } : PeriodicC2 T →+ (ℝ → ℝ))
    coe_smul

/-- **A periodic twice continuously differentiable function as a periodic continuous one.** A
twice continuously differentiable $T$-periodic real function $u$, as a continuous $T$-periodic
function.

Source: introduced here. -/
def toPeriodicContinuous (u : PeriodicC2 T) : PeriodicContinuous T :=
  ⟨u, ContDiff.continuous u.contDiff, u.periodic⟩

/-- **Derivative of a periodic twice continuously differentiable function.** The derivative $u'$
of a twice continuously differentiable $T$-periodic real function $u$, as a continuous
$T$-periodic function.

Source: introduced here. -/
noncomputable def derivPC (u : PeriodicC2 T) : PeriodicContinuous T :=
  ⟨deriv u, ContDiff.continuous_deriv u.contDiff one_le_two, fun t => by
    -- The derivative of a `T`-periodic function is `T`-periodic: `main`'s public
    -- `Function.Periodic.deriv`, in
    -- `MathlibExt.Analysis.SpecialFunctions.Elliptic.ArgumentPrincipleSteps`, at `ℝ`; importing
    -- that module would add about 1,240 build jobs here.
    rw [← deriv_comp_add_const]
    congr 1
    funext s
    exact u.periodic s⟩

/-- **Second derivative of a periodic twice continuously differentiable function.** The second
derivative $u''$ of a twice continuously differentiable $T$-periodic real function $u$, as a
continuous $T$-periodic function.

Source: introduced here. -/
noncomputable def deriv2PC (u : PeriodicC2 T) : PeriodicContinuous T :=
  ⟨deriv (deriv u), ContDiff.continuous_deriv u.contDiff_deriv le_rfl,
    fun t => by
      rw [← deriv_comp_add_const]
      congr 1
      funext s
      exact u.derivPC.periodic s⟩

@[simp]
theorem toPeriodicContinuous_apply (u : PeriodicC2 T) (t : ℝ) : u.toPeriodicContinuous t = u t :=
  rfl

@[simp]
theorem derivPC_apply (u : PeriodicC2 T) (t : ℝ) : u.derivPC t = deriv u t :=
  rfl

@[simp]
theorem deriv2PC_apply (u : PeriodicC2 T) (t : ℝ) : u.deriv2PC t = deriv (deriv u) t :=
  rfl

theorem deriv_coe_add (u v : PeriodicC2 T) : deriv (⇑u + ⇑v) = deriv u + deriv v :=
  funext fun t => _root_.deriv_add (u.differentiable t) (v.differentiable t)

theorem deriv_coe_smul (c : ℝ) (u : PeriodicC2 T) : deriv (c • ⇑u) = c • deriv u :=
  funext fun t => deriv_const_smul c (u.differentiable t)

theorem deriv_deriv_coe_add (u v : PeriodicC2 T) :
    deriv (deriv (⇑u + ⇑v)) = deriv (deriv u) + deriv (deriv v) := by
  rw [deriv_coe_add]
  exact funext fun t => _root_.deriv_add (u.differentiable_deriv t) (v.differentiable_deriv t)

theorem deriv_deriv_coe_smul (c : ℝ) (u : PeriodicC2 T) :
    deriv (deriv (c • ⇑u)) = c • deriv (deriv u) := by
  rw [deriv_coe_smul]
  exact funext fun t => deriv_const_smul c (u.differentiable_deriv t)

/-- **Jet of a periodic twice continuously differentiable function.** For $T > 0$ and a twice
continuously differentiable $T$-periodic real function $u$, the triple $(u, u', u'')$ of bounded
continuous functions on $\mathbb{R}$, in the product whose norm is the sum of the three supremum
norms.

Source: introduced here. -/
noncomputable def jet [Fact (0 < T)] (u : PeriodicC2 T) : PiLp 1 (fun _ : Fin 3 => ℝ →ᵇ ℝ) :=
  WithLp.toLp 1 ![u.toPeriodicContinuous.toBCF, u.derivPC.toBCF, u.deriv2PC.toBCF]

/-- **Jets of periodic twice continuously differentiable functions, as a linear map.** For
$T > 0$, the map $u \mapsto (u, u', u'')$ of `PeriodicC2.jet`; it is linear and injective.

Source: introduced here. -/
noncomputable def jetLinear (T : ℝ) [Fact (0 < T)] :
    PeriodicC2 T →ₗ[ℝ] PiLp 1 (fun _ : Fin 3 => ℝ →ᵇ ℝ) where
  toFun := jet
  map_add' u v := by
    ext i t
    fin_cases i
    · rfl
    · simp [jet, deriv_coe_add]
    · simp [jet, deriv_deriv_coe_add]
  map_smul' c u := by
    ext i t
    fin_cases i
    · rfl
    · simp [jet, deriv_coe_smul]
    · simp [jet, deriv_deriv_coe_smul]

theorem jetLinear_injective (T : ℝ) [Fact (0 < T)] : Injective (jetLinear T) := by
  intro u v h
  ext t
  have := congrArg (fun x : PiLp 1 (fun _ : Fin 3 => ℝ →ᵇ ℝ) => x 0 t) h
  simpa [jetLinear, jet, toPeriodicContinuous] using this

noncomputable instance [Fact (0 < T)] : NormedAddCommGroup (PeriodicC2 T) :=
  NormedAddCommGroup.induced _ _ (jetLinear T) (jetLinear_injective T)

noncomputable instance [Fact (0 < T)] : NormedSpace ℝ (PeriodicC2 T) :=
  NormedSpace.induced ℝ _ _ (jetLinear T)

theorem norm_def [Fact (0 < T)] (u : PeriodicC2 T) :
    ‖u‖ = ‖u.toPeriodicContinuous‖ + ‖u.derivPC‖ + ‖u.deriv2PC‖ := by
  change ‖u.jet‖ = _
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
  rfl

/-- **The $C^2$ norm of a periodic function over one period.** For $T > 0$, the norm of a twice
continuously differentiable $T$-periodic real function $u$ is
$\|u\|_\infty + \|u'\|_\infty + \|u''\|_\infty$, each supremum taken over one period $[0, T]$ and
read in $\mathbb{R}$ from the extended supremum norm `supNormOn`.

Source: derived here. -/
theorem norm_eq_supNormOn [Fact (0 < T)] (u : PeriodicC2 T) :
    ‖u‖ = (supNormOn (⇑u) (Icc 0 T)).toReal + (supNormOn (deriv u) (Icc 0 T)).toReal +
      (supNormOn (deriv (deriv u)) (Icc 0 T)).toReal := by
  rw [norm_def, PeriodicContinuous.norm_eq_supNormOn, PeriodicContinuous.norm_eq_supNormOn,
    PeriodicContinuous.norm_eq_supNormOn]
  rfl

end PeriodicC2

/-- **Periodic pendulum forcing map.** For a real number $T$, the map $F_T$ from the twice
continuously differentiable $T$-periodic real functions (`PeriodicC2 T`) to the continuous
$T$-periodic real functions (`PeriodicContinuous T`) that assigns to an angle $u$ the forcing
$$F_T(u)(t) = u''(t) + \sin(u(t)).$$
For $T > 0$ the two spaces carry the norm $\|u\|_{C^2} = \|u\|_\infty + \|u'\|_\infty +
\|u''\|_\infty$ and the supremum norm, with suprema over one period
(`PeriodicC2.norm_eq_supNormOn` and `PeriodicContinuous.norm_eq_supNormOn`).

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis* (Chapter 13, §13.4, Example 13.21,
pp. 397–398, (13.31))][hunter2001applied] and [J. K. Hunter and
B. Nachtergaele, *Applied Analysis* (Chapter 5, §5.1, Examples 5.3–5.4,
p. 92)][hunter2001applied].
The map is defined for every real $T$. For $T > 0$ both norms use one period. -/
noncomputable def pendulumForcing {T : ℝ} (u : PeriodicC2 T) : PeriodicContinuous T :=
  ⟨fun t => deriv (deriv u) t + Real.sin (u t),
    (ContDiff.continuous_deriv u.contDiff_deriv le_rfl).add
      (Real.continuous_sin.comp (ContDiff.continuous u.contDiff)),
    fun t => by
      simp only [show deriv (deriv u) (t + T) = deriv (deriv u) t from u.deriv2PC.periodic t,
        u.periodic t]⟩

@[simp]
theorem pendulumForcing_apply {T : ℝ} (u : PeriodicC2 T) (t : ℝ) :
    pendulumForcing u t = deriv (deriv u) t + Real.sin (u t) :=
  rfl

/-- **Checking the pendulum equation on one period.** Let $T > 0$, let $u$ be a real
$T$-periodic $C^2$ function on $\mathbb{R}$ and let $h$ be a continuous real $T$-periodic
function on $\mathbb{R}$. The forcing of $u$ equals $h$ on the whole line if and only if
$u''(t) + \sin(u(t)) = h(t)$ for every $t \in [0,T)$.

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis* (Chapter 13, §13.4,
Example 13.21, pp. 397–398, (13.31))][hunter2001applied] for the equation.
The reduction to one period is derived here. -/
theorem pendulumForcing_eq_iff_on_Ico {T : ℝ} (hT : 0 < T) (u : PeriodicC2 T)
    (h : PeriodicContinuous T) :
    pendulumForcing u = h ↔
      ∀ t ∈ Ico 0 T, deriv (deriv u) t + Real.sin (u t) = h t := by
  constructor
  · rintro rfl t _
    rfl
  · intro heq
    ext t
    obtain ⟨s, hs, hts⟩ := ((pendulumForcing u).periodic.sub h.periodic).exists_mem_Ico₀ hT t
    exact sub_eq_zero.mp (hts.trans (sub_eq_zero.mpr (heq s hs)))

end MathlibExt.Analysis.Calculus.PendulumForcing
