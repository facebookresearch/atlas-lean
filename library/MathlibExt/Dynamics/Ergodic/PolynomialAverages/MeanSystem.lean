/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.PolynomialSequence
public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.HilbertConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Finitely additive measure preserving systems

A `MeanSystem` is an action of an abelian group on a set, together with an invariant positive
linear functional on an invariant algebra of bounded real functions. An example is an action by
transformations that preserve a finite measure, with the integral on the bounded measurable
functions; countable additivity is not required.

## Main definitions

* `MeanSystem`: an action with an invariant mean on an algebra of bounded functions.
* `MeanSystem.Pre`: the algebra of a system with the inner product `⟪f, g⟫ = mean (f * g)`.
* `MeanSystem.ultra`: the system on `ℕ × ℕ × Ω` whose mean is the limit along an ultrafilter of the
  averages over `m < N` of the means on the fibres over `(N, m)`.
* `MeanSystem.avg`: averages of products of functions along sequences of group elements.
-/

@[expose] public section

namespace MathlibExt.Dynamics.PolynomialAverages

open Filter Topology Finset
open scoped InnerProductSpace

universe u

/-- An action of an abelian group `G` on a set `Ω`, together with an invariant algebra of bounded
real functions on `Ω` and an invariant positive linear functional `mean` on this algebra. The
values of `mean` outside the algebra are irrelevant. -/
structure MeanSystem (G : Type) [AddCommGroup G] (Ω : Type u) where
  /-- The action of the group. -/
  act : G → Ω → Ω
  /-- The invariant algebra of bounded functions. -/
  alg : Subalgebra ℝ (Ω → ℝ)
  /-- The invariant positive linear functional. -/
  mean : (Ω → ℝ) → ℝ
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ g h x, act (g + h) x = act g (act h x)
  bounded : ∀ f ∈ alg, ∃ C, ∀ x, |f x| ≤ C
  comp_mem : ∀ f ∈ alg, ∀ g, (fun x => f (act g x)) ∈ alg
  mean_add : ∀ f ∈ alg, ∀ g ∈ alg, mean (f + g) = mean f + mean g
  mean_smul : ∀ c : ℝ, ∀ f ∈ alg, mean (c • f) = c * mean f
  mean_nonneg : ∀ f ∈ alg, (∀ x, 0 ≤ f x) → 0 ≤ mean f
  mean_comp : ∀ f ∈ alg, ∀ g, mean (fun x => f (act g x)) = mean f

namespace MeanSystem

variable {G : Type} [AddCommGroup G] {Ω : Type u} (S : MeanSystem G Ω)

private lemma mean_sub {f g : Ω → ℝ} (hf : f ∈ S.alg) (hg : g ∈ S.alg) :
    S.mean (f - g) = S.mean f - S.mean g := by
  have h1 : f - g = f + (-1 : ℝ) • g := by
    funext x; simp [sub_eq_add_neg]
  rw [h1, S.mean_add f hf _ (S.alg.smul_mem hg _), S.mean_smul _ g hg]
  ring

/-- In a mean system the mean of the zero function is zero. -/
lemma mean_zero : S.mean 0 = 0 := by
  have := S.mean_sub S.alg.zero_mem S.alg.zero_mem
  simpa using this

/-- The mean is monotone on the algebra of a system: if `f` and `g` lie in the algebra and
`f x ≤ g x` for every `x`, then `mean f ≤ mean g`. -/
lemma mean_mono {f g : Ω → ℝ} (hf : f ∈ S.alg) (hg : g ∈ S.alg) (h : ∀ x, f x ≤ g x) :
    S.mean f ≤ S.mean g := by
  have := S.mean_nonneg (g - f) (S.alg.sub_mem hg hf) fun x => sub_nonneg.2 (h x)
  rw [S.mean_sub hg hf] at this
  linarith

/-- The mean of a finite sum of functions in the algebra of a system is the sum of their means. -/
lemma mean_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, f i ∈ S.alg) :
    S.mean (∑ i ∈ s, f i) = ∑ i ∈ s, S.mean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.mean_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, S.mean_add _ (hf a (mem_insert_self _ _)) _
      (S.alg.sum_mem fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- Every constant function lies in the algebra of a system. -/
lemma const_mem (c : ℝ) : (fun _ => c) ∈ S.alg := S.alg.algebraMap_mem c

/-- In a mean system the mean of the constant function `c` is `c` times the mean of the constant
function `1`. -/
lemma mean_const (c : ℝ) : S.mean (fun _ => c) = c * S.mean 1 := by
  rw [← S.mean_smul c 1 S.alg.one_mem]
  congr 1
  funext x
  simp

private lemma mean_one_nonneg : 0 ≤ S.mean 1 :=
  S.mean_nonneg 1 S.alg.one_mem fun _ => zero_le_one

private lemma abs_mean_le {f : Ω → ℝ} (hf : f ∈ S.alg) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |S.mean f| ≤ C * S.mean 1 := by
  have h1 := S.mean_mono (S.const_mem (-C)) hf fun x => (abs_le.1 (hC x)).1
  have h2 := S.mean_mono hf (S.const_mem C) fun x => (abs_le.1 (hC x)).2
  rw [S.mean_const] at h1 h2
  exact abs_le.2 ⟨by linarith, h2⟩

/-! ### The pre-Hilbert space of a system -/

/-- The algebra of a system, with the inner product `⟪f, g⟫ = mean (f * g)`. -/
def Pre : Type u := S.alg

/-- The pre-Hilbert space of a system is an abelian group under pointwise addition. -/
instance instAddCommGroupPre : AddCommGroup S.Pre := inferInstanceAs (AddCommGroup S.alg)

/-- The pre-Hilbert space of a system is a real vector space under pointwise operations. -/
instance instModulePre : Module ℝ S.Pre := inferInstanceAs (Module ℝ S.alg)

/-- The function underlying an element of the pre-Hilbert space. -/
def val : S.Pre →ₗ[ℝ] (Ω → ℝ) := S.alg.val.toLinearMap

/-- An element of the algebra, seen in the pre-Hilbert space. -/
def toPre (f : Ω → ℝ) (hf : f ∈ S.alg) : S.Pre := ⟨f, hf⟩

/-- A function `f` in the algebra of a system, seen in the pre-Hilbert space of the system, has
underlying function `f`. -/
@[simp] lemma val_toPre (f : Ω → ℝ) (hf : f ∈ S.alg) : S.val (S.toPre f hf) = f := rfl

/-- The function underlying an element of the pre-Hilbert space of a system lies in its algebra. -/
lemma val_mem (f : S.Pre) : S.val f ∈ S.alg := f.2

/-- The positive semidefinite inner product `⟪f, g⟫ = mean (f * g)`. -/
@[instance_reducible]
def preCore : PreInnerProductSpace.Core ℝ S.Pre where
  inner f g := S.mean (S.val f * S.val g)
  conj_inner_symm f g := by simp [mul_comm]
  re_inner_nonneg f := by
    simpa using S.mean_nonneg _ (S.alg.mul_mem (S.val_mem f) (S.val_mem f))
      fun x => mul_self_nonneg _
  add_left f g h := by
    rw [map_add, add_mul]
    exact S.mean_add _ (S.alg.mul_mem (S.val_mem f) (S.val_mem h)) _
      (S.alg.mul_mem (S.val_mem g) (S.val_mem h))
  smul_left f g c := by
    rw [map_smul, smul_mul_assoc]
    simpa using S.mean_smul c _ (S.alg.mul_mem (S.val_mem f) (S.val_mem g))

/-- The seminormed group structure on the pre-Hilbert space of a system, with
`‖f‖ = √(mean (f * f))`. -/
noncomputable instance instSeminormedAddCommGroupPre : SeminormedAddCommGroup S.Pre :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := S.preCore)

/-- The real inner product space structure on the pre-Hilbert space of a system, with the positive
semidefinite inner product `⟪f, g⟫ = mean (f * g)`. -/
noncomputable instance instInnerProductSpacePre : InnerProductSpace ℝ S.Pre :=
  InnerProductSpace.ofCore S.preCore

/-- The inner product of two elements of the pre-Hilbert space of a system is the mean of the
product of their underlying functions. -/
lemma inner_def (f g : S.Pre) : ⟪f, g⟫_ℝ = S.mean (S.val f * S.val g) := rfl

/-- The squared seminorm of an element of the pre-Hilbert space of a system is the mean of the
square of its underlying function. -/
lemma norm_sq (f : S.Pre) : ‖f‖ ^ 2 = S.mean (S.val f * S.val f) := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

/-! ### The ultraproduct of the averages -/

/-- The averages whose limit along an ultrafilter defines the mean of `MeanSystem.ultra`. -/
noncomputable def fibreMean (F : ℕ × ℕ × Ω → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ m ∈ range N, S.mean fun x => F (N, m, x)

/-- The algebra of bounded functions on `ℕ × ℕ × Ω` whose restrictions to the fibres lie in the
algebra of the system. -/
def ultraAlg : Subalgebra ℝ (ℕ × ℕ × Ω → ℝ) where
  carrier := {F | (∀ N m, (fun x => F (N, m, x)) ∈ S.alg) ∧ ∃ C, ∀ y, |F y| ≤ C}
  mul_mem' := by
    rintro F F' ⟨hF, C, hC⟩ ⟨hF', C', hC'⟩
    refine ⟨fun N m => S.alg.mul_mem (hF N m) (hF' N m), C * C', fun y => ?_⟩
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hC y) (hC' y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))
  add_mem' := by
    rintro F F' ⟨hF, C, hC⟩ ⟨hF', C', hC'⟩
    exact ⟨fun N m => S.alg.add_mem (hF N m) (hF' N m), C + C', fun y =>
      (abs_add_le _ _).trans (add_le_add (hC y) (hC' y))⟩
  algebraMap_mem' c := ⟨fun N m => S.const_mem c, |c|, fun y => le_rfl⟩

private lemma abs_fibreMean_le {F : ℕ × ℕ × Ω → ℝ} (hF : F ∈ S.ultraAlg) {C : ℝ}
    (hC : ∀ y, |F y| ≤ C) (N : ℕ) : |S.fibreMean F N| ≤ |C| * S.mean 1 := by
  have h0 : 0 ≤ |C| * S.mean 1 := mul_nonneg (abs_nonneg _) S.mean_one_nonneg
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [fibreMean] using h0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : |∑ m ∈ range N, S.mean fun x => F (N, m, x)| ≤ N * (|C| * S.mean 1) := by
    calc |∑ m ∈ range N, S.mean fun x => F (N, m, x)|
        ≤ ∑ m ∈ range N, |S.mean fun x => F (N, m, x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ range N, |C| * S.mean 1 := sum_le_sum fun m _ =>
          S.abs_mean_le (hF.1 N m) fun x => (hC _).trans (le_abs_self C)
      _ = _ := by simp
  rw [fibreMean, abs_mul, abs_of_nonneg (inv_nonneg.2 hN'.le), inv_mul_le_iff₀ hN']
  exact h1

/-- The limit of the averages `fibreMean` along an ultrafilter. -/
noncomputable def ultraMean (U : Ultrafilter ℕ) (F : ℕ × ℕ × Ω → ℝ) : ℝ :=
  limUnder (U : Filter ℕ) (S.fibreMean F)

/-- For every `F` in the algebra `ultraAlg`, the averages `fibreMean F N` converge to
`ultraMean U F` along the ultrafilter `U`. -/
lemma tendsto_fibreMean (U : Ultrafilter ℕ) {F : ℕ × ℕ × Ω → ℝ} (hF : F ∈ S.ultraAlg) :
    Tendsto (S.fibreMean F) U (𝓝 (S.ultraMean U F)) := by
  obtain ⟨C, hC⟩ := hF.2
  exact tendsto_nhds_limUnder
    (exists_tendsto_ultrafilter_of_abs_le U (S.abs_fibreMean_le hF hC))

/-- The system on `ℕ × ℕ × Ω` in which the group of all functions `ℕ → G` acts by
`g • (N, m, x) = (N, m, g m • x)`, with the functional that maps `F` to the limit along `U` of the
averages of `mean (F (N, m, ·))` over `m < N`. -/
noncomputable def ultra (U : Ultrafilter ℕ) : MeanSystem (ℕ → G) (ℕ × ℕ × Ω) where
  act g y := (y.1, y.2.1, S.act (g y.2.1) y.2.2)
  alg := S.ultraAlg
  mean := S.ultraMean U
  act_zero y := by simp [S.act_zero]
  act_add g h y := by simp [S.act_add]
  bounded F hF := hF.2
  comp_mem F hF g := by
    obtain ⟨hF1, C, hC⟩ := hF
    exact ⟨fun N m => S.comp_mem _ (hF1 N m) (g m), C, fun y => hC _⟩
  mean_add F hF F' hF' := by
    refine tendsto_nhds_unique (S.tendsto_fibreMean U (S.ultraAlg.add_mem hF hF'))
      (((S.tendsto_fibreMean U hF).add (S.tendsto_fibreMean U hF')).congr fun N => ?_)
    rw [fibreMean, fibreMean, fibreMean, ← mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun m _ => (S.mean_add _ (hF.1 N m) _ (hF'.1 N m)).symm
  mean_smul c F hF := by
    refine tendsto_nhds_unique (S.tendsto_fibreMean U (S.ultraAlg.smul_mem hF c))
      (((S.tendsto_fibreMean U hF).const_mul c).congr fun N => ?_)
    rw [fibreMean, fibreMean, mul_left_comm, mul_sum]
    congr 1
    exact sum_congr rfl fun m _ => (S.mean_smul c _ (hF.1 N m)).symm
  mean_nonneg F hF h0 := by
    refine ge_of_tendsto (S.tendsto_fibreMean U hF) (Eventually.of_forall fun N => ?_)
    exact mul_nonneg (inv_nonneg.2 N.cast_nonneg)
      (sum_nonneg fun m _ => S.mean_nonneg _ (hF.1 N m) fun x => h0 _)
  mean_comp F hF g := by
    refine tendsto_nhds_unique (S.tendsto_fibreMean U
      ⟨fun N m => S.comp_mem _ (hF.1 N m) (g m), hF.2.imp fun C hC y => hC _⟩)
      ((S.tendsto_fibreMean U hF).congr fun N => ?_)
    rw [fibreMean, fibreMean]
    congr 1
    exact sum_congr rfl fun m _ => (S.mean_comp _ (hF.1 N m) (g m)).symm

/-! ### Averages of products along families of sequences -/

/-- The average over `n < K` of the products of the functions `f i` along the sequences `g i`. -/
noncomputable def avg {ι : Type} [Fintype ι] (g : ι → ℕ → G) (f : ι → Ω → ℝ) (K : ℕ) (x : Ω) : ℝ :=
  (K : ℝ)⁻¹ * ∑ n ∈ range K, ∏ i, f i (S.act (g i n) x)

/-- For functions `f i` in the algebra of a system and group elements `a i`, indexed by a finite
type, the function `x ↦ ∏ i, f i (a i • x)` lies in the algebra. -/
lemma prod_mem {ι : Type} [Fintype ι] {f : ι → Ω → ℝ} (hf : ∀ i, f i ∈ S.alg) (a : ι → G) :
    (fun x => ∏ i, f i (S.act (a i) x)) ∈ S.alg := by
  have h : (∏ i, fun x => f i (S.act (a i) x)) ∈ S.alg :=
    S.alg.prod_mem fun i _ => S.comp_mem _ (hf i) (a i)
  have e : (fun x => ∏ i, f i (S.act (a i) x)) = ∏ i, fun x => f i (S.act (a i) x) := by
    funext x; simp
  rwa [e]

/-- If all the functions `f i` lie in the algebra of a system, then so does every average
`avg g f K`. -/
lemma avg_mem {ι : Type} [Fintype ι] {g : ι → ℕ → G} {f : ι → Ω → ℝ} (hf : ∀ i, f i ∈ S.alg)
    (K : ℕ) : S.avg g f K ∈ S.alg := by
  have h : (K : ℝ)⁻¹ • (∑ n ∈ range K, fun x => ∏ i, f i (S.act (g i n) x)) ∈ S.alg :=
    S.alg.smul_mem (S.alg.sum_mem fun n _ => S.prod_mem hf fun i => g i n) _
  have e : S.avg g f K = (K : ℝ)⁻¹ • (∑ n ∈ range K, fun x => ∏ i, f i (S.act (g i n) x)) := by
    funext x; simp [avg]
  rwa [e]

end MeanSystem

end MathlibExt.Dynamics.PolynomialAverages
