/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FollowTheRegularizedLeader
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Follow the perturbed leader

In online linear optimization, a finite set `α` of decisions is represented by vectors
`v a : I → ℝ`, for a finite set `I`; in round $t$ a cost vector `ℓ t : I → ℝ` is revealed and
decision $a$ costs $\langle v_a, \ell_t \rangle$ (`v a ⬝ᵥ ℓ t`). Follow the perturbed leader with
parameter $\varepsilon > 0$ draws $u$ uniformly from the cube $[0, 1]^I$ and plays, in round $t$,
a decision minimizing the cost of $\sum_{s<t} \ell_s + u / \varepsilon$, ties going to the least
decision in a fixed linear order on `α`. Its expected cost over the rounds $t < T$ exceeds that of
any fixed decision by at most $D / \varepsilon + \varepsilon RAT$, where $D$ bounds
$\langle v_a - v_b, u \rangle$ on the cube, $R$ the cost differences
$\langle v_a - v_b, \ell_t \rangle$, and $A$ the $\ell^1$ norms of the cost vectors. At
$\varepsilon = \sqrt{D / (RAT)}$ this is $2\sqrt{DRAT}$, and $2\sqrt{NT}$ for $N$ experts with
losses in $[0, 1]$.

## Main results

* `Cslib.MachineLearning.FollowThePerturbedLeader.setIntegral_cost_fpl_le`: the three bounds.

## Implementation notes

* `leader` and `fpl` are helpers; the theorem's docstring defines follow the perturbed leader.
* The expectation over the perturbation is the integral over the cube `Set.Icc 0 1` of `I → ℝ`
  against Lebesgue measure, which gives the cube volume $1$.
* For a fixed perturbation $u$, follow the perturbed leader is follow the regularized leader with
  the linear regularizer $a \mapsto \langle v_a, u \rangle / \varepsilon$ (`isFTRLRun_fpl`), so
  the be-the-leader bound `Cslib.MachineLearning.FollowTheRegularizedLeader.be_the_leader` bounds
  its regret by $D / \varepsilon$ plus the costs of the changes of leader.
* The leader of round $t + 1$ at $u$ is the leader of round $t$ at $u + \varepsilon \ell_t$, so
  the expected cost of the leader one round ahead is the integral of the round's cost over the
  cube translated by $\varepsilon \ell_t$. As the round's cost minus its least value lies in
  $[0, R]$, the two expected costs differ by at most $R$ times the volume of the cube minus that
  translate, which is at most $\varepsilon \sum_i \lvert \ell_t(i) \rvert$.
* With $u / \varepsilon$ read as $0$ at $\varepsilon = 0$ and $D / (RAT)$ as $0$ when $RAT = 0$,
  the bound at the tuned parameter holds with no positivity assumption: when $D$, $R$, $A$ or $T$
  is $0$, every decision costs the same in each round.

## References

* A. Kalai and S. Vempala, *Efficient Algorithms for Online Decision Problems*, version of the
  16th Conference on Computational Learning Theory (COLT 2003), as posted by S. Vempala (the
  version read): §2.1 (pp. 4–5), §2.2 with Theorem 1 (p. 6), §3.1 (p. 9), and Lemmas 3 and 4 with
  the proof of Theorem 1 (p. 13).
* A. Kalai and S. Vempala, *Efficient Algorithms for Online Decision Problems*, Journal of
  Computer and System Sciences 71 (2005), 291–307 (not read).
-/

@[expose] public section

namespace Cslib.MachineLearning.FollowThePerturbedLeader

open Finset MeasureTheory
open Cslib.MachineLearning.FollowTheRegularizedLeader

variable {α I : Type*} [Fintype α] [LinearOrder α] [Nonempty α] [Fintype I]

/-! ### Leaders -/

-- The least decision, in the order of `α`, among those minimizing the cost `v a ⬝ᵥ x` of `x`.
@[nolint docBlame]
noncomputable def leader (v : α → I → ℝ) (x : I → ℝ) : α :=
  (univ.filter fun a => ∀ b, v a ⬝ᵥ x ≤ v b ⬝ᵥ x).min' (by
    obtain ⟨a, -, ha⟩ := univ.exists_min_image (fun a => v a ⬝ᵥ x) univ_nonempty
    exact ⟨a, mem_filter.2 ⟨mem_univ a, fun b => ha b (mem_univ b)⟩⟩)

-- The leader is a minimizer.
theorem leader_mem (v : α → I → ℝ) (x : I → ℝ) :
    leader v x ∈ univ.filter fun a => ∀ b, v a ⬝ᵥ x ≤ v b ⬝ᵥ x := by
  unfold leader
  exact min'_mem _ _

-- The leader minimizes the cost.
theorem leader_le (v : α → I → ℝ) (x : I → ℝ) (b : α) : v (leader v x) ⬝ᵥ x ≤ v b ⬝ᵥ x :=
  (mem_filter.1 (leader_mem v x)).2 b

-- The leader is the least minimizer.
theorem leader_eq_iff (v : α → I → ℝ) (x : I → ℝ) (a : α) :
    leader v x = a ↔ (∀ b, v a ⬝ᵥ x ≤ v b ⬝ᵥ x) ∧ ∀ b, (∀ c, v b ⬝ᵥ x ≤ v c ⬝ᵥ x) → a ≤ b := by
  constructor
  · rintro rfl
    refine ⟨leader_le v x, fun b hb => ?_⟩
    unfold leader
    exact min'_le _ b (mem_filter.2 ⟨mem_univ b, hb⟩)
  · rintro ⟨ha, hle⟩
    unfold leader
    refine le_antisymm (min'_le _ a (mem_filter.2 ⟨mem_univ a, ha⟩)) ?_
    exact le_min' _ _ a fun b hb => hle b (mem_filter.1 hb).2

-- The cost of a vector depends measurably on the vector.
private theorem measurable_dotProduct_const (w : I → ℝ) : Measurable fun x : I → ℝ => w ⬝ᵥ x :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

-- The vectors whose leader is a given decision form a measurable set.
private theorem measurableSet_leader_eq (v : α → I → ℝ) (a : α) :
    MeasurableSet {x : I → ℝ | leader v x = a} := by
  have hmin : ∀ b, MeasurableSet {x : I → ℝ | ∀ c, v b ⬝ᵥ x ≤ v c ⬝ᵥ x} := fun b => by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun c =>
      measurableSet_le (measurable_dotProduct_const _) (measurable_dotProduct_const _)
  have hset : {x : I → ℝ | leader v x = a} = {x | ∀ c, v a ⬝ᵥ x ≤ v c ⬝ᵥ x} ∩
      ⋂ b, {x | (∀ c, v b ⬝ᵥ x ≤ v c ⬝ᵥ x) → a ≤ b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, leader_eq_iff]
  rw [hset]
  refine (hmin a).inter (MeasurableSet.iInter fun b => ?_)
  by_cases hab : a ≤ b
  · simp [hab]
  · simp only [hab, imp_false]
    exact (hmin b).compl

-- A function of the leader is measurable.
private theorem measurable_comp_leader (v : α → I → ℝ) (f : α → ℝ) :
    Measurable fun x : I → ℝ => f (leader v x) := by
  have h : (fun x : I → ℝ => f (leader v x)) =
      fun x => ∑ a, {x : I → ℝ | leader v x = a}.indicator (fun _ => f a) x := by
    funext x
    rw [Finset.sum_eq_single (leader v x)]
    · simp
    · intro b _ hb
      simp [Set.indicator, Ne.symm hb]
    · intro h
      exact absurd (mem_univ _) h
  rw [h]
  exact Finset.measurable_sum _ fun a _ =>
    measurable_const.indicator (measurableSet_leader_eq v a)

-- A function of the leader of an affine image of the perturbation is integrable on every set of
-- finite volume.
private theorem integrableOn_comp_leader (v : α → I → ℝ) (f : α → ℝ) (L : I → ℝ) (ε : ℝ)
    {s : Set (I → ℝ)} (hs : volume s ≠ ⊤) :
    IntegrableOn (fun u => f (leader v (L + ε⁻¹ • u))) s :=
  Measure.integrableOn_of_bounded hs
    ((measurable_comp_leader v f).comp
      (measurable_const.add (measurable_id.const_smul ε⁻¹))).aestronglyMeasurable
    (M := ∑ a, |f a|) (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]
      exact single_le_sum (fun a _ => abs_nonneg (f a)) (mem_univ _))

/-! ### Follow the perturbed leader -/

-- The decision of follow the perturbed leader with parameter `ε` in round `t` at the perturbation
-- `u`: the leader of `∑ s < t, ℓ s + ε⁻¹ • u`.
@[nolint docBlame]
noncomputable def fpl (v : α → I → ℝ) (ℓ : ℕ → I → ℝ) (ε : ℝ) (u : I → ℝ) (t : ℕ) : α :=
  leader v (∑ s ∈ range t, ℓ s + ε⁻¹ • u)

-- For a fixed perturbation, follow the perturbed leader is follow the regularized leader with a
-- linear regularizer.
theorem isFTRLRun_fpl (v : α → I → ℝ) (ℓ : ℕ → I → ℝ) (ε : ℝ) (u : I → ℝ) :
    IsFTRLRun (Set.univ : Set α) (fun a => v a ⬝ᵥ (ε⁻¹ • u)) (fun t a => v a ⬝ᵥ ℓ t)
      (fpl v ℓ ε u) := by
  intro t
  refine ⟨Set.mem_univ _, isMinOn_univ_iff.2 fun b => ?_⟩
  have h := leader_le v (∑ s ∈ range t, ℓ s + ε⁻¹ • u) b
  rw [dotProduct_add, dotProduct_add, dotProduct_sum, dotProduct_sum] at h
  simp only [cumObj, fpl]
  linarith

-- Pointwise regret of follow the perturbed leader: at most `D / ε` plus the costs of the changes
-- of leader.
private theorem sum_cost_fpl_le (v : α → I → ℝ) (ℓ : ℕ → I → ℝ) {ε D : ℝ} (hε : 0 < ε)
    (hD : ∀ a b, ∀ u ∈ Set.Icc (0 : I → ℝ) 1, (v a - v b) ⬝ᵥ u ≤ D) (a' : α) {u : I → ℝ}
    (hu : u ∈ Set.Icc (0 : I → ℝ) 1) (T : ℕ) :
    ∑ t ∈ range T, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t ≤ (∑ t ∈ range T, v a' ⬝ᵥ ℓ t + D / ε) +
      ∑ t ∈ range T, (v (fpl v ℓ ε u t) ⬝ᵥ ℓ t - v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t) := by
  have h := be_the_leader (isFTRLRun_fpl v ℓ ε u) (Set.mem_univ a') T
  have hψ : v a' ⬝ᵥ (ε⁻¹ • u) - v (fpl v ℓ ε u 0) ⬝ᵥ (ε⁻¹ • u) ≤ D / ε := by
    rw [← sub_dotProduct, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hD _ _ u hu) (inv_nonneg.2 hε.le)
  rw [sum_sub_distrib] at h
  linarith

/-! ### The cube and its translates -/

-- The unit interval minus its translate by `c` has length at most `|c|`.
private theorem volume_Icc_diff_Icc_le (c : ℝ) :
    volume (Set.Icc (0 : ℝ) 1 \ Set.Icc c (1 + c)) ≤ ENNReal.ofReal |c| := by
  have hsub : Set.Icc (0 : ℝ) 1 \ Set.Icc c (1 + c) ⊆ Set.Ico 0 c ∪ Set.Ioc (1 + c) 1 := by
    rintro x ⟨⟨h0, h1⟩, hx⟩
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · exact Or.inl ⟨h0, hx⟩
    · exact Or.inr ⟨hx, h1⟩
  calc volume (Set.Icc (0 : ℝ) 1 \ Set.Icc c (1 + c))
      ≤ volume (Set.Ico 0 c ∪ Set.Ioc (1 + c) 1) := measure_mono hsub
    _ ≤ volume (Set.Ico 0 c) + volume (Set.Ioc (1 + c) 1) := measure_union_le _ _
    _ = ENNReal.ofReal c + ENNReal.ofReal (-c) := by
      rw [Real.volume_Ico, Real.volume_Ioc, sub_zero, show (1 : ℝ) - (1 + c) = -c by ring]
    _ = ENNReal.ofReal |c| := by
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc, ENNReal.ofReal_of_nonpos (neg_nonpos.2 hc), add_zero]
      · rw [abs_of_nonpos hc, ENNReal.ofReal_of_nonpos hc, zero_add]

-- The cube minus its translate by `c` has volume at most `∑ i, |c i|`.
private theorem volume_Icc_diff_preimage_le (c : I → ℝ) :
    volume (Set.Icc (0 : I → ℝ) 1 \ (fun w => w - c) ⁻¹' Set.Icc 0 1) ≤
      ENNReal.ofReal (∑ i, |c i|) := by
  classical
  set S : I → Set (I → ℝ) := fun i =>
    Set.univ.pi (Function.update (fun _ => Set.Icc (0 : ℝ) 1) i
      (Set.Icc 0 1 \ Set.Icc (c i) (1 + c i))) with hS
  have hsub : Set.Icc (0 : I → ℝ) 1 \ (fun w => w - c) ⁻¹' Set.Icc 0 1 ⊆ ⋃ i, S i := by
    rintro u ⟨hu, hnot⟩
    rw [Set.mem_iUnion]
    by_contra hcon
    push Not at hcon
    apply hnot
    have hu' : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := fun i => ⟨hu.1 i, hu.2 i⟩
    have key : ∀ i, c i ≤ u i ∧ u i ≤ 1 + c i := by
      intro i
      by_contra hi
      apply hcon i
      rw [hS, Set.mem_univ_pi]
      intro j
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact ⟨hu' j, hi⟩
      · rw [Function.update_of_ne hji]
        exact hu' j
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [Pi.zero_apply, Pi.sub_apply]
      linarith [(key i).1]
    · simp only [Pi.sub_apply, Pi.one_apply]
      linarith [(key i).2]
  calc volume (Set.Icc (0 : I → ℝ) 1 \ (fun w => w - c) ⁻¹' Set.Icc 0 1)
      ≤ volume (⋃ i, S i) := measure_mono hsub
    _ ≤ ∑ i, volume (S i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, ENNReal.ofReal |c i| := by
      refine sum_le_sum fun i _ => ?_
      rw [hS, volume_pi_pi, prod_eq_single i]
      · rw [Function.update_self]
        exact volume_Icc_diff_Icc_le (c i)
      · intro j _ hj
        rw [Function.update_of_ne hj, Real.volume_Icc]
        simp
      · intro hi
        exact absurd (mem_univ i) hi
    _ = ENNReal.ofReal (∑ i, |c i|) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _).symm

-- The cube has volume `1`.
private theorem volume_Icc_zero_one : volume (Set.Icc (0 : I → ℝ) 1) = 1 := by
  simp [Real.volume_Icc_pi]

-- If `g` takes values in `[m, m + R]`, then its integral over the cube exceeds the integral of
-- `g (· + c)` over the cube, which is its integral over the cube translated by `c`, by at most
-- `R ∑ i, |c i|`.
private theorem setIntegral_sub_setIntegral_add_le {g : (I → ℝ) → ℝ} (hg : Measurable g)
    {m R : ℝ} (hm : ∀ w, m ≤ g w) (hR : ∀ w, g w ≤ m + R) (c : I → ℝ) :
    (∫ u in Set.Icc (0 : I → ℝ) 1, g u) - ∫ u in Set.Icc (0 : I → ℝ) 1, g (u + c) ≤
      R * ∑ i, |c i| := by
  set C := Set.Icc (0 : I → ℝ) 1 with hCdef
  set C' := (fun w => w - c) ⁻¹' C with hC'def
  have hCm : MeasurableSet C := measurableSet_Icc
  have hC'm : MeasurableSet C' := hCm.preimage (measurable_id.sub_const c)
  have hC1 : volume C = 1 := volume_Icc_zero_one
  have hC'1 : volume C' = 1 := by
    have : (fun w : I → ℝ => w - c) = fun w => w + -c := funext fun w => sub_eq_add_neg w c
    rw [hC'def, this, measure_preimage_add_right]
    exact hC1
  have hR0 : 0 ≤ R := by linarith [hm 0, hR 0]
  -- `g - m` takes values in `[0, R]`, and so is integrable on every set of finite volume.
  set h : (I → ℝ) → ℝ := fun w => g w - m with hh
  have hh0 : ∀ w, 0 ≤ h w := fun w => sub_nonneg.2 (hm w)
  have hhR : ∀ w, h w ≤ R := fun w => by simp only [hh]; linarith [hR w]
  have hhint : ∀ s : Set (I → ℝ), volume s ≠ ⊤ → IntegrableOn h s := fun s hs =>
    Measure.integrableOn_of_bounded hs (hg.sub_const m).aestronglyMeasurable (M := R)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh0 w)]
        exact hhR w)
  have hfin : ∀ s ⊆ C, volume s ≠ ⊤ := fun s hs =>
    ne_top_of_le_ne_top (by rw [hC1]; exact ENNReal.one_ne_top) (measure_mono hs)
  have hC'fin : volume C' ≠ ⊤ := by rw [hC'1]; exact ENNReal.one_ne_top
  -- The integral of `g (· + c)` over the cube is the integral of `g` over its translate.
  have hshift : ∫ u in C, g (u + c) = ∫ w in C', g w := by
    rw [← integral_indicator hCm, ← integral_indicator hC'm,
      ← integral_sub_right_eq_self (fun u => C.indicator (fun u => g (u + c)) u) c]
    congr 1
    funext w
    simp only [Set.indicator, hC'def, Set.mem_preimage, sub_add_cancel]
  -- Over a set of volume `1`, the integral of `g` is that of `g - m` plus `m`.
  have hsplit : ∀ s : Set (I → ℝ), volume s = 1 → ∫ w in s, g w = (∫ w in s, h w) + m := by
    intro s hs
    have hsfin : volume s ≠ ⊤ := by rw [hs]; exact ENNReal.one_ne_top
    calc ∫ w in s, g w = ∫ w in s, (h w + m) := by simp only [hh, sub_add_cancel]
      _ = (∫ w in s, h w) + ∫ _ in s, m :=
        integral_add (hhint s hsfin) (integrableOn_const (μ := volume) hsfin)
      _ = (∫ w in s, h w) + m := by
        rw [setIntegral_const, measureReal_def, hs, ENNReal.toReal_one, one_smul]
  have hinter : ∫ w in C ∩ C', h w ≤ ∫ w in C', h w :=
    setIntegral_mono_set (hhint C' hC'fin) (ae_of_all _ hh0)
      (Filter.Eventually.of_forall fun w hw => hw.2)
  have hdiff : (∫ w in C ∩ C', h w) + ∫ w in C \ C', h w = ∫ w in C, h w :=
    integral_inter_add_sdiff hC'm (hhint C (hfin C le_rfl))
  have hbound : ∫ w in C \ C', h w ≤ volume.real (C \ C') * R := by
    calc ∫ w in C \ C', h w ≤ ∫ _ in C \ C', R :=
          setIntegral_mono_on (hhint _ (hfin _ Set.sdiff_subset))
            (integrableOn_const (μ := volume) (hfin _ Set.sdiff_subset)) (hCm.diff hC'm)
            fun w _ => hhR w
      _ = volume.real (C \ C') * R := by rw [setIntegral_const, smul_eq_mul]
  have hvol : volume.real (C \ C') ≤ ∑ i, |c i| := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (sum_nonneg fun i _ => abs_nonneg _)
      (volume_Icc_diff_preimage_le c)
  rw [hshift, hsplit C hC1, hsplit C' hC'1]
  calc (∫ w in C, h w) + m - ((∫ w in C', h w) + m) ≤ volume.real (C \ C') * R := by linarith
    _ ≤ (∑ i, |c i|) * R := mul_le_mul_of_nonneg_right hvol hR0
    _ = R * ∑ i, |c i| := mul_comm _ _

/-! ### Regret of follow the perturbed leader -/

-- In each round, the expected cost of follow the perturbed leader exceeds that of the leader one
-- round ahead by at most `ε R A`.
private theorem setIntegral_cost_fpl_sub_le (v : α → I → ℝ) (ℓ : ℕ → I → ℝ) {ε R A : ℝ}
    (hε : 0 < ε) (t : ℕ) (hR : ∀ a b, (v a - v b) ⬝ᵥ ℓ t ≤ R) (hA : ∑ i, |ℓ t i| ≤ A) :
    (∫ u in Set.Icc (0 : I → ℝ) 1, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t) -
        ∫ u in Set.Icc (0 : I → ℝ) 1, v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t ≤ ε * R * A := by
  set f : α → ℝ := fun a => v a ⬝ᵥ ℓ t with hf
  set L : I → ℝ := ∑ s ∈ range t, ℓ s with hL
  set g : (I → ℝ) → ℝ := fun w => f (leader v (L + ε⁻¹ • w)) with hg
  obtain ⟨a₀, -, ha₀⟩ := univ.exists_min_image f univ_nonempty
  have hgm : Measurable g :=
    (measurable_comp_leader v f).comp (measurable_const.add (measurable_id.const_smul ε⁻¹))
  have hm : ∀ w, f a₀ ≤ g w := fun w => ha₀ _ (mem_univ _)
  have hgR : ∀ w, g w ≤ f a₀ + R := fun w => by
    have := hR (leader v (L + ε⁻¹ • w)) a₀
    rw [sub_dotProduct] at this
    simp only [hg, hf]
    linarith
  have hR0 : 0 ≤ R := by
    have := hR a₀ a₀
    rwa [sub_self, zero_dotProduct] at this
  have h2 : ∀ u, v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t = g (u + ε • ℓ t) := by
    intro u
    simp only [hg, hf, hL, fpl, sum_range_succ]
    congr 3
    rw [smul_add, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    abel
  simp only [h2]
  calc (∫ u in Set.Icc (0 : I → ℝ) 1, g u) - ∫ u in Set.Icc (0 : I → ℝ) 1, g (u + ε • ℓ t)
      ≤ R * ∑ i, |(ε • ℓ t) i| := setIntegral_sub_setIntegral_add_le hgm hm hgR (ε • ℓ t)
    _ = R * (ε * ∑ i, |ℓ t i|) := by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε, mul_sum]
    _ ≤ R * (ε * A) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hε.le) hR0
    _ = ε * R * A := by ring

-- The expected-cost bound for a positive parameter.
private theorem setIntegral_cost_fpl_le_of_pos (v : α → I → ℝ) (ℓ : ℕ → I → ℝ) {D R A ε : ℝ}
    {T : ℕ} (hε : 0 < ε) (hD : ∀ a b, ∀ u ∈ Set.Icc (0 : I → ℝ) 1, (v a - v b) ⬝ᵥ u ≤ D)
    (hR : ∀ a b, ∀ t < T, (v a - v b) ⬝ᵥ ℓ t ≤ R) (hA : ∀ t < T, ∑ i, |ℓ t i| ≤ A) (a' : α) :
    ∫ u in Set.Icc (0 : I → ℝ) 1, ∑ t ∈ range T, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t ≤
      ∑ t ∈ range T, v a' ⬝ᵥ ℓ t + D / ε + ε * R * A * T := by
  set C := Set.Icc (0 : I → ℝ) 1 with hCdef
  have hCm : MeasurableSet C := measurableSet_Icc
  have hC1 : volume C = 1 := volume_Icc_zero_one
  have hCfin : volume C ≠ ⊤ := by rw [hC1]; exact ENNReal.one_ne_top
  have hint : ∀ t, IntegrableOn (fun u => v (fpl v ℓ ε u t) ⬝ᵥ ℓ t) C := fun t =>
    integrableOn_comp_leader v (fun a => v a ⬝ᵥ ℓ t) _ ε hCfin
  have hint' : ∀ t, IntegrableOn (fun u => v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t) C := fun t =>
    integrableOn_comp_leader v (fun a => v a ⬝ᵥ ℓ t) _ ε hCfin
  have hintd : IntegrableOn (fun u => ∑ t ∈ range T,
      (v (fpl v ℓ ε u t) ⬝ᵥ ℓ t - v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t)) C :=
    integrable_finsetSum _ fun t _ => (hint t).sub (hint' t)
  have hstab : ∀ t ∈ range T, (∫ u in C, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t) -
      ∫ u in C, v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t ≤ ε * R * A := fun t ht =>
    setIntegral_cost_fpl_sub_le v ℓ hε t (fun a b => hR a b t (mem_range.1 ht))
      (hA t (mem_range.1 ht))
  have hsum := sum_le_sum hstab
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hRHS : ∫ u in C, ((∑ t ∈ range T, v a' ⬝ᵥ ℓ t + D / ε) + ∑ t ∈ range T,
      (v (fpl v ℓ ε u t) ⬝ᵥ ℓ t - v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t)) =
      (∑ t ∈ range T, v a' ⬝ᵥ ℓ t + D / ε) + ∑ t ∈ range T,
        ((∫ u in C, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t) - ∫ u in C, v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t) := by
    rw [integral_add (integrableOn_const (μ := volume) hCfin) hintd, setIntegral_const,
      measureReal_def, hC1, ENNReal.toReal_one, one_smul]
    congr 1
    rw [integral_finsetSum
      (f := fun t u => v (fpl v ℓ ε u t) ⬝ᵥ ℓ t - v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t) _
      fun t _ => (hint t).sub (hint' t)]
    exact sum_congr rfl fun t _ => integral_sub (hint t) (hint' t)
  calc ∫ u in C, ∑ t ∈ range T, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t
      ≤ ∫ u in C, ((∑ t ∈ range T, v a' ⬝ᵥ ℓ t + D / ε) + ∑ t ∈ range T,
          (v (fpl v ℓ ε u t) ⬝ᵥ ℓ t - v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t)) :=
        setIntegral_mono_on (integrable_finsetSum _ fun t _ => hint t)
          ((integrableOn_const (μ := volume) hCfin).add hintd) hCm
          fun u hu => sum_cost_fpl_le v ℓ hε hD a' hu T
    _ = (∑ t ∈ range T, v a' ⬝ᵥ ℓ t + D / ε) + ∑ t ∈ range T,
        ((∫ u in C, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t) - ∫ u in C, v (fpl v ℓ ε u (t + 1)) ⬝ᵥ ℓ t) := hRHS
    _ ≤ (∑ t ∈ range T, v a' ⬝ᵥ ℓ t + D / ε) + T * (ε * R * A) := by linarith
    _ = ∑ t ∈ range T, v a' ⬝ᵥ ℓ t + D / ε + ε * R * A * T := by ring

-- When every decision costs the same in every round, the expected cost is that of any decision.
private theorem setIntegral_cost_fpl_eq_of_eq (v : α → I → ℝ) (ℓ : ℕ → I → ℝ) (ε : ℝ) {T : ℕ}
    (h : ∀ t < T, ∀ a b, v a ⬝ᵥ ℓ t = v b ⬝ᵥ ℓ t) (a' : α) :
    ∫ u in Set.Icc (0 : I → ℝ) 1, ∑ t ∈ range T, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t =
      ∑ t ∈ range T, v a' ⬝ᵥ ℓ t := by
  have hconst : ∀ u, ∑ t ∈ range T, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t = ∑ t ∈ range T, v a' ⬝ᵥ ℓ t :=
    fun u => sum_congr rfl fun t ht => h t (mem_range.1 ht) _ _
  simp only [hconst]
  rw [setIntegral_const, measureReal_def, volume_Icc_zero_one, ENNReal.toReal_one, one_smul]

-- `D / √(D / X) + √(D / X) X = 2 √(D X)` for positive `D` and `X`.
private theorem div_sqrt_add_sqrt_mul {D X : ℝ} (hD : 0 < D) (hX : 0 < X) :
    D / √(D / X) + √(D / X) * X = 2 * √(D * X) := by
  rw [Real.sqrt_div' D hX.le, Real.sqrt_mul hD.le]
  have hs : 0 < √D := Real.sqrt_pos.2 hD
  have hq : 0 < √X := Real.sqrt_pos.2 hX
  have hDs : √D * √D = D := Real.mul_self_sqrt hD.le
  have hXq : √X * √X = X := Real.mul_self_sqrt hX.le
  field_simp
  nlinarith [hDs, hXq]

-- The expected-cost bound at the parameter `√(D / (R A T))`.
private theorem setIntegral_cost_fpl_le_two_sqrt (v : α → I → ℝ) (ℓ : ℕ → I → ℝ) {D R A : ℝ}
    {T : ℕ} (hD : ∀ a b, ∀ u ∈ Set.Icc (0 : I → ℝ) 1, (v a - v b) ⬝ᵥ u ≤ D)
    (hR : ∀ a b, ∀ t < T, (v a - v b) ⬝ᵥ ℓ t ≤ R) (hA : ∀ t < T, ∑ i, |ℓ t i| ≤ A) (a' : α) :
    ∫ u in Set.Icc (0 : I → ℝ) 1, ∑ t ∈ range T, v (fpl v ℓ (√(D / (R * A * T))) u t) ⬝ᵥ ℓ t ≤
      ∑ t ∈ range T, v a' ⬝ᵥ ℓ t + 2 * √(D * R * A * T) := by
  classical
  have hroot : 0 ≤ 2 * √(D * R * A * T) := by positivity
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp
  have hD0 : 0 ≤ D := by
    have := hD a' a' 0 ⟨le_rfl, zero_le_one⟩
    rwa [sub_self, zero_dotProduct] at this
  have hR0 : 0 ≤ R := by
    have := hR a' a' 0 hT
    rwa [sub_self, zero_dotProduct] at this
  have hA0 : 0 ≤ A := (sum_nonneg fun i _ => abs_nonneg _).trans (hA 0 hT)
  by_cases hpos : 0 < D ∧ 0 < R ∧ 0 < A
  · obtain ⟨hDp, hRp, hAp⟩ := hpos
    have hTp : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have hX : 0 < R * A * T := by positivity
    have hε : 0 < √(D / (R * A * T)) := Real.sqrt_pos.2 (div_pos hDp hX)
    have h := setIntegral_cost_fpl_le_of_pos v ℓ hε hD hR hA a'
    have key := div_sqrt_add_sqrt_mul hDp hX
    have e1 : √(D / (R * A * T)) * R * A * T = √(D / (R * A * T)) * (R * A * T) := by ring
    have e2 : D * R * A * T = D * (R * A * T) := by ring
    rw [e1] at h
    rw [e2]
    linarith
  · -- Some of `D`, `R` and `A` is `0`, so every decision costs the same in every round.
    have heq : ∀ t < T, ∀ a b, v a ⬝ᵥ ℓ t = v b ⬝ᵥ ℓ t := by
      intro t ht a b
      rcases not_and_or.1 hpos with hD' | hRA
      · have hD00 : D = 0 := le_antisymm (not_lt.1 hD') hD0
        have hv : v a = v b := by
          funext i
          have hsingle : Pi.single i (1 : ℝ) ∈ Set.Icc (0 : I → ℝ) 1 := by
            refine ⟨fun j => ?_, fun j => ?_⟩ <;> by_cases hj : j = i <;> simp [hj]
          have h1 := hD a b _ hsingle
          have h2 := hD b a _ hsingle
          rw [dotProduct_single, mul_one, hD00, Pi.sub_apply] at h1 h2
          linarith
        rw [hv]
      · rcases not_and_or.1 hRA with hR' | hA'
        · have hR00 : R = 0 := le_antisymm (not_lt.1 hR') hR0
          have h1 := hR a b t ht
          have h2 := hR b a t ht
          rw [sub_dotProduct, hR00] at h1 h2
          linarith
        · have hA00 : A = 0 := le_antisymm (not_lt.1 hA') hA0
          have hzero : ℓ t = 0 := by
            funext i
            have hle : |ℓ t i| ≤ ∑ j, |ℓ t j| :=
              single_le_sum (fun j _ => abs_nonneg (ℓ t j)) (mem_univ i)
            have := hA t ht
            rw [hA00] at this
            exact abs_eq_zero.1 (le_antisymm (hle.trans this) (abs_nonneg _))
          rw [hzero, dotProduct_zero, dotProduct_zero]
    rw [setIntegral_cost_fpl_eq_of_eq v ℓ _ heq a']
    linarith

/-- **Follow the perturbed leader with a uniform cube perturbation has regret
$2\sqrt{DRAT}$.** Let a nonempty finite set of decisions, with a fixed linear order, be
represented by vectors $v_a \in \mathbb{R}^I$, for a finite set $I$, and let cost vectors
$\ell_0, \ell_1, \ldots \in \mathbb{R}^I$ be given, so that decision $a$ costs
$\langle v_a, \ell_t \rangle$ in round $t$, where $\langle x, y \rangle = \sum_{i \in I} x_i y_i$.
For $\varepsilon \in \mathbb{R}$ and $u \in \mathbb{R}^I$, let $a_t(u)$ be the least decision, in
the fixed order, minimizing $\langle v_a, \sum_{s<t} \ell_s + u / \varepsilon \rangle$, with
$u / \varepsilon$ read as $0$ when $\varepsilon = 0$: follow the perturbed leader with parameter
$\varepsilon$ draws $u$ uniformly from the cube $[0, 1]^I$ and plays $a_t(u)$ in round $t$. For a
number of rounds $T \in \mathbb{N}$, its expected cost
$\mathbb{E}[\sum_{t<T} \langle v_{a_t(u)}, \ell_t \rangle]$ is the integral of
$\sum_{t<T} \langle v_{a_t(u)}, \ell_t \rangle$ over the cube against Lebesgue measure, which
gives the cube volume $1$. Let $D, R, A \in \mathbb{R}$ satisfy
$\langle v_a - v_b, u \rangle \le D$ for all decisions $a, b$ and all $u \in [0, 1]^I$, and
$\langle v_a - v_b, \ell_t \rangle \le R$ and $\sum_{i \in I} \lvert \ell_t(i) \rvert \le A$ for
all decisions $a, b$ and all $t < T$. Then for every decision $a^*$ and every $\varepsilon > 0$,

$$
\mathbb{E}\Big[\sum_{t<T} \langle v_{a_t(u)}, \ell_t \rangle\Big] \le
  \sum_{t<T} \langle v_{a^*}, \ell_t \rangle + \frac{D}{\varepsilon} + \varepsilon R A T,
$$

and for $\varepsilon = \sqrt{D / (RAT)}$, with $D / (RAT)$ read as $0$ when $RAT = 0$, the
expected cost is at most $\sum_{t<T} \langle v_{a^*}, \ell_t \rangle + 2\sqrt{DRAT}$. Finally,
take the decisions as $N$ experts, $N$ being their number, with the coordinates indexed by the
experts and expert $a$ represented by the basis vector $e_a \in \mathbb{R}^N$. For all loss
vectors $\lambda_0, \lambda_1, \ldots \in \mathbb{R}^N$ with $\lambda_t \in [0, 1]^N$ for $t < T$,
expert $a$ losing $\lambda_t(a)$ in round $t$, follow the perturbed leader with these vectors and
$\varepsilon = \sqrt{1 / (NT)}$, read as $0$ when $T = 0$, has expected loss over the rounds
$t < T$ at most $\sum_{t<T} \lambda_t(a^*) + 2\sqrt{NT}$, for every expert $a^*$.

Source: derived here, for A. Kalai and S. Vempala, *Efficient Algorithms for Online Decision
Problems*, in the version of the 16th Conference on Computational Learning Theory (COLT 2003), as
posted by S. Vempala (the version read; the journal version, Journal of Computer and System
Sciences 71 (2005), 291–307, not read): Theorem 1 and the choice of $\varepsilon$ after it (§2.2,
p. 6), with the parameters of §2.1 (p. 5) and the experts problem of §3.1 (p. 9), which are
stated there for nonnegative state vectors, a possibly infinite set of decisions with costs in
$[0, R]$ and $L_1$ diameter $D$, and a perturbation drawn afresh in each period, uniformly from a
cube of side $1/\varepsilon$, the posting taking $D = 1$ and $A = N$ for $N$ experts. -/
theorem setIntegral_cost_fpl_le (v : α → I → ℝ) (ℓ : ℕ → I → ℝ) {D R A : ℝ} {T : ℕ}
    (hD : ∀ a b, ∀ u ∈ Set.Icc (0 : I → ℝ) 1, (v a - v b) ⬝ᵥ u ≤ D)
    (hR : ∀ a b, ∀ t < T, (v a - v b) ⬝ᵥ ℓ t ≤ R) (hA : ∀ t < T, ∑ i, |ℓ t i| ≤ A) (a' : α) :
    (∀ ε, 0 < ε → ∫ u in Set.Icc (0 : I → ℝ) 1, ∑ t ∈ range T, v (fpl v ℓ ε u t) ⬝ᵥ ℓ t ≤
      ∑ t ∈ range T, v a' ⬝ᵥ ℓ t + D / ε + ε * R * A * T) ∧
    ∫ u in Set.Icc (0 : I → ℝ) 1, ∑ t ∈ range T, v (fpl v ℓ (√(D / (R * A * T))) u t) ⬝ᵥ ℓ t ≤
      ∑ t ∈ range T, v a' ⬝ᵥ ℓ t + 2 * √(D * R * A * T) ∧
    ∀ L : ℕ → α → ℝ, (∀ t < T, ∀ b, L t b ∈ Set.Icc 0 1) →
      ∫ u in Set.Icc (0 : α → ℝ) 1, ∑ t ∈ range T,
          L t (fpl (fun b => Pi.single b 1) L (√(1 / (Fintype.card α * T))) u t) ≤
        ∑ t ∈ range T, L t a' + 2 * √(Fintype.card α * T) := by
  refine ⟨fun ε hε => setIntegral_cost_fpl_le_of_pos v ℓ hε hD hR hA a',
    setIntegral_cost_fpl_le_two_sqrt v ℓ hD hR hA a', fun L hL => ?_⟩
  classical
  have hDe : ∀ a b : α, ∀ u ∈ Set.Icc (0 : α → ℝ) 1,
      (Pi.single a (1 : ℝ) - Pi.single b 1) ⬝ᵥ u ≤ 1 := by
    intro a b u hu
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
    have h1 : 0 ≤ u b := hu.1 b
    have h2 : u a ≤ 1 := hu.2 a
    linarith
  have hRe : ∀ a b : α, ∀ t < T, (Pi.single a (1 : ℝ) - Pi.single b 1) ⬝ᵥ L t ≤ 1 := by
    intro a b t ht
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
    linarith [(hL t ht a).2, (hL t ht b).1]
  have hAe : ∀ t < T, ∑ b, |L t b| ≤ Fintype.card α := by
    intro t ht
    calc ∑ b, |L t b| ≤ ∑ _b : α, (1 : ℝ) := sum_le_sum fun b _ => by
          rw [abs_of_nonneg (hL t ht b).1]
          exact (hL t ht b).2
      _ = Fintype.card α := by simp
  have h := setIntegral_cost_fpl_le_two_sqrt (fun b => Pi.single b (1 : ℝ)) L hDe hRe hAe a'
  simp only [single_dotProduct, one_mul] at h
  exact h

end Cslib.MachineLearning.FollowThePerturbedLeader
