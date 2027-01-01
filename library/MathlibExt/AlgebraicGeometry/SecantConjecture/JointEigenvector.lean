/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SecantConjecture.CalogeroMoser
public import MathlibExt.AlgebraicGeometry.SecantConjecture.DerivativeAction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import MathlibExt.Algebra.Polynomial.FoldedWronskian
import MathlibExt.AlgebraicGeometry.SecantConjecture.CalogeroMoserPair
import MathlibExt.AlgebraicGeometry.SecantConjecture.SimpleRoots

/-!
# The joint eigenvector of a tuple of polynomials

Let `f` be a tuple of `p > 0` complex polynomials with nonzero Wronskian. For a suitable numbering
of its roots, the Wronskian is `c ∏ j, (X + z j)` with `j` in `Fin n`, and there is a nonzero
function `φ` on the symmetric group of `Fin n` such that, for every `a : Fin q → ℂ`, every tuple
`g` with `∏ j, (1 - a j ∂) (g i) = f i` and every permutation `w`,
`c * ∑ σ, colouringWeight z a σ * φ (σ * w) = (Wr g)(0) * φ w` (`exists_isJointEigenvector`). The
roots of the Wronskian may have multiplicities.
-/

noncomputable section

open Polynomial Matrix Filter Topology

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-- Coefficientwise convergence of a sequence of polynomials. -/
def CoeffTendsto (F : ℕ → ℂ[X]) (G : ℂ[X]) : Prop :=
  ∀ k, Tendsto (fun m => (F m).coeff k) atTop (𝓝 (G.coeff k))

lemma CoeffTendsto.const (G : ℂ[X]) : CoeffTendsto (fun _ => G) G := fun _ => tendsto_const_nhds

lemma CoeffTendsto.add {F F' : ℕ → ℂ[X]} {G G' : ℂ[X]} (h : CoeffTendsto F G)
    (h' : CoeffTendsto F' G') : CoeffTendsto (fun m => F m + F' m) (G + G') := fun k => by
  simp only [coeff_add]; exact (h k).add (h' k)

lemma CoeffTendsto.mul {F F' : ℕ → ℂ[X]} {G G' : ℂ[X]} (h : CoeffTendsto F G)
    (h' : CoeffTendsto F' G') : CoeffTendsto (fun m => F m * F' m) (G * G') := fun k => by
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun x _ => (h _).mul (h' _)

lemma CoeffTendsto.sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℂ[X]} {G : ι → ℂ[X]}
    (h : ∀ i ∈ s, CoeffTendsto (F i) (G i)) :
    CoeffTendsto (fun m => ∑ i ∈ s, F i m) (∑ i ∈ s, G i) := fun k => by
  simp only [finsetSum_coeff]
  exact tendsto_finsetSum _ fun i hi => h i hi k

lemma CoeffTendsto.prod {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℂ[X]} {G : ι → ℂ[X]}
    (h : ∀ i ∈ s, CoeffTendsto (F i) (G i)) :
    CoeffTendsto (fun m => ∏ i ∈ s, F i m) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffTendsto.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma CoeffTendsto.derivative {F : ℕ → ℂ[X]} {G : ℂ[X]} (h : CoeffTendsto F G) :
    CoeffTendsto (fun m => derivative (F m)) (derivative G) := fun k => by
  simp only [coeff_derivative]; exact (h _).mul_const _

lemma CoeffTendsto.iterate {F : ℕ → ℂ[X]} {G : ℂ[X]} (h : CoeffTendsto F G) (c : ℕ) :
    CoeffTendsto (fun m => Polynomial.derivative^[c] (F m)) (Polynomial.derivative^[c] G) := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.derivative

lemma CoeffTendsto.C {F : ℕ → ℂ} {G : ℂ} (h : Tendsto F atTop (𝓝 G)) :
    CoeffTendsto (fun m => Polynomial.C (F m)) (Polynomial.C G) := fun k => by
  simp only [coeff_C]
  split_ifs
  · exact h
  · exact tendsto_const_nhds

lemma CoeffTendsto.unique {F : ℕ → ℂ[X]} {G G' : ℂ[X]} (h : CoeffTendsto F G)
    (h' : CoeffTendsto F G') : G = G' := by
  ext k; exact tendsto_nhds_unique (h k) (h' k)

lemma CoeffTendsto.wronskian {F : ℕ → Fin p → ℂ[X]} {G : Fin p → ℂ[X]}
    (h : ∀ a, CoeffTendsto (fun m => F m a) (G a)) : CoeffTendsto (fun m => Wr (F m)) (Wr G) := by
  simp only [wronskian_eq_det, Matrix.det_apply', of_apply]
  exact CoeffTendsto.sum _ fun σ _ => (CoeffTendsto.const _).mul (CoeffTendsto.prod _ fun i _ =>
    (h _).iterate _)

/-- The polynomial `q(∂) f` is the sum of the `q.coeff k` times the `k`-th derivatives of `f`. -/
public lemma derivAct_eq_sum (q f : ℂ[X]) :
    derivAct q f = ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * derivative^[k] f := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
  rw [derivAct, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_C, mul_apply_eq_comp, Module.algebraMap_end_apply,
    pow_apply_eq_iterate, smul_eq_C_mul]

lemma CoeffTendsto.derivAct (q : ℂ[X]) {F : ℕ → ℂ[X]} {G : ℂ[X]} (h : CoeffTendsto F G) :
    CoeffTendsto (fun m => SecantConjecture.derivAct q (F m)) (SecantConjecture.derivAct q G) := by
  simp only [derivAct_eq_sum]
  exact CoeffTendsto.sum _ fun k _ => (CoeffTendsto.const _).mul (h.iterate k)

/-- The equation of the module docstring for `f`, `z` and `φ`, for all `a`, `g` and `w`. -/
@[expose] public def IsJointEigenvector (f : Fin p → ℂ[X]) (n : ℕ) (z : Fin n → ℂ)
    (φ : Equiv.Perm (Fin n) → ℂ) : Prop :=
  ∀ (q : ℕ) (a : Fin q → ℂ) (g : Fin p → ℂ[X]),
    (∀ i, derivAct (oneSubProd (List.ofFn a)) (g i) = f i) →
    ∀ w, (Wr f).leadingCoeff * ∑ σ, colouringWeight z a σ * φ (σ * w) = (Wr g).eval 0 * φ w

lemma leadingCoeff_prod_X_add_C (c : ℂ) (z : Fin n → ℂ) :
    (C c * ∏ j, (X + C (z j))).leadingCoeff = c := by
  rw [leadingCoeff_mul, leadingCoeff_C,
    (monic_prod_of_monic _ _ fun j _ => monic_X_add_C _).leadingCoeff, mul_one]

lemma exists_isJointEigenvector_of_injective (hp : 0 < p) (f : Fin p → ℂ[X]) (z : Fin n → ℂ)
    (hz : Function.Injective z) (c : ℂ) (hc : c ≠ 0) (hW : Wr f = C c * ∏ j, (X + C (z j))) :
    ∃ φ : Equiv.Perm (Fin n) → ℂ, φ ≠ 0 ∧ IsJointEigenvector f n z φ := by
  obtain ⟨κ, hκ⟩ := exists_calogeroMoserPair hp f z hz c hc hW
  obtain ⟨φ, hφ, h⟩ := exists_calogeroMoser_eigenvector z κ hz hκ.nil
  refine ⟨φ, hφ, fun q a g hg w => ?_⟩
  rw [h q a w, hκ.wronskian_inverse hp hc a g hg, hW, leadingCoeff_prod_X_add_C, mul_assoc]

/-- A complex polynomial of degree `n` is its leading coefficient times `n` factors `X + z j`. -/
public lemma exists_eq_prod_X_add_C (W : ℂ[X]) {n : ℕ} (hn : W.natDegree = n) :
    ∃ z : Fin n → ℂ, W = C W.leadingCoeff * ∏ j, (X + C (z j)) := by
  have h1 := IsAlgClosed.splits W
  have hcard : W.roots.card = W.natDegree := h1.natDegree_eq_card_roots.symm
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = W.roots := Quot.exists_rep _
  have hlen : l.length = n := by rw [← hn, ← hcard, ← hl, Multiset.coe_card]
  subst hlen
  refine ⟨fun j => -l[j], ?_⟩
  conv_lhs => rw [h1.eq_prod_roots, ← hl]
  congr 1
  rw [Multiset.map_coe, Multiset.prod_coe]
  have := Fin.prod_univ_fun_getElem l (fun a : ℂ => (X : ℂ[X]) - C a)
  rw [← this]
  exact Finset.prod_congr rfl fun j _ => by simp [sub_eq_add_neg]

lemma injective_of_separable {W : ℂ[X]} (hW : W.Separable) {c : ℂ} {z : Fin n → ℂ}
    (h : W = C c * ∏ j, (X + C (z j))) : Function.Injective z := by
  rw [h] at hW
  have h1 : Function.Injective fun j => -z j :=
    Separable.injective_of_prod_X_sub_C (by simpa using hW.of_mul_right)
  exact fun i j hij => h1 (congrArg Neg.neg hij)

/-- Scalar multiples of joint eigenvectors are joint eigenvectors. -/
public lemma IsJointEigenvector.smul {f : Fin p → ℂ[X]} {z : Fin n → ℂ}
    {φ : Equiv.Perm (Fin n) → ℂ} (h : IsJointEigenvector f n z φ) (t : ℂ) :
    IsJointEigenvector f n z (t • φ) := by
  intro q a g hg w
  have h1 := h q a g hg w
  simp only [Pi.smul_apply, smul_eq_mul]
  have : ∑ σ, colouringWeight z a σ * (t * φ (σ * w)) =
      t * ∑ σ, colouringWeight z a σ * φ (σ * w) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; linear_combination t * h1

lemma tendsto_colouringWeight {q : ℕ} (a : Fin q → ℂ) (σ : Equiv.Perm (Fin n)) {Z : ℕ → Fin n → ℂ}
    {z : Fin n → ℂ} (h : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun m => colouringWeight (Z m) a σ) atTop (𝓝 (colouringWeight z a σ)) := by
  unfold colouringWeight
  refine tendsto_finsetSum _ fun g _ => tendsto_finsetProd _ fun l _ => ?_
  cases g l with
  | none => exact (tendsto_pi_nhds.mp h) l
  | some j => exact tendsto_const_nhds

/-- An inverse of `∏ j, (1 - a j X)` modulo `X ^ (K + 1)` inverts its action in degrees `≤ K`. -/
public lemma derivAct_oneSubProd_inverse {q : ℕ} (a : Fin q → ℂ) {t : List ℂ} {v : ℂ[X]} {K : ℕ}
    (h : oneSubProd t * oneSubProd (List.ofFn a) + v * X ^ (K + 1) = 1) {f : ℂ[X]}
    (hf : f.natDegree ≤ K) : derivAct (oneSubProd t * oneSubProd (List.ofFn a)) f = f := by
  have h2 : oneSubProd t * oneSubProd (List.ofFn a) = 1 - v * X ^ (K + 1) := by rw [← h]; ring
  rw [h2, derivAct_sub, derivAct_one, derivAct_mul, derivAct_X_pow,
    iterate_derivative_eq_zero (by omega)]
  simp [derivAct]

/-- The action of `q` does not raise the degree. -/
public lemma natDegree_derivAct_le (q f : ℂ[X]) : (derivAct q f).natDegree ≤ f.natDegree := by
  rw [derivAct_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  exact (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _))

lemma exists_isJointEigenvector_of_strictMono (hp : 0 < p) {e : Fin p → ℕ} (he : StrictMono e)
    (f : Fin p → ℂ[X]) (hdeg : ∀ a, (f a).natDegree ≤ e a) (hlc : ∀ a, (f a).coeff (e a) ≠ 0) :
    ∃ (z : Fin (Wr f).natDegree → ℂ) (φ : Equiv.Perm (Fin (Wr f).natDegree) → ℂ),
      Wr f = C (Wr f).leadingCoeff * ∏ j, (X + C (z j)) ∧ φ ≠ 0 ∧ IsJointEigenvector f _ z φ := by
  have hd := fun m : ℕ => exists_near_separable e he f hdeg hlc (1 / ((m : ℝ) + 1))
      (by positivity)
  choose F hF1 hF2 hF3 hF4 using hd
  have hTC : ∀ a, CoeffTendsto (fun m => F m a) (f a) := by
    intro a k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => (hF3 m a k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hTW := CoeffTendsto.wronskian hTC
  have hW0 : Wr f ≠ 0 := wronskian_ne_zero_of_coeff he.injective hdeg hlc
  -- the degree and the leading coefficient are constant
  obtain ⟨N, hN⟩ := exists_add_sum_eq_sum e he.injective
  obtain ⟨h1, h2⟩ := wronskian_coeff_top f e hdeg N hN
  have h3 := fun m => wronskian_coeff_top (F m) e (hF1 m) N hN
  have hc0 : (Wr f).coeff N ≠ 0 := by
    rw [h2, det_descFactorial]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => hlc a)
      (vandermonde_natCast_ne_zero he.injective)
  have hdegf : (Wr f).natDegree = N := le_antisymm h1 (le_natDegree_of_ne_zero hc0)
  have hcm : ∀ m, (Wr (F m)).coeff N = (Wr f).coeff N := by
    intro m; rw [(h3 m).2, h2]; simp only [hF2]
  have hdegF : ∀ m, (Wr (F m)).natDegree = N := fun m =>
    le_antisymm (h3 m).1 (le_natDegree_of_ne_zero (by rw [hcm]; exact hc0))
  set c := (Wr f).coeff N with hc
  have hlcf : (Wr f).leadingCoeff = c := by rw [leadingCoeff, hdegf]
  have hlcF : ∀ m, (Wr (F m)).leadingCoeff = c := fun m => by rw [leadingCoeff, hdegF, hcm]
  rw [hdegf, hlcf]
  have hz := fun m => exists_eq_prod_X_add_C (Wr (F m)) (hdegF m)
  choose Z hZ using hz
  simp only [hlcF] at hZ
  have hφ := fun m => exists_isJointEigenvector_of_injective hp (F m) (Z m)
      (injective_of_separable (hF4 m) (hZ m)) c hc0 (hZ m)
  choose Φ hΦ0 hΦ using hφ
  -- a uniform bound for the roots
  have hbd : ∀ k, ∃ B : NNReal, ∀ m, ‖(Wr (F m)).coeff k‖₊ ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ (hTW k)).exists_norm_le
    exact ⟨B.toNNReal, fun m => by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hB _ ⟨m, rfl⟩).trans (Real.le_coe_toNNReal _)⟩
  choose B hB using hbd
  set R : NNReal := (∑ k ∈ Finset.range N, B k) / ‖c‖₊ + 1 with hR
  have hZR : ∀ m j, ‖Z m j‖ ≤ R := by
    intro m j
    have hroot : (Wr (F m)).IsRoot (-Z m j) := by
      rw [IsRoot, hZ m, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp),
        mul_zero]
    have hne : Wr (F m) ≠ 0 := by
      intro h0; have := hcm m; rw [h0, coeff_zero] at this; exact hc0 this.symm
    have h4 := hroot.norm_lt_cauchyBound hne
    rw [nnNorm_neg] at h4
    have h5 : cauchyBound (Wr (F m)) ≤ R := by
      rw [cauchyBound, hdegF, hlcF, hR]
      gcongr
      refine Finset.sup_le fun k hk => (hB k m).trans ?_
      exact Finset.single_le_sum (f := B) (fun _ _ => zero_le) hk
    rw [← coe_nnNorm, NNReal.coe_le_coe]
    exact (h4.trans_le h5).le
  -- normalised eigenvectors
  set Φ' : ℕ → Equiv.Perm (Fin N) → ℂ := fun m => ((‖Φ m‖⁻¹ : ℝ) : ℂ) • Φ m with hΦ'
  have hΦ'1 : ∀ m, ‖Φ' m‖ = 1 := by
    intro m
    have : ‖Φ m‖ ≠ 0 := norm_ne_zero_iff.mpr (hΦ0 m)
    rw [hΦ', norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ this]
  have hK : IsCompact (Metric.closedBall (0 : Fin N → ℂ) R ×ˢ
      Metric.sphere (0 : Equiv.Perm (Fin N) → ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨⟨z, φ⟩, hzφ, s, hs, hlim⟩ := hK.tendsto_subseq (x := fun m => (Z m, Φ' m)) (fun m => by
    refine Set.mem_prod.mpr ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg R.2).mpr (hZR m)
    · rw [mem_sphere_zero_iff_norm]; exact hΦ'1 m)
  have hlz : Tendsto (fun m => Z (s m)) atTop (𝓝 z) :=
    (continuous_fst.tendsto _).comp hlim
  have hlφ : Tendsto (fun m => Φ' (s m)) atTop (𝓝 φ) :=
    (continuous_snd.tendsto _).comp hlim
  refine ⟨z, φ, ?_, ?_, ?_⟩
  · have e1 : CoeffTendsto (fun m => Wr (F (s m))) (Wr f) := fun k => (hTW k).comp hs.tendsto_atTop
    have e2 : CoeffTendsto (fun m => Wr (F (s m))) (C c * ∏ j, (X + C (z j))) := by
      have : (fun m => Wr (F (s m))) = fun m => C c * ∏ j, (X + C (Z (s m) j)) := by
        ext1 m; exact hZ (s m)
      rw [this]
      exact (CoeffTendsto.const _).mul (CoeffTendsto.prod _ fun j _ =>
        (CoeffTendsto.const _).add (CoeffTendsto.C (tendsto_pi_nhds.mp hlz j)))
    exact e1.unique e2
  · intro h0
    have := (Set.mem_prod.mp hzφ).2
    rw [mem_sphere_zero_iff_norm] at this
    simp only at this
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · intro q a g hg w
    obtain ⟨t, v, htv⟩ := exists_oneSubProd_inverse (List.ofFn a) (∑ i, (g i).natDegree + ∑ i, e i)
    have hgi : ∀ i, g i = derivAct (oneSubProd t) (f i) := by
      intro i
      rw [← hg i, ← derivAct_mul, derivAct_oneSubProd_inverse a htv]
      have := Finset.single_le_sum (f := fun i => (g i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    have hgm : ∀ m i, derivAct (oneSubProd (List.ofFn a)) (derivAct (oneSubProd t) (F m i)) =
        F m i := by
      intro m i
      rw [← derivAct_mul, mul_comm, derivAct_oneSubProd_inverse a htv]
      have := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := hF1 m i
      omega
    have e1 : ∀ m, c * ∑ σ, colouringWeight (Z (s m)) a σ * Φ' (s m) (σ * w) =
        (Wr fun i => derivAct (oneSubProd t) (F (s m) i)).coeff 0 * Φ' (s m) w := by
      intro m
      have := (hΦ (s m)).smul ((‖Φ (s m)‖⁻¹ : ℝ) : ℂ) q a
        (fun i => derivAct (oneSubProd t) (F (s m) i)) (hgm (s m)) w
      rw [hlcF, ← coeff_zero_eq_eval_zero] at this
      exact this
    have l1 : Tendsto (fun m => c * ∑ σ, colouringWeight (Z (s m)) a σ * Φ' (s m) (σ * w)) atTop
        (𝓝 (c * ∑ σ, colouringWeight z a σ * φ (σ * w))) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun σ _ =>
        (tendsto_colouringWeight a σ hlz).mul (tendsto_pi_nhds.mp hlφ _))
    have l2 : Tendsto
        (fun m => (Wr fun i => derivAct (oneSubProd t) (F (s m) i)).coeff 0 * Φ' (s m) w) atTop
        (𝓝 ((Wr g).coeff 0 * φ w)) := by
      refine Tendsto.mul ?_ (tendsto_pi_nhds.mp hlφ _)
      have h5 : g = fun i => derivAct (oneSubProd t) (f i) := funext hgi
      rw [h5]
      exact CoeffTendsto.wronskian (fun i => CoeffTendsto.derivAct _ fun k =>
        (hTC i k).comp hs.tendsto_atTop) 0
    rw [hlcf, ← coeff_zero_eq_eval_zero]
    refine tendsto_nhds_unique l1 (l2.congr fun m => (e1 m).symm)

lemma derivAct_basisChange (q : ℂ[X]) (P : Matrix (Fin p) (Fin p) ℂ) (g : Fin p → ℂ[X])
    (i : Fin p) : derivAct q (basisChange P g i) = basisChange P (fun j => derivAct q (g j)) i := by
  simp only [basisChange, derivAct, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]

lemma IsJointEigenvector.of_basisChange {f : Fin p → ℂ[X]} {P : Matrix (Fin p) (Fin p) ℂ}
    (hP : P.det ≠ 0) {z : Fin n → ℂ} {φ : Equiv.Perm (Fin n) → ℂ}
    (h : IsJointEigenvector (basisChange P f) n z φ) : IsJointEigenvector f n z φ := by
  intro q a g hg w
  have h1 := h q a (basisChange P g) (fun i => by rw [derivAct_basisChange]; simp only [hg]) w
  rw [wronskian_basisChange, wronskian_basisChange, leadingCoeff_mul, leadingCoeff_C, eval_mul,
    eval_C] at h1
  apply mul_left_cancel₀ hP
  linear_combination h1

lemma basisChange_permMatrix (σ : Equiv.Perm (Fin p)) (f : Fin p → ℂ[X]) :
    basisChange (σ.permMatrix ℂ) f = fun a => f (σ a) := by
  ext1 a
  rw [basisChange, Finset.sum_eq_single (σ a)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · intro b _ hb
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hb.symm]
  · simp

/-- A nonzero joint eigenvector for the negated roots of `Wr f`, if `p > 0` and `Wr f ≠ 0`. -/
public theorem exists_isJointEigenvector (hp : 0 < p) (f : Fin p → ℂ[X]) (hf : Wr f ≠ 0) :
    ∃ (n : ℕ) (z : Fin n → ℂ) (φ : Equiv.Perm (Fin n) → ℂ),
      Wr f = C (Wr f).leadingCoeff * ∏ j, (X + C (z j)) ∧ φ ≠ 0 ∧ IsJointEigenvector f n z φ := by
  obtain ⟨P₀, hP₀, hinj⟩ := exists_basisChange_natDegree_injective f
      (linearIndependent_of_polynomialWronskian_ne_zero f hf)
  set g₀ := basisChange P₀ f with hg₀
  have hg₀0 : ∀ a, g₀ a ≠ 0 := ne_zero_of_wronskian_ne_zero
      (by rw [hg₀, wronskian_basisChange, hP₀]; simpa using hf)
  set σ := Tuple.sort (fun a => (g₀ a).natDegree) with hσ
  set P := σ.permMatrix ℂ * P₀ with hP
  have hPf : basisChange P f = fun a => g₀ (σ a) := by
      rw [hP, ← basisChange_basisChange, basisChange_permMatrix]
  have hdet : P.det ≠ 0 := by
    rw [hP, Matrix.det_mul, hP₀, mul_one, Matrix.det_permutation]
    simp
  have hmono : StrictMono fun a => (g₀ (σ a)).natDegree :=
    (Tuple.monotone_sort (fun a => (g₀ a).natDegree)).strictMono_of_injective
      (hinj.comp σ.injective)
  obtain ⟨n, z, φ, h1, h2, h3⟩ : ∃ (n : ℕ) (z : Fin n → ℂ) (φ : Equiv.Perm (Fin n) → ℂ),
      Wr (fun a => g₀ (σ a)) = C (Wr fun a => g₀ (σ a)).leadingCoeff * ∏ j, (X + C (z j)) ∧
        φ ≠ 0 ∧ IsJointEigenvector (fun a => g₀ (σ a)) n z φ :=
    ⟨_, exists_isJointEigenvector_of_strictMono hp hmono (fun a => g₀ (σ a)) (fun _ => le_rfl)
      (fun a => leadingCoeff_ne_zero.mpr (hg₀0 _))⟩
  rw [← hPf] at h1 h3
  refine ⟨n, z, φ, ?_, h2, h3.of_basisChange hdet⟩
  rw [wronskian_basisChange, leadingCoeff_mul, leadingCoeff_C, C_mul, mul_assoc] at h1
  exact mul_left_cancel₀ (by simpa using hdet) h1

end SecantConjecture
