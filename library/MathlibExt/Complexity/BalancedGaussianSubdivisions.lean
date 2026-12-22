/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real MeasureTheory ProbabilityTheory WithLp Set Finset
open scoped BigOperators

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev W (n : ℕ) := WithLp 2 (V n × V n)
private noncomputable def coord {n} (t : ℝ) (p : W n) : V n := cos t • p.ofLp.1 + sin t • p.ofLp.2
private noncomputable def rotate {n} (t : ℝ) (p : W n) : W n :=
  toLp 2 (coord t p,(-sin t) • p.ofLp.1+cos t • p.ofLp.2)
private lemma add_coord {n} (s t : ℝ) (p : W n) : coord t (rotate s p) = coord (s+t) p := by
  dsimp only [coord,rotate,ofLp_toLp]; simp only [smul_add,smul_smul,sin_add,cos_add]; module
private lemma rotate_isometry {n} (t : ℝ) : ∃ e : W n ≃ₗᵢ[ℝ] W n, ∀ x, e x = rotate t x := by
  have comp (s : ℝ) (x : W n) : rotate (-s) (rotate s x)=x := by
    apply ofLp_injective; apply Prod.ext
    · change coord (-s) (rotate s x)=x.ofLp.1; rw [add_coord,add_neg_cancel]; simp [coord]
    · change -sin (-s) • (coord s x)+cos (-s) • (-sin s • x.ofLp.1+cos s • x.ofLp.2)=x.ofLp.2
      simp only [coord,sin_neg,cos_neg,neg_neg,smul_add,smul_smul]
      rw [add_add_add_comm, ← add_smul, ← add_smul]
      rw [show sin s*cos s+cos s* -sin s=0 by ring,zero_smul,zero_add,
        show sin s*sin s+cos s*cos s=1 by nlinarith only [sin_sq_add_cos_sq s],one_smul]
  refine ⟨{toFun := rotate t, invFun := rotate (-t), left_inv := comp t,
           right_inv := fun x => by simpa only [neg_neg] using comp (-t) x,
           map_add' := ?_, map_smul' := ?_, norm_map' := ?_}, fun _ => rfl⟩
  · intro x y; apply ofLp_injective; apply Prod.ext <;> dsimp [rotate,coord] <;> module
  · intro c x; apply ofLp_injective; apply Prod.ext <;> dsimp [rotate,coord] <;> module
  · intro x; apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2,prod_norm_sq_eq_of_L2]
    change ‖cos t • x.ofLp.1 + sin t • x.ofLp.2‖^2 +
      ‖(-sin t) • x.ofLp.1 + cos t • x.ofLp.2‖^2 = ‖x.ofLp.1‖^2 + ‖x.ofLp.2‖^2
    simp only [norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,
      real_inner_smul_right,neg_sq]; linear_combination
      (‖x.ofLp.1‖^2+‖x.ofLp.2‖^2)*(sin_sq_add_cos_sq t)

/-- **Balanced Gaussian tests must disagree along a subdivided quarter turn.**
Let a measurable subset of standard Gaussian $n$-space have probability $1/2$. Take
independent standard Gaussian vectors $g,h$. For a positive integer $m$ put
$\theta=\pi/(2m)$. The probability that exactly one of $g$ and $g\cos\theta+h\sin\theta$
belongs to the set is at least $1/(2m)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Corollary 11.44, pp. 342–343. -/
theorem balanced_gaussian_subdivisions (n m : ℕ) (hm : 0 < m) (A : Set (EuclideanSpace ℝ (Fin n)))
    (meas : MeasurableSet A) (half : (stdGaussian _).real A = 1 / 2) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let t := π/(2*m)
    1/(2*(m:ℝ)) ≤ (μ.prod μ).real {p | ¬(p.1∈A ↔ cos t • p.1 + sin t • p.2∈A)} := by
  classical
  intro μ t; let γ := stdGaussian (W n)
  have map : (μ.prod μ).map (toLp 2)=γ := by
    apply Measure.ext_of_charFun; funext z; rw [charFun_prod]; dsimp only [μ,γ]
    simp only [charFun_stdGaussian, ← Complex.exp_add]
    congr 1; norm_cast; rw [prod_norm_sq_eq_of_L2]; simp only [WithLp.fst,WithLp.snd]; ring
  let D s u := {z : W n | ¬(coord s z∈A ↔ coord u z∈A)}
  have dm s u : MeasurableSet (D s u) := by
    have c (v : ℝ) : Measurable (coord (n := n) v) := by unfold coord; fun_prop
    exact ((meas.preimage (c s)).iff (meas.preimage (c u))).compl
  have step s : γ.real (D s (s+t))=γ.real (D 0 t) := by
    obtain ⟨e,he⟩ := rotate_isometry (n := n) s
    have eq : D s (s+t)= e ⁻¹' D 0 t := by
      ext z; change _ ↔ ¬(coord 0 (e z)∈A ↔ coord t (e z)∈A)
      rw [he,add_coord,add_coord,add_zero]; rfl
    rw [eq,measureReal_def, ← Measure.map_apply e.continuous.measurable (dm _ _)
      ,stdGaussian_map]; rfl
  have tr (s u v : ℝ) : γ.real (D s v) ≤ γ.real (D s u)+γ.real (D u v) := by
    apply LE.le.trans _ (measureReal_union_le _ _)
    apply measureReal_mono _ (measure_ne_top _ _); intro z h
    change ¬(_ ↔ _) ∨ ¬(_ ↔ _); change ¬(_ ↔ _) at h; tauto
  have path (k : ℕ) : γ.real (D 0 (k*t)) ≤ k*γ.real (D 0 t) := by
    induction k with
    | zero => simp [D]
    | succ k ih =>
      push_cast; rw [add_mul,one_mul]; exact (tr _ ((k:ℝ)*t) _).trans (by rw [step]; linarith)
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have quarter : (m:ℝ)*t=π/2 := by dsimp only [t]; field_simp
  have realmap (s u : ℝ) : γ.real (D s u)=(μ.prod μ).real ((toLp 2) ⁻¹' D s u) := by
    rw [← map,measureReal_def,Measure.map_apply (by fun_prop) (dm _ _)]; rfl
  have prod : ((toLp 2) ⁻¹' D 0 (π/2))=(A ×ˢ Aᶜ) ∪ (Aᶜ ×ˢ A) := by ext z; simp [D,coord]; tauto
  have eq : γ.real (D 0 (π/2))=1/2 := by
    have dis : Disjoint (A ×ˢ Aᶜ) (Aᶜ ×ˢ A) := Set.disjoint_left.mpr fun _ h h' => h'.1 h.1
    rw [realmap,prod,measureReal_union dis (meas.compl.prod meas)]
    rw [measureReal_prod_prod,measureReal_prod_prod,measureReal_compl meas,half]; norm_num
  have h := path m; rw [quarter,eq,realmap] at h
  have seteq : (toLp 2 ⁻¹' D 0 t)={p : V n × V n | ¬(p.1∈A ↔ cos t • p.1+sin t • p.2∈A)} := by
    ext z; simp [D,coord]
  rw [seteq] at h; apply (div_le_iff₀ (by positivity)).mpr; linarith only [h]

end MathlibExt.Complexity
