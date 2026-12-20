/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Polynomial.Lagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Error of polynomial interpolation

The interpolation error at `x` is the product of the differences from the interpolation
nodes, multiplied by an interior derivative divided by a factorial. Subtracting a
multiple of the nodal polynomial gives one additional zero; repeated applications of
Rolle's theorem then select the interior point.

## References

* D. Levy, *Introduction to Numerical Analysis*, lecture notes, University of Maryland,
  version of 4 January 2021, §3.7, Theorem 3.9 and equation (3.27).
  <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
-/

namespace MathlibExt.Analysis.Numerical

open scoped Topology ContDiff
open Set Polynomial

private theorem repeatedRolle {a b : ℝ} {n : ℕ} (F : ℕ → ℝ → ℝ)
    (hc : ∀ j ≤ n, ContinuousOn (F j) (Icc a b))
    (hd : ∀ j < n, ∀ x ∈ Ioo a b, F (j + 1) x = deriv (F j) x)
    (u : Fin (n + 1) → ℝ) (hu : StrictMono u)
    (hi : ∀ i, u i ∈ Icc a b) (hz : ∀ i, F 0 (u i) = 0)
    (hfirst : n = 0 → u 0 ∈ Ioo a b) : ∃ ξ ∈ Ioo a b, F n ξ = 0 := by
  induction n generalizing F with
  | zero => exact ⟨u 0, hfirst rfl, hz 0⟩
  | succ n ih =>
    have hR (i : Fin (n + 1)) :
        ∃ z ∈ Ioo (u i.castSucc) (u i.succ), deriv (F 0) z = 0 := by
      have hs : Icc (u i.castSucc) (u i.succ) ⊆ Icc a b :=
        Icc_subset_Icc (hi i.castSucc).1 (hi i.succ).2
      exact exists_deriv_eq_zero (hu Fin.castSucc_lt_succ)
        ((hc 0 (Nat.zero_le _)).mono hs) ((hz _).trans (hz _).symm)
    choose v hv hv0 using hR
    have hvI (i : Fin (n + 1)) : v i ∈ Ioo a b :=
      ⟨(hi i.castSucc).1.trans_lt (hv i).1, (hv i).2.trans_le (hi i.succ).2⟩
    have hmono : StrictMono v := by
      intro i j hij
      have hij' : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr hij
      exact (hv i).2.trans ((hu.monotone hij').trans_lt (hv j).1)
    obtain ⟨ξ, hξ, h0⟩ := ih (fun j => F (j + 1))
      (fun j hj => hc (j + 1) (Nat.succ_le_succ hj))
      (fun j hj => hd (j + 1) (Nat.succ_lt_succ hj)) v hmono
      (fun i => Ioo_subset_Icc_self (hvI i))
      (fun i => (hd 0 (Nat.zero_lt_succ _) _ (hvI i)).trans (hv0 i))
      (fun _ => hvI 0)
    exact ⟨ξ, hξ, h0⟩

private theorem iteratedDeriv_eval (p : ℝ[X]) (m : ℕ) :
    iteratedDeriv m p.eval = (Polynomial.derivative^[m] p).eval := by
  induction m generalizing p with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    rw [show deriv p.eval = p.derivative.eval from funext fun x => (p.hasDerivAt x).deriv]
    exact ih p.derivative

private theorem iteratedDeriv_eval_top (p : ℝ[X]) (k : ℕ) (hk : p.natDegree ≤ k) (x : ℝ) :
    iteratedDeriv k p.eval x = (k.factorial : ℝ) * p.coeff k := by
  rw [iteratedDeriv_eval]
  have heq : Polynomial.derivative^[k] p = C ((k.factorial : ℝ) * p.coeff k) := by
    ext m
    rw [coeff_iterate_derivative]
    cases m with
    | zero => simp [Nat.descFactorial_self, nsmul_eq_mul]
    | succ m =>
      rw [coeff_eq_zero_of_natDegree_lt (p := p) (by omega)]
      simp
  rw [heq]
  exact eval_C

/-- **Error of polynomial interpolation.** Let `a < b`. Suppose `p` has degree at most `n` and
agrees with `f` at `n + 1` distinct nodes `y` in `[a, b]`. If `f` has `n + 1` continuous
derivatives on `[a, b]`, then at each `x` in the interval its error `f x - p.eval x`
is the product of the differences `x - y i` times the `(n + 1)`-st derivative of `f`
at some interior point, divided by `(n + 1)!`. -/
public theorem exists_interpolation_error_eq {n : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b)) (p : ℝ[X])
    (hp : p.natDegree ≤ n) (y : Fin (n + 1) → ℝ) (hy : Function.Injective y)
    (hyn : ∀ i, y i ∈ Icc a b) (hinterp : ∀ i, p.eval (y i) = f (y i))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ ξ ∈ Ioo a b, f x - p.eval x =
      (iteratedDeriv (n + 1) f ξ / ((n + 1).factorial : ℝ)) * ∏ i, (x - y i) := by
  classical
  let W : ℝ[X] := ∏ i, (X - C (y i))
  have hW (z : ℝ) : W.eval z = ∏ i, (z - y i) := by
    simp only [W, eval_prod, eval_sub, eval_X, eval_C]
  have hWroot (i : Fin (n + 1)) : W.eval (y i) = 0 := by
    rw [hW]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  let nodes := Finset.univ.image y
  by_cases hnode : x ∈ nodes
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hnode
    obtain ⟨ξ, hξ⟩ := nonempty_Ioo.mpr hab
    exact ⟨ξ, hξ, by rw [hinterp, sub_self, ← hW, hWroot, mul_zero]⟩
  have hwx : W.eval x ≠ 0 := by
    rw [hW]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun hi =>
      hnode (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
  let c := (f x - p.eval x) / W.eval x
  let Q := p + C c * W
  let g : ℝ → ℝ := fun z => f z - Q.eval z
  have hQc (m : ℕ∞ω) : ContDiff ℝ m Q.eval := by
    simpa only [fun t : ℝ => congrFun (coe_aeval_eq_eval t) Q] using
      Q.contDiff_aeval (𝕜 := ℝ) m
  have hxc : c * W.eval x = f x - p.eval x := div_mul_cancel₀ _ hwx
  have hxz : g x = 0 := by
    simp only [g, Q, eval_add, eval_mul, eval_C, hxc]
    ring
  have hyz (i : Fin (n + 1)) : g (y i) = 0 := by
    simp [g, Q, hWroot, hinterp]
  let allNodes := insert x nodes
  have hcard : allNodes.card = n + 2 := by
    dsimp only [allNodes]
    rw [Finset.card_insert_of_notMem hnode, Finset.card_image_of_injective _ hy]
    simp
  let u := allNodes.orderEmbOfFin hcard
  have hu (i : Fin (n + 2)) : u i ∈ allNodes := Finset.orderEmbOfFin_mem _ _ _
  have huI (i : Fin (n + 2)) : u i ∈ Icc a b := by
    rcases Finset.mem_insert.mp (hu i) with hi | hi
    · rwa [hi]
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact hj ▸ hyn j
  have hu0 (i : Fin (n + 2)) : g (u i) = 0 := by
    rcases Finset.mem_insert.mp (hu i) with hi | hi
    · rwa [hi]
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact hj ▸ hyz j
  have hg : ContDiffOn ℝ (n + 1 : ℕ) g (Icc a b) :=
    hf.sub ((hQc _).contDiffOn)
  have huD := uniqueDiffOn_Icc hab
  obtain ⟨ξ, hξ, hzero⟩ := repeatedRolle (n := n + 1) (a := a) (b := b)
    (fun j => iteratedDerivWithin j g (Icc a b))
    (fun j hj => hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) huD)
    (fun j _ z hz => by
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)])
    u u.strictMono huI (by simpa only [iteratedDerivWithin_zero] using hu0) (by omega)
  have hnξ : Icc a b ∈ 𝓝 ξ := Icc_mem_nhds hξ.1 hξ.2
  have hgc := (hg ξ (Ioo_subset_Icc_self hξ)).contDiffAt hnξ
  have hfc := (hf ξ (Ioo_subset_Icc_self hξ)).contDiffAt hnξ
  rw [iteratedDerivWithin_eq_iteratedDeriv huD hgc (Ioo_subset_Icc_self hξ)] at hzero
  have hwdeg : W.natDegree = n + 1 := by
    simp [W]
  have hwcoeff : W.coeff (n + 1) = 1 := by
    rw [← hwdeg, coeff_natDegree]
    exact monic_prod_X_sub_C y Finset.univ
  have hQdeg : Q.natDegree ≤ n + 1 :=
    (natDegree_add_le _ _).trans (max_le (hp.trans (Nat.le_succ n))
      ((natDegree_C_mul_le _ _).trans_eq hwdeg))
  have hcoeff : p.coeff (n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp)
  have hQcoeff : Q.coeff (n + 1) = c := by
    simp only [Q, coeff_add, coeff_C_mul, hcoeff, hwcoeff, mul_one, zero_add]
  have hder : iteratedDeriv (n + 1) f ξ = ((n + 1).factorial : ℝ) * c := by
    rw [show g = fun t => f t - Q.eval t from rfl,
      iteratedDeriv_fun_sub hfc (hQc _).contDiffAt,
      iteratedDeriv_eval_top Q _ hQdeg, hQcoeff] at hzero
    exact sub_eq_zero.mp hzero
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  refine ⟨ξ, hξ, ?_⟩
  rw [← hW, hder, mul_comm ((n + 1).factorial : ℝ) c, mul_div_cancel_right₀ _ hfac]
  exact hxc.symm

/-- **Error formula for the Lagrange interpolant.** Let `a < b` and let `f` have `n + 1`
continuous derivatives on `[a, b]`. Given `n + 1` distinct nodes `y` in that interval, at each
`x ∈ [a, b]` the error `f x - Lagrange.evalInterpolant y f x` is the product of the differences
`x - y i` times the `(n + 1)`-st derivative of `f` at some interior point, divided by `(n + 1)!`.
This is the interpolation remainder formula in Levy, §3.7, Theorem 3.9, equation (3.27). -/
public theorem exists_lagrange_interpolation_error_eq {n : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b))
    (y : Fin (n + 1) → ℝ) (hy : Function.Injective y) (hyn : ∀ i, y i ∈ Icc a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ ξ ∈ Ioo a b, f x - Lagrange.evalInterpolant y f x =
      (iteratedDeriv (n + 1) f ξ / ((n + 1).factorial : ℝ)) * ∏ i, (x - y i) := by
  let p := Lagrange.interpolate Finset.univ y (fun i => f (y i))
  have hp : p.natDegree ≤ n := by
    by_cases hz : p = 0
    · simp [hz]
    have hd : p.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := Finset.univ) (fun i => f (y i)) hy.injOn
    exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hz).mpr hd)
  have he (i : Fin (n + 1)) : p.eval (y i) = f (y i) :=
    Lagrange.eval_interpolate_at_node (fun i => f (y i)) hy.injOn (Finset.mem_univ i)
  obtain ⟨ξ, hξ, h⟩ := exists_interpolation_error_eq hab hf p hp y hy hyn he hx
  change f x - (Lagrange.interpolate Finset.univ y (fun i => f (y i))).eval x = _ at h
  rw [Lagrange.eval_interpolate_univ_eq_evalInterpolant] at h
  exact ⟨ξ, hξ, h⟩

end MathlibExt.Analysis.Numerical
