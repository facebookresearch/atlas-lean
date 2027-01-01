/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace InformationTheory

open Real Set Filter
open scoped Topology

/-- **An explicit binary-erasure post-processing ratio tends to one.**
Fix $0<t<1$. For a real weight $e$, put weight $e$ on `true` and $1-e$ on `false`.
Let the row of input `true` put mass $1-t$ on `true` and $t$ on `false`, and let the row
of input `false` put all its mass on `false`. Write $q$ for the affine combination of the
two rows with these weights. For every real $e$ the signed sum $-\sum_u q(u)\log|q(u)|$,
with zero terms set to zero, equals $h(e(1-t))$, where $h$ is binary entropy extended by
the same convention. This sum is Shannon entropy in nats when $0≤e≤1$. The weighted sum
of the two row entropies is $e\,h(t)$.
Moreover the explicit function $r(e) = (h(e(1-t)) - e\,h(t))/h(e(1-t))$ tends to one as $e$
decreases to zero, and the supremum of $r$ over $0<e<1$ is one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.10, Example 33.14 and Figure 33.6, p. 654, for the entropy formulas
for a binary input law and the limit of $r$. The source reads $r(e)$ as the ratio
$I(X;U)/I(Y;U)$ for the erasure output $Y$ and the unerased-one indicator $U$; that reading is
the source's derivation and is not proved here. The finite-sum identities for arbitrary real
weights and the supremum over $0<e<1$ are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erasure_postprocessing_ratio {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let h := binEntropy
    let ratio := fun e : ℝ => (h (e*(1-t))-e*h t)/h (e*(1-t))
    let b := fun (v : ℝ) (x : Bool) => if x then v else 1-v
    let H := fun d : Bool → ℝ => -(∑ x, d x*log (d x))
    let row := fun (x : Bool) => b (if x then 1-t else 0)
    (∀ e, H (fun u => ∑ x, b e x*row x u) = h (e*(1-t)) ∧
      (∑ x, b e x*H (row x)) = e*h t) ∧
      Tendsto ratio (𝓝[>] 0) (𝓝 1) ∧ sSup (ratio '' Ioo 0 1) = 1 := by
  intro h ratio b H row
  have Hb (v : ℝ) : H (b v) = h v := by
    dsimp only [H,b,h]; rw [Fintype.sum_bool]; simp only [Bool.false_eq_true,↓reduceIte,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]; ring
  constructor
  · intro e; have m : (fun u => ∑ x, b e x*row x u) = b (e*(1-t)) := by
      funext u; cases u <;> simp [b,row]; ring
    rw [m,Hb]; refine ⟨rfl,?_⟩; dsimp only [row]; simp_rw [Hb]; simp [b,h]
  let a := 1-t
  have a0 : 0 < a := sub_pos.mpr ht.2
  have a1 : a < 1 := by dsimp [a]; linarith [ht.1]
  have inside e (he : e ∈ Ioo (0:ℝ) 1) : e*a ∈ Ioo 0 1 :=
    ⟨mul_pos he.1 a0,(mul_lt_mul_of_pos_right he.2 a0).trans_le (by simpa using a1.le)⟩
  have idn e (he : e ∈ Ioo (0:ℝ) 1) : ratio e = 1-e*h t/h (e*a) := by
    dsimp only [ratio]; change (_-_)/h (e*a) = _
    rw [sub_div,div_self (binEntropy_pos (inside e he).1 (inside e he).2).ne']
  have ub e (he : e ∈ Ioo (0:ℝ) 1) : ratio e ≤ 1 := by
    rw [idn e he]; exact sub_le_self _ (div_nonneg
       (mul_nonneg he.1.le (binEntropy_nonneg ht.1.le ht.2.le))
      (binEntropy_pos (inside e he).1 (inside e he).2).le)
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  have la : Tendsto (fun e : ℝ => e*a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,small.mono fun e he => (inside e he).1⟩
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).mul_const a
  have grow : Tendsto (fun e : ℝ => -log (e*a)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp la)
  have scale : Tendsto (fun e : ℝ => h t/a * (-log (e*a))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp grow).const_mul (h t/a)
  have lim : Tendsto ratio (𝓝[>] 0) (𝓝 1) := by
    have vanish : Tendsto (fun e => e*h t/h (e*a)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (small.mono fun e he => div_nonneg
        (mul_nonneg he.1.le (binEntropy_pos ht.1 ht.2).le)
        (binEntropy_pos (inside e he).1 (inside e he).2).le) ?_ scale
      filter_upwards [small] with e he
      have eh := inside e he; have l0 : 0 < -log (e*a) := neg_pos.mpr (log_neg eh.1 eh.2)
      have lb : e*a*(-log (e*a)) ≤ h (e*a) := by
        simp only [h,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr eh.2.le)
          (log_nonpos (sub_nonneg.mpr eh.2.le) (by linarith [eh.1]))]
      calc _ ≤ e*h t/(e*a*(-log (e*a))) := div_le_div_of_nonneg_left
             (mul_nonneg he.1.le (binEntropy_pos ht.1 ht.2).le) (mul_pos eh.1 l0) lb
           _ = _ := by field_simp [he.1.ne',a0.ne',l0.ne']
    apply (show Tendsto (fun e => 1-e*h t/h (e*a)) (𝓝[>] 0) (𝓝 1) by
      simpa using vanish.const_sub 1).congr'
    exact small.mono fun e he => (idn e he).symm
  refine ⟨lim,le_antisymm (csSup_le ⟨_,⟨1/2,by constructor <;> norm_num,rfl⟩⟩
    (by rintro _ ⟨e,he,rfl⟩; exact ub e he)) ?_⟩
  have bdd : BddAbove (ratio '' Ioo 0 1) := ⟨1,by rintro _ ⟨e,he,rfl⟩; exact ub e he⟩
  exact le_of_tendsto lim (small.mono fun e he => le_csSup bdd ⟨e,he,rfl⟩)

end InformationTheory
