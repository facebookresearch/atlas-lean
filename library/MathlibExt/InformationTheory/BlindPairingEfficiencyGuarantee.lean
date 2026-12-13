/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A blind mix of paired and independent inspections protects a sharp share of the saving.**
Estimate either marginal survival probability at two inspections. Experimental pairs are
independent. Each pair uses the same subject or two independent subjects, with known design
label. In marginal
standard-deviation units the information blocks are the inverse correlation matrix of the
survival indicators and the identity. Write $u$ for paired-to-independent allocation odds
and $k$ for the square root of one minus the squared correlation. The pooled
inverse-information diagonal (asymptotic efficient marginal variance) in pure-design units is
$V(k,u)$ below. Before seeing $0<k<1$, the unique odds
protecting at least $2(\sqrt2-1)$ times the variance saving of *every* competing mix are
$u=\sqrt2-1$. No design can guarantee a higher fraction on this open parameter interval.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.46, p. 184, concerns Fisher information in a joint observation.
Proved here: the sharp correlation-blind guarantee for the marginal variance saving.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem blind_pairing_efficiency_guarantee :
    let V := fun k u : ℝ => (1+u)*(u+k^2)/(u^2+2*u+k^2)
    let fits := fun u g : ℝ => 0<u ∧ ∀ k∈Ioo (0:ℝ) 1,∀ v>0,g*(1-V k v)≤1-V k u
    let s := Real.sqrt 2-1
    IsGreatest {g | ∃ u,fits u g} (2*s) ∧ ∀ u : ℝ,fits u (2*s) ↔ u=s := by
  intro V fits s; let D := fun k u : ℝ => u^2+2*u+k^2
  have dp k u (up : 0<u) : 0<D k u := by dsimp only [D]; positivity
  have rel k u (up : 0<u) : 1-V k u=u*(1-k^2)/D k u := by
    dsimp only [V,D]; field_simp [(dp k u up).ne']; ring
  have half k (kp : 0<k) : 1-V k k=(1-k)/2 := by
    rw [rel _ _ kp]; apply (div_eq_iff (dp _ _ kp).ne').mpr; dsimp only [D]; ring
  have opt k (ki : k∈Ioo (0:ℝ) 1) v (vp : 0<v) : 1-V k v≤(1-k)/2 := by
    rw [rel _ _ vp]; apply (div_le_iff₀ (dp _ _ vp)).mpr; dsimp only [D]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ki.2.le) (sq_nonneg (v-k))]
  have sr : 0<s := by
    dsimp only [s]; nlinarith only [Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),Real.sqrt_nonneg (2:ℝ)]
  have se : s^2+2*s=1 := by dsimp only [s]; linear_combination Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  have attain : fits s (2*s) := by
    refine ⟨sr,?_⟩; intro k ki v vp
    apply le_trans (mul_le_mul_of_nonneg_left (opt k ki v vp) (by positivity))
    rw [rel _ _ sr]; apply (le_div_iff₀ (dp _ _ sr)).mpr; dsimp only [D]; rw [se]
    nlinarith only [mul_nonneg (mul_nonneg sr.le ki.1.le) (sq_nonneg (1-k))]
  have ends u g (ok : fits u g) : g*(u+2)≤2 ∧ g*(u+1)^2≤4*u := by
    have bound k (ki : k∈Ioo (0:ℝ) 1) : g*D k u≤2*u*(1+k) := by
      have h := ok.2 k ki k ki.1; rw [half k ki.1,rel k u ok.1] at h
      have e := (le_div_iff₀ (dp _ _ ok.1)).mp h
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr ki.2)).mp; nlinarith only [e]
    have cl : IsClosed {k : ℝ | g*D k u≤2*u*(1+k)} := by
      apply isClosed_le <;> fun_prop (disch := positivity)
    have incl := closure_minimal (show Ioo (0:ℝ) 1 ⊆ {k : ℝ | g*D k u≤2*u*(1+k)} from
      fun k hk => bound k hk) cl
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at incl
    have lo := incl (left_mem_Icc.mpr (by norm_num))
    have hi := incl (right_mem_Icc.mpr (by norm_num))
    change g*D 0 u≤_ at lo; change g*D 1 u≤_ at hi; dsimp only [D] at lo hi
    constructor
    · apply (mul_le_mul_iff_left₀ ok.1).mp; linarith only [lo]
    · linarith only [hi]
  have uniqueness u g (ok : fits u g) (lower : 2*s≤g) : u=s ∧ g=2*s := by
    obtain ⟨lo,hi⟩ := ends u g ok
    have up := ok.1
    have ul : u≤s := by
      have b := mul_le_mul_of_nonneg_right lower (show 0≤u+2 by positivity)
      apply (mul_le_mul_iff_right₀ sr).mp; linarith only [lo,b,se]
    have reverse : s≤u := by
      by_contra! lt
      have diff : 2*s*(u+1)^2-4*u=2*(s-u)*(1-s*u) := by linear_combination 2*u*se
      have su : s*u<1 := by nlinarith only [mul_lt_mul_of_pos_left lt sr,se,sr]
      have gap := mul_pos (sub_pos.mpr lt) (sub_pos.mpr su)
      nlinarith only [diff,gap,hi,mul_le_mul_of_nonneg_right lower (sq_nonneg (u+1))]
    have eq := le_antisymm ul reverse; subst u; refine ⟨rfl,le_antisymm ?_ lower⟩
    apply (mul_le_mul_iff_left₀ (by positivity : 0<s+2)).mp; linarith only [lo,se]
  constructor
  · refine ⟨⟨s,attain⟩,?_⟩; rintro g ⟨u,h⟩; by_contra! gt; exact gt.ne' (uniqueness u g h gt.le).2
  · intro u; constructor
    · intro h; exact (uniqueness _ _ h le_rfl).1
    · rintro rfl; exact attain

end InformationTheory
