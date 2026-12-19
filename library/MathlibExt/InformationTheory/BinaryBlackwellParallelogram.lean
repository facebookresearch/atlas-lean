/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import MathlibExt.InformationTheory.BinaryTestingRegion
import MathlibExt.InformationTheory.GallagerExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace InformationTheory
open Set

private def mix (p u v : ℝ) := (1-p)*u+p*v

private lemma range_mix {p u v : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : mix p u v ∈ Icc (0 : ℝ) 1 := by
  have a := sub_nonneg.mpr hp.2
  exact ⟨add_nonneg (mul_nonneg a hu.1) (mul_nonneg hp.1 hv.1),by
    dsimp only [mix];nlinarith only [mul_nonneg a (sub_nonneg.mpr hu.2),
      mul_nonneg hp.1 (sub_nonneg.mpr hv.2)]⟩

-- The same calculation for arbitrary real parameters with `p₀ < p₁`, as affine algebra.
private theorem binary_blackwell_affine {p₀ p₁ q₀ q₁ : ℝ} (hlt : p₀ < p₁) :
    let I := Icc (0 : ℝ) 1
    let m := fun p u v : ℝ => (1-p)*u+p*v
    let region := fun a b : ℝ => {z : ℝ × ℝ | ∃ u ∈ I, ∃ v ∈ I, z=(m a u v,m b u v)}
    let d := p₁-p₀
    let a := p₁*q₀-p₀*q₁
    let b := (1-p₀)*q₁-(1-p₁)*q₀
    let K := fun u v : ℝ => u ∈ I ∧ v ∈ I ∧ m p₀ u v=q₀ ∧ m p₁ u v=q₁
    (region q₀ q₁ ⊆ region p₀ p₁ ↔ ∃ u v,K u v) ∧
      ((∃ u v,K u v) ↔ a ∈ Icc 0 d ∧ b ∈ Icc 0 d) ∧
      ∀ u v, K u v ↔ a ∈ Icc 0 d ∧ b ∈ Icc 0 d ∧ u = a/d ∧ v = b/d := by
  intro I m region d a b K
  have hd : 0 < d := sub_pos.mpr hlt
  have inv (u v : ℝ) (h : K u v) : a=u*d ∧ b=v*d := by
    obtain ⟨_,_,h₀,h₁⟩ := h
    dsimp only [a,b,d];rw [←h₀,←h₁];dsimp only [m];constructor <;> ring
  have cert (u v : ℝ) : K u v ↔ a ∈ Icc 0 d ∧ b ∈ Icc 0 d ∧ u=a/d ∧ v=b/d := by
    constructor
    · intro h;obtain ⟨ea,eb⟩ := inv u v h
      have bound (x : ℝ) (hx : x ∈ I) : x*d ∈ Icc 0 d :=
        ⟨mul_nonneg hx.1 hd.le,by simpa using mul_le_mul_of_nonneg_right hx.2 hd.le⟩
      exact ⟨ea ▸ bound u h.1,eb ▸ bound v h.2.1,(eq_div_iff hd.ne').mpr ea.symm,
        (eq_div_iff hd.ne').mpr eb.symm⟩
    · rintro ⟨ha,hb,rfl,rfl⟩
      refine ⟨⟨div_nonneg ha.1 hd.le,(div_le_one hd).mpr ha.2⟩,
        ⟨div_nonneg hb.1 hd.le,(div_le_one hd).mpr hb.2⟩,?_,?_⟩ <;>
        dsimp only [m] <;> field_simp [hd.ne'] <;> dsimp only [a,b,d] <;> ring
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,cert⟩
  · intro incl
    have z : (q₀,q₁) ∈ region q₀ q₁ := ⟨0,⟨le_rfl,zero_le_one⟩,1,⟨zero_le_one,le_rfl⟩,by simp [m]⟩
    obtain ⟨u,hu,v,hv,e⟩ := incl z
    exact ⟨u,v,hu,hv,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
  · rintro ⟨u,v,hu,hv,h₀,h₁⟩ z ⟨i,hi,j,hj,rfl⟩
    refine ⟨m u i j,range_mix hu hi hj,m v i j,range_mix hv hi hj,?_⟩
    rw [←h₀,←h₁];dsimp only [m];congr 1 <;> ring
  · rintro ⟨u,v,h⟩;exact ⟨((cert u v).mp h).1,((cert u v).mp h).2.1⟩
  · rintro ⟨ha,hb⟩;exact ⟨a/d,b/d,(cert _ _).mpr ⟨ha,hb,rfl,rfl⟩⟩

-- On laws of a bit, the testing region of main's definition is the parallelogram above.
private lemma binaryTestingRegion_bool (P Q : PMF Bool) :
    binaryTestingRegion P Q = {z : ℝ × ℝ | ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      z = ((1-(P true).toReal)*u+(P true).toReal*v, (1-(Q true).toReal)*u+(Q true).toReal*v)} := by
  have one (R : PMF Bool) : (R false).toReal = 1-(R true).toReal := by
    have h := MathlibExt.InformationTheory.GallagerExponent.sum_toReal_eq_one R
    rw [Fintype.sum_bool] at h; linarith
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t false, ⟨ht.1 false, ht.2 false⟩, t true, ⟨ht.1 true, ht.2 true⟩, ?_⟩
    simp only [Fintype.sum_bool, one]; congr 1 <;> ring
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨fun x => cond x v u, ⟨fun x => ?_, fun x => ?_⟩, ?_⟩
    · cases x
      exacts [hu.1, hv.1]
    · cases x
      exacts [hu.2, hv.2]
    · simp only [Fintype.sum_bool, one, Bool.cond_true, Bool.cond_false]; congr 1 <;> ring

/-- **The binary Blackwell order has an explicit parallelogram criterion and a unique kernel.**
Let $P_0,P_1$ and $Q_0,Q_1$ be laws on `Bool`: the laws of a source bit and of a target bit
under two hypotheses, with success probabilities $p_i=P_i(\mathrm{true})$ and
$q_i=Q_i(\mathrm{true})$, and suppose $p_0<p_1$. A kernel is a pair $(u,v)$ in $[0,1]^2$ with
$(1-p_i)u+p_iv=q_i$ for $i=0,1$: success probabilities $u$ on source `false` and $v$ on source
`true` that turn the source into the target. Put $d=p_1-p_0$, $a=p_1q_0-p_0q_1$ and
$b=(1-p_0)q_1-(1-p_1)q_0$. The binary testing region (`binaryTestingRegion`) of $(Q_0,Q_1)$ is
contained in that of $(P_0,P_1)$ if and only if a kernel exists, and a kernel exists if and only
if $0\le a\le d$ and $0\le b\le d$. A pair $(u,v)$ is a kernel if and only if these bounds
hold, $u=a/d$ and $v=b/d$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.1(a,b), p. 329, asks for the relationship between
testing-region inclusion and channel degradation. The equivalence, determinant inequalities
and unique kernel are proved here for two binary experiments with distinct source parameters.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_blackwell_parallelogram (P₀ P₁ Q₀ Q₁ : PMF Bool)
    (hlt : (P₀ true).toReal < (P₁ true).toReal) :
    let p₀ := (P₀ true).toReal
    let p₁ := (P₁ true).toReal
    let q₀ := (Q₀ true).toReal
    let q₁ := (Q₁ true).toReal
    let I := Icc (0 : ℝ) 1
    let m := fun p u v : ℝ => (1-p)*u+p*v
    let d := p₁-p₀
    let a := p₁*q₀-p₀*q₁
    let b := (1-p₀)*q₁-(1-p₁)*q₀
    let K := fun u v : ℝ => u ∈ I ∧ v ∈ I ∧ m p₀ u v=q₀ ∧ m p₁ u v=q₁
    (binaryTestingRegion Q₀ Q₁ ⊆ binaryTestingRegion P₀ P₁ ↔ ∃ u v,K u v) ∧
      ((∃ u v,K u v) ↔ a ∈ Icc 0 d ∧ b ∈ Icc 0 d) ∧
      ∀ u v, K u v ↔ a ∈ Icc 0 d ∧ b ∈ Icc 0 d ∧ u = a/d ∧ v = b/d := by
  intro p₀ p₁ q₀ q₁ I m d a b K
  rw [binaryTestingRegion_bool Q₀ Q₁, binaryTestingRegion_bool P₀ P₁]
  exact binary_blackwell_affine (q₀ := q₀) (q₁ := q₁) hlt

end InformationTheory
