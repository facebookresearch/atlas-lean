/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotients
import Mathlib.Tactic

/-!
# Conjugation by inertia on a higher ramification coefficient

## References

* J. S. Milne, *Algebraic Number Theory*, Theorem 7.58 and Corollary 7.59.
-/

namespace Ideal
open IsLocalRing IsDiscreteValuationRing
variable {B G : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Group G] [MulSemiringAction G B] {π : B} (hπ : Irreducible π)
private abbrev H (n : ℕ) := ramificationGroup G (maximalIdeal B) n
private lemma quotient_exists {n : ℕ} (s : H (B := B) (G := G) n) :
    ∃ a : B, (uniformizerRatio hπ s.val:B)-1=π^n*a := by
  have h := uniformizerRatio_sub_one_mem hπ s.2
  rwa [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
private noncomputable def coeff {n : ℕ} (s : H (B := B) (G := G) n) :=
  (quotient_exists hπ s).choose
private lemma twist {n : ℕ} (hn : 1 ≤ n) (t : H (B := B) (G := G) 0)
    (s : H (B := B) (G := G) n) :
    let w : H (B := B) (G := G) n := ⟨t.val*s.val*t.val⁻¹,Subgroup.Normal.conj_mem _ s.2 _⟩
    residue B (coeff hπ w)=(ramificationGroupZeroResidueHom hπ t : IsLocalRing.ResidueField B)^n *
      residue B (coeff hπ s) := by
  intro w; let a := coeff hπ s; let b := coeff hπ w
  let u := uniformizerRatio hπ t.val; let π' := t.val • π
  have hπ' : Irreducible π' := hπ.smul_of_mulSemiringAction t.val
  have equiv : (uniformizerRatio hπ' w.val:B)=t.val • (uniformizerRatio hπ s.val:B) := by
    apply mul_left_cancel₀ hπ'.ne_zero; rw [mul_uniformizerRatio]
    change (t.val*s.val*t.val⁻¹) • (t.val • π)= (t.val • π)*(t.val • (uniformizerRatio hπ s.val:B))
    rw [←smul_mul',mul_uniformizerRatio,←mul_smul,inv_mul_cancel_right,mul_smul]
  have invariant := DFunLike.congr_fun (ramificationGroupGradedHom_eq (G := G) hπ' hπ hn) w
  rw [ramificationGroupGradedHom_apply,ramificationGroupGradedHom_apply] at invariant
  have delta := (powQuot_mk_eq_mk_iff (maximalIdeal B) _ _).mp
    (congrArg Multiplicative.toAdd invariant)
  change ((uniformizerRatio hπ' w.val:B)-1)-((uniformizerRatio hπ w.val:B)-1)∈ _ at delta
  have aeq : (uniformizerRatio hπ s.val:B)-1=π^n*a := (quotient_exists hπ s).choose_spec
  have beq : (uniformizerRatio hπ w.val:B)-1=π^n*b := (quotient_exists hπ w).choose_spec
  have trans := congrArg (fun x : B => t.val • x) aeq
  simp only [smul_sub,smul_one,smul_mul',
    show t.val • π^n=(t.val • π)^n from
      map_pow (MulSemiringAction.toRingHom G B t.val) π n] at trans
  rw [equiv,trans,beq,←mul_uniformizerRatio hπ t.val,mul_pow] at delta
  let d := (u:B)^n*(t.val • a)-b
  have dv : π^(n+1)∣π^n*d := by
    rw [hπ.maximalIdeal_eq,span_singleton_pow,mem_span_singleton] at delta
    convert delta using 2; dsimp [d,u]; ring
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)] at dv
  have rd : residue B d=0 := (residue_eq_zero_iff _).mpr (by
    rwa [hπ.maximalIdeal_eq,mem_span_singleton])
  have ti := mem_ramificationGroup.mp t.2 a
  have ta : residue B (t.val • a)=residue B a := by
    apply sub_eq_zero.mp; rw [←map_sub,residue_eq_zero_iff]; simpa using ti
  change residue B b=_; rw [val_ramificationGroupZeroResidueHom]; dsimp only [d] at rd
  rw [map_sub,map_mul,map_pow,ta,sub_eq_zero] at rd; exact rd.symm

/-- **Inertia conjugates the nth higher ramification coefficient with tame weight n.**
Let a group $G$ act by ring automorphisms on a discrete valuation ring $B$ with uniformizer
$\pi$, and let $n \ge 1$. Write $G_i$ for the $i$-th ramification group (the elements acting
trivially modulo $\mathfrak m^{i+1}$, where $\mathfrak m$ is the maximal ideal). Then for every
$\sigma \in G_n$ there is $a \in B$ with $\sigma(\pi) = \pi + a\pi^{n+1}$, and the residue of
$a$ does not depend on the choice of $a$; call it $c(\sigma)$. For every $\tau \in G_0$ and
$\sigma \in G_n$, $c(\tau\sigma\tau^{-1}) = \chi(\tau)^n c(\sigma)$, where $\chi(\tau)$ is the
residue of the unit $\tau(\pi)/\pi$ (the tame character `ramificationGroupZeroResidueHom`).

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Theorem 7.58(b) and proof of Corollary 7.59, pp. 130–131. The residue coefficients
are printed; this inertia conjugation formula is derived here. -/
public theorem higher_ramification_coefficient_tame_conjugation {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ramificationGroup G (maximalIdeal B) (n:ℤ) → IsLocalRing.ResidueField B,
      (∀ (σ : ramificationGroup G (maximalIdeal B) (n:ℤ)) a,
        (σ:G) • π-π=π^(n+1)*a → c σ=residue B a) ∧
      (∀ σ : ramificationGroup G (maximalIdeal B) (n:ℤ), ∃ a : B,
        (σ:G) • π-π=π^(n+1)*a ∧ c σ=residue B a) ∧
      ∀ (τ : ramificationGroup G (maximalIdeal B) 0)
        (σ γ : ramificationGroup G (maximalIdeal B) (n:ℤ)),
        (γ:G)=(τ:G)*(σ:G)*(τ:G)⁻¹ →
        c γ=(ramificationGroupZeroResidueHom hπ τ : IsLocalRing.ResidueField B)^n*c σ := by
  let c := fun s : H (B := B) (G := G) n => residue B (coeff hπ s)
  have spec (s : H (B := B) (G := G) n) : s.val • π-π=π^(n+1)*coeff hπ s := by
    rw [←mul_uniformizerRatio hπ s.val,pow_succ];
    have eq : (uniformizerRatio hπ s.val:B)-1=π^n*coeff hπ s := (quotient_exists hπ s).choose_spec
    linear_combination π*eq
  refine ⟨c,?_,fun s => ⟨_,spec s,rfl⟩,?_⟩
  · intro s a ha; exact congrArg (residue B)
      (mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) ((spec s).symm.trans ha))
  · intro τ σ γ hg; have eq : γ=⟨τ.val*σ.val*τ.val⁻¹,Subgroup.Normal.conj_mem _ σ.2 _⟩ :=
      Subtype.ext hg
    exact eq ▸ twist hπ hn τ σ
end Ideal
