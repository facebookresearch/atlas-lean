/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Fibers of reduction of two by two invertible matrices modulo a prime power

## References

* J. S. Milne, *Modular Functions and Modular Forms*, v1.31, Example 2.23(b,c).
-/

namespace Matrix.GeneralLinearGroup

/-- **Reduction fibers of invertible matrices modulo a prime power.**
Reduction from $\mathrm{GL}_2(\mathbb Z/p^{r+1})$ to $\mathrm{GL}_2(\mathbb F_p)$ is onto.
Each fiber has four independent digits modulo $p^r$: lift each residue to its least
nonnegative representative and add $p$ times the corresponding digit. In particular the
kernel consists of the lifts of the identity, and the total order is
$p^{4r}(p^2-1)(p^2-p)$, also when $r=0$.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, Example 2.23(b,c), p. 38, describes the kernel and computes the orders. The digit equivalence below makes the fibers explicit. -/
public theorem gl_two_prime_power_reduction_fibers (p r : ℕ) [hp : Fact p.Prime] :
    let ρ := ZMod.castHom (dvd_pow_self p (by omega : r+1≠0)) (ZMod p)
    let red := map (n := Fin 2) ρ
    Function.Surjective red ∧
      (∀ g : GL (Fin 2) (ZMod p), ∃ e : (Fin 2 → Fin 2 → Fin (p^r)) ≃ {A // red A=g},
        ∀ t i j, ((e t).val i j).val = (g i j).val + p * (t i j).val) ∧
      Nat.card (GL (Fin 2) (ZMod (p^(r+1)))) = p ^ (4*r) * (p^2-1) * (p^2-p) := by
  classical
  intro ρ red
  let H := GL (Fin 2) (ZMod (p^(r+1)))
  let G := GL (Fin 2) (ZMod p)
  let T := Fin 2 → Fin 2 → Fin (p^r)
  have pp := hp.out.pos
  have hv (x : ZMod (p^(r+1))) : (ρ x).val = x.val % p := by
    nth_rw 1 [←ZMod.natCast_zmod_val x]; rw [map_natCast,ZMod.val_natCast]
  have unit {x : ZMod (p^(r+1))} (h : ρ x≠0) : IsUnit x := by
    rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]; apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm,hp.out.coprime_iff_not_dvd]; intro hd; apply h
    apply ZMod.val_injective p; rw [hv,Nat.mod_eq_zero_of_dvd hd,ZMod.val_zero]
  have fibers (g : G) : ∃ e : T ≃ {A : H // red A=g},
      ∀ t i j, ((e t).val i j).val=(g i j).val+p*(t i j).val := by
    let M (t : T) : Matrix (Fin 2) (Fin 2) (ZMod (p^(r+1))) :=
      fun i j => ((g i j).val+p*(t i j).val : ℕ)
    have digits (t : T) (i j : Fin 2) : (M t i j).val = (g i j).val+p*(t i j).val := by
      apply ZMod.val_natCast_of_lt; rw [pow_succ']; have hb := ZMod.val_lt (g i j)
      nlinarith [Nat.mul_le_mul_left p (t i j).isLt]
    have reduced (t : T) : (M t).map ρ = g.val := by
      ext i j; apply ZMod.val_injective p; change (ρ (M t i j)).val=_
      rw [hv,digits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ZMod.val_lt _)]
    let lift (t : T) : H := mk'' (M t) (unit (by
      rw [RingHom.map_det]; change ((M t).map ρ).det ≠ 0; rw [reduced];
      exact ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero))
    have hl (t : T) : red (lift t)=g := Units.ext (reduced t)
    let encode (a : {A : H // red A=g}) (i j : Fin 2) : Fin (p^r) :=
      ⟨(a.val i j).val / p, (Nat.div_lt_iff_lt_mul pp).mpr (by rw [←pow_succ]; exact ZMod.val_lt _)⟩
    have dg (a : {A : H // red A=g}) (i j : Fin 2) : (a.val i j).val%p=(g i j).val := by
      rw [←hv]; exact congrArg (fun b : G => (b i j).val) a.2
    refine ⟨⟨fun t => ⟨lift t,hl t⟩,encode,?_,?_⟩,digits⟩
    · intro t; funext i j; apply Fin.ext
      change (M t i j).val / p = _
      rw [digits,Nat.add_mul_div_left _ _ pp,Nat.div_eq_of_lt (ZMod.val_lt _),zero_add]
    · intro a; apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext; intro i j
      apply ZMod.val_injective _; change (M (encode a) i j).val=_
      rw [digits,←dg]; exact Nat.mod_add_div _ _
  have sur : Function.Surjective red := fun g => ⟨((fibers g).choose (fun _ _ => 0)).val,
    ((fibers g).choose (fun _ _ => 0)).2⟩
  refine ⟨sur,fibers,?_⟩
  have hf (g : G) : Nat.card {a : H // red a=g}=p^(4*r) := by
    rw [←Nat.card_congr (fibers g).choose]; simp [T,←pow_mul]; ring
  change Nat.card H = _
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv red),Nat.card_sigma]
  change (∑ g : G, Nat.card {a : H // red a=g}) = _; simp_rw [hf]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,←Nat.card_eq_fintype_card]
  rw [Matrix.card_GL_field,Fin.prod_univ_two,ZMod.card]; simp; ring

end Matrix.GeneralLinearGroup
