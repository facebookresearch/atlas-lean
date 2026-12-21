/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-!
# The punctured cusp chart as a quotient homeomorphism

## References

* J. S. Milne, *Modular Functions and Modular Forms*, v1.31, Example 2.20.
-/

namespace Function.Periodic
open Complex Set Topology

/-- **The translation quotient of a horoball is a punctured disk.**
For a positive integral width $h$, the parameter $q(z)=\exp(2\pi iz/h)$ identifies the
half-plane $\operatorname{Im}(z)>c$ modulo translations by integer multiples of $h$ with
$0<|q|<\exp(-2\pi c/h)$. The equivalence is a homeomorphism for the quotient topology.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31, Example 2.20, p. 35. This is the restriction of the cusp chart before adjoining the cusp. -/
public theorem cusp_translation_quotient_punctured_disk (h : ℕ) (hh : 0 < h) (c : ℝ) :
    let H := {z : ℂ // c < z.im}
    let D := {w : ℂ // w ≠ 0 ∧ ‖w‖ < Real.exp (-2*Real.pi*c/h)}
    ∃ (s : Setoid H) (e : Quotient s ≃ₜ D),
      (∀ z w : H, s.r z w ↔ ∃ n : ℤ, z.val = w.val + n*h) ∧
      ∀ z : H, (e (Quotient.mk s z)).val = qParam h z.val := by
  classical
  intro H D
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let Q : H → D := fun z => ⟨qParam h z.val,qParam_ne_zero (h := (h:ℝ)) z.val,
    (norm_qParam_lt_iff hp c _).mpr z.2⟩
  have cont : Continuous Q :=
    ((continuous_qParam (h := (h:ℝ))).comp continuous_subtype_val).subtype_mk _
  have op : IsOpenMap Q := by
    have ho : IsOpenMap (qParam h) := by
      let a : ℂ := 2*Real.pi*I/h
      have an : a≠0 := by dsimp [a]; exact div_ne_zero two_pi_I_ne_zero hc
      convert Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ a an).isOpenMap using 1
      funext z; dsimp [qParam,a]; ring_nf
    exact (ho.comp (show IsOpen {z:ℂ | c<z.im} from
      isOpen_lt continuous_const Complex.continuous_im).isOpenMap_subtype_val).codRestrict
        (s := {w:ℂ | w ≠ 0 ∧ ‖w‖ < Real.exp (-2*Real.pi*c/h)}) (fun z => (Q z).2)
  have sur : Function.Surjective Q := by
    rintro ⟨w,hw,hr⟩; have he := qParam_right_inv hp.ne' hw
    refine ⟨⟨invQParam h w,(norm_qParam_lt_iff hp c _).mp (by rwa [he])⟩,Subtype.ext he⟩
  let s := Setoid.ker Q
  let f : Quotient s → D := Quotient.lift Q (fun _ _ e => e)
  have hf : Function.Bijective f := by
    constructor
    · intro a b; induction a using Quotient.inductionOn; induction b using Quotient.inductionOn
      intro eqn; exact Quotient.sound (s := s) eqn
    · intro w; obtain ⟨z,rfl⟩ := sur w; exact ⟨Quotient.mk s z,rfl⟩
  let e := Equiv.ofBijective f hf
  have cef : Continuous e := continuous_quot_lift _ cont
  have oef : IsOpenMap e := by
    intro U hU; have ep : e '' U = Q '' (Quotient.mk s ⁻¹' U) := by
      ext w; constructor
      · rintro ⟨u,hu,rfl⟩; obtain ⟨z,rfl⟩ := Quotient.mk_surjective u; exact ⟨z,hu,rfl⟩
      · rintro ⟨z,hz,rfl⟩; exact ⟨Quotient.mk s z,hz,rfl⟩
    rw [ep]; exact op _ (hU.preimage continuous_quotient_mk')
  refine ⟨s,e.toHomeomorphOfContinuousOpen cef oef,?_,fun _ => rfl⟩
  intro z w; change Q z=Q w ↔ _
  rw [Subtype.ext_iff]; change exp _=exp _ ↔ _; rw [Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr; intro n; constructor
  · intro E; push_cast at E; field_simp [hc] at E; linear_combination E
  · rintro E; rw [E]; push_cast; field_simp [hc]

end Function.Periodic
