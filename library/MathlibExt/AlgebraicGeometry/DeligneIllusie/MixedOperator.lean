/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.FlagMultiplication

/-!
# Gluing divided differentials on flags

The degree-one operator has a vertical part given by the local divided
differential and a horizontal part given by the difference of lifts.
On a basis open the difference operator is a homotopy to ordinary
multiplication by the chosen closed form. This identity ensures the two
parts together take cycles to cycles on every open.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie.Raw

open _root_.AlgebraicGeometry PrimeFieldDeRham FrobeniusGeometry
open KaehlerDifferential ExteriorAlgebra

attribute [local instance] sectionAlgebra

variable {p : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p}
    {S : LiftedBasis p X} {U V T : X.left.Opens} {q n : ℕ}

def shift (hU : U ∈ S.opens) (ω : OneForms X U) (z : Raw S U) : Raw S U
  | _, _, .single h i => S.change hU h i ω • head h i z
  | _, _, .cons h i f => scale (S.change hU h i ω) (tail h i z) _ _ f

def mix (ω : OneForms X U) (z : Raw S U) : Raw S U
  | _, _, .single h i => ι _ ((S.lift _ h).zeta (pull X i ω)) * head h i z
  | _, _, .cons h i f =>
    (shift h (pull X i ω) (restrict i z) -
      wedge ((S.lift _ h).zeta (pull X i ω)) (tail h i z)) _ _ f

variable (hU : U ∈ S.opens) (hV : V ∈ S.opens) (i : V ≤ U)
    (ω η : OneForms X U) (z y : Raw S U) (a : sections X U)

theorem head_shift : head hV i (shift hU ω z) = S.change hU hV i ω • head hV i z := rfl

theorem tail_shift :
    tail hV i (shift hU ω z) = scale (S.change hU hV i ω) (tail hV i z) := rfl

theorem head_mix :
    head hV i (mix ω z) = ι _ ((S.lift V hV).zeta (pull X i ω)) * head hV i z := rfl

theorem tail_mix :
    tail hV i (mix ω z) = shift hV (pull X i ω) (restrict i z) -
      wedge ((S.lift V hV).zeta (pull X i ω)) (tail hV i z) := rfl

theorem restrict_shift :
    restrict i (shift hU ω z) =
      shift hV (pull X i ω) (restrict i z) + scale (S.change hU hV i ω) (restrict i z) := by
  apply ext
  · intro T hT j
    rw [head_restrict, head_shift, S.cocycle (hV := hV) i j, add_smul, map_add,
      head_shift, head_scale, head_restrict]
  · intro T hT j
    rw [tail_restrict, tail_shift, S.cocycle (hV := hV) i j, add_scale, map_add,
      tail_shift, tail_scale, tail_restrict]

theorem restrict_mix : restrict i (mix ω z) = mix (pull X i ω) (restrict i z) := by
  apply ext <;> intros <;> simp only [head_restrict, tail_restrict, head_mix, tail_mix,
    pull_pull, restrict_restrict]

theorem delta_shift :
    delta (shift hU ω z) =
      mix ω z - wedge ((S.lift U hU).zeta ω) z + shift hU ω (delta z) := by
  apply ext
  · intro V hV i
    rw [head_delta, head_shift, deRham_smul, S.differential, map_sub, sub_mul, map_add,
      map_sub, head_mix, head_wedge, head_shift, head_delta]
  · intro V hV i
    rw [tail_delta, restrict_shift hU hV, head_shift, ← scale_aug, tail_shift, delta_scale,
      S.differential, sub_wedge, map_add, map_sub, tail_mix, tail_wedge, tail_shift,
      tail_delta, scale_sub, scale_sub]
    abel

theorem delta_mix : delta (mix ω z) = -mix ω (delta z) := by
  apply ext
  · intro V hV i
    rw [head_delta, head_mix, deRham_mul, Lift.zeta_closed, zero_mul, zero_add,
      map_neg, head_mix, head_delta, ← neg_mul]
    exact congrArg (· * _) (CliffordAlgebra.involute_ι (Q := 0) _)
  · intro V hV i
    rw [tail_delta, restrict_mix, head_mix, ← wedge_aug, tail_mix, delta_sub, delta_shift,
      delta_wedge _ _ (Lift.zeta_closed _ _), map_neg, tail_mix, restrict_delta,
      tail_delta, wedge_sub, wedge_sub]
    abel

theorem shift_mem (hz : z ∈ space S U n) : shift hU ω z ∈ space S U n := by
  cases n with
  | zero =>
    apply mem_zero
    · intro V hV i
      exact Submodule.smul_mem _ _ (head_mem hV i hz)
    · intro V hV i
      rw [tail_shift, tail_vanish hV i hz]
      funext T q f; simp [scale]
  | succ n =>
    apply mem_succ
    · intro V hV i
      exact Submodule.smul_mem _ _ (head_mem hV i hz)
    · intro V hV i
      rw [tail_shift]
      exact scale_mem _ _ (tail_mem hV i hz)

theorem mix_mem (hz : z ∈ space S U n) : mix ω z ∈ space S U (n + 1) := by
  apply mem_succ
  · intro V hV i
    rw [head_mix, Nat.add_comm n]
    exact mul_mem_exteriorPower (ι_mem_exteriorPower _) (head_mem hV i hz)
  · intro V hV i
    rw [tail_mix]
    refine Submodule.sub_mem _ (shift_mem _ _ _ (restrict_mem i hz)) ?_
    cases n with
    | zero =>
      rw [tail_vanish hV i hz]
      have : ∀ w : OneForms X V, wedge w (0 : Raw S V) = 0 := by
        intro w; funext T q f; simp [wedge]
      rw [this]; exact Submodule.zero_mem _
    | succ n => exact wedge_mem _ _ (tail_mem hV i hz)

theorem shift_add : shift hU ω (z + y) = shift hU ω z + shift hU ω y := by
  apply ext <;> intros <;> simp only [map_add, head_shift, tail_shift,
    smul_add, scale_add]

theorem add_shift : shift hU (ω + η) z = shift hU ω z + shift hU η z := by
  apply ext <;> intros <;> simp only [map_add, head_shift, tail_shift,
    add_smul, add_scale]

theorem smul_shift : shift hU (a • ω) z = a • shift hU ω z := by
  apply ext
  · intros; rw [head_shift, LiftedBasis.change_smul, mul_smul, head_smul, head_shift]
  · intros; rw [tail_shift, LiftedBasis.change_smul, pow_scale, tail_smul, tail_shift]

theorem shift_smul : shift hU ω (a • z) = a • shift hU ω z := by
  apply ext
  · intros; rw [head_shift, head_smul, head_smul, head_shift, smul_comm]
  · intros; rw [tail_shift, tail_smul, tail_smul, tail_shift, scale_smul]

theorem mix_add : mix ω (z + y) = mix ω z + mix ω y := by
  apply ext
  · intros; rw [head_mix, map_add, mul_add, map_add, head_mix, head_mix]
  · intros; simp only [tail_mix, map_add, shift_add, wedge_add]; abel

theorem add_mix : mix (ω + η) z = mix ω z + mix η z := by
  apply ext
  · intros; simp only [head_mix, map_add, add_mul]
  · intros; simp only [tail_mix, map_add, add_shift, add_wedge]; abel

theorem smul_mix : mix (a • ω) z = a • mix ω z := by
  apply ext
  · intros
    rw [head_mix, LinearMap.map_smulₛₗ, Lift.zeta_smul, map_smul, smul_mul_assoc,
      head_smul, head_mix]
  · intros
    rw [tail_mix, LinearMap.map_smulₛₗ, smul_shift, Lift.zeta_smul, pow_wedge,
      tail_smul, tail_mix, smul_sub]

theorem mix_smul : mix ω (a • z) = a • mix ω z := by
  apply ext
  · intros; rw [head_mix, head_smul, mul_smul_comm, head_smul, head_mix]
  · intros
    rw [tail_mix, restrict_smul, shift_smul, tail_smul, wedge_smul, tail_smul, tail_mix, smul_sub]

end MathlibExt.AlgebraicGeometry.DeligneIllusie.Raw
