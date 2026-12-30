/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.QuaternionPortAction
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The six norm-five ports over the field of order 29

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §4.3.1, Construction 4.27, p. 104, uses normalized integral norm
representations and finite-field fractional linear maps. The numerical ports and branches are
computed here, without invoking a count or spectral theorem for arbitrary primes.
-/

open Finset MathlibExt.Combinatorics.QuaternionPortAction

namespace MathlibExtTest.QuaternionPortAction

/-- **An actual pole and an infinity loop with two ports.** Use $p=5$, $q=29$, and $i=12$
in the field of order 29. There are six normalized labels. The port $(1,0,2,0)$ sends 15
to infinity and infinity to 14; its reverse sends infinity back to 15. Exactly two port
labels fix infinity, so the loop has adjacency multiplicity two, not one.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §4.3.1, Construction 4.27, p. 104, gives the coefficients and
label conditions. These evaluated branches, loop multiplicity and small degree are verified here. -/
public theorem norm_five :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    let i : ZMod 29 := 12
    let u : Quaternion ℤ := ⟨1, 0, 2, 0⟩
    let G := graph 5 i (by decide) (by decide)
    u ∈ ports 5 ∧ (ports 5).card = 6 ∧ mobius (rep i u) (some 15) = none ∧
      mobius (rep i u) none = some 14 ∧ mobius (rep i (star u)) none = some 15 ∧
      G.adjMatrix none none = 2 := by
  intro _ i u G
  have hu : u ∈ ports 5 := (mem_ports_iff ..).mpr (by decide)
  have hc : (ports 5).card = 6 := by decide +kernel
  have forward : mobius (rep i u) (some 15) = none := by
    rw [mobius]; exact ite_eq_left (by decide)
  have inf : mobius (rep i u) none = some 14 := by
    change (if (-2 : ZMod 29) = 0 then none else some (1 / (-2))) = some 14
    rw [ite_eq_right (by decide)]; exact congrArg some ((div_eq_iff (by decide)).mpr (by decide))
  refine ⟨hu, hc, forward, inf, ?_, ?_⟩
  · rw [← forward]; exact undo 5 i (by decide) (by decide) ⟨u, hu⟩ _
  · change ((univ.filter fun t : ports 5 ↦
      portPerm 5 i (by decide) (by decide) t none = none).card : ℝ) = 2
    simp_rw [portPerm_apply]
    have he (t : ports 5) : mobius (rep i t.val) none = none ↔ (rep i t.val) 1 0 = 0 := by
      simp [mobius]
    simp_rw [he]; exact_mod_cast (by decide +kernel :
      (univ.filter fun t : ports 5 ↦ (rep (12 : ZMod 29) t.val) 1 0 = 0).card = 2)

/-- **Six different permutations despite repeated destinations.** Over the field of order 29
with $i=12$, distinct normalized norm-five ports induce distinct permutations of the entire
projective line. This is not a claim that every vertex has six distinct neighbors.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §4.3.1, Construction 4.27, p. 104, gives a port for each normalized
tuple. The absence of projectively equivalent matrices in this example is verified here. -/
public theorem six_permutations :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    Function.Injective (portPerm 5 (12 : ZMod 29) (by decide) (by decide)) := by
  intro _ u v h
  let M (s : ports 5) := rep (12 : ZMod 29) s.val
  have hd (s : ports 5) : (M s).det ≠ 0 := by
    rw [(matrix_laws (12 : ZMod 29) (by decide) s.val).1, ((mem_ports_iff 5 _).mp s.2).1]
    decide
  have he : mobius (M u) = mobius (M v) := funext fun z ↦ by
    simpa only [portPerm_apply] using congrArg (· z) h
  obtain ⟨k, _, hk⟩ := proportional (hd u) (hd v) he
  have tr : ∀ s : ports 5, M s 0 0 + M s 1 1 = 2 := by decide +kernel
  have htr := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod 29) ↦ A 0 0 + A 1 1) hk
  change M v 0 0 + M v 1 1 = k * M u 0 0 + k * M u 1 1 at htr
  rw [← mul_add, tr, tr] at htr
  have hk1 : k = 1 := (mul_left_inj' (by decide : (2 : ZMod 29) ≠ 0)).mp (by simpa using htr.symm)
  rw [hk1, one_smul] at hk
  have sep : ∀ x y : ports 5, M x = M y → x.val.re = y.val.re ∧ x.val.imI = y.val.imI ∧
      x.val.imJ = y.val.imJ ∧ x.val.imK = y.val.imK := by decide +kernel
  obtain ⟨ha, hb, hc, hd⟩ := sep u v hk.symm
  exact Subtype.ext (Quaternion.ext _ _ ha hb hc hd)

end MathlibExtTest.QuaternionPortAction
