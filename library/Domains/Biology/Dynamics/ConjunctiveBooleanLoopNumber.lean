/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ConjunctiveBooleanMatrix
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Loop number one for a conjunctive network

There are two different empty-family conventions. The gcd of simple-cycle lengths inside a
cycle-free component is zero. The lcm over *only components containing cycles* is one when
there are none. Thus the latter convention cannot by itself distinguish a primitive graph
from a loopless singleton. Requiring a cycle makes the usual strong-connectivity theorem hold.
-/

@[expose] public section

namespace ConjunctiveBooleanNetwork

open Function Quiver Set

/-- The dependency quiver has one arrow from `j` to `i` if `A i j` is positive, and no such
arrow otherwise. Loops are allowed.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, §1 (dependency graph) and §2.2, Proposition 2.2,
<https://arxiv.org/abs/0805.0275v1>. -/
@[instance_reducible] def dependencyQuiver {ι : Type*} (A : Matrix ι ι ℕ) : Quiver.{0} ι :=
  ⟨fun j i => PLift (0 < A i j)⟩

/-- The gcd of the lengths of nonempty simple directed cycles in the strongly connected
component of `r`. The final repetition of the initial vertex is not counted in the list of
vertices tested for distinctness. With no cycle the gcd is zero.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, Definition 2.4,
<https://arxiv.org/abs/0805.0275v1>. -/
noncomputable def componentLoopNumber {ι : Type*} (A : Matrix ι ι ℕ) (r : ι) : ℕ :=
  letI := dependencyQuiver A
  Nat.setGcd {n | ∃ (v : ι), StronglyConnectedComponent.mk v = StronglyConnectedComponent.mk r ∧
    ∃ p : Path v v, 0 < p.length ∧ p.toList.Nodup ∧ p.length = n}

/-- The lcm of the loop numbers of the components containing a cycle. Each component is
indexed by its vertices; repeated values do not affect an lcm. In particular the empty lcm
is one. This extends the general-graph lcm rule to graphs with no cyclic component, rather
than using the separate value zero for a trivial strongly connected graph.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, Definition 2.4,
<https://arxiv.org/abs/0805.0275v1>; the empty-lcm extension is made explicit here. -/
noncomputable def cyclicComponentLcm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℕ) : ℕ :=
  (Finset.univ.filter fun i => componentLoopNumber A i ≠ 0).lcm (componentLoopNumber A)

private theorem return_lengths_eventually {ι : Type*} (A : Matrix ι ι ℕ) (r : ι)
    (hsc : @IsStronglyConnected ι (dependencyQuiver A)) (hc : componentLoopNumber A r = 1) :
    letI := dependencyQuiver A
    ∃ N, ∀ n ≥ N, ∃ p : Path r r, p.length = n := by
  let := dependencyQuiver A
  let S : AddSubmonoid ℕ := {
    carrier := {n | ∃ p : Path r r, p.length = n}
    zero_mem' := ⟨Path.nil, rfl⟩
    add_mem' := by
      rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p.comp q, Path.length_comp p q⟩ }
  have divides (p : Path r r) : Nat.setGcd (S : Set ℕ) ∣ p.length :=
    Nat.setGcd_dvd_of_mem (s := (S : Set ℕ)) ⟨p, rfl⟩
  have hd : Nat.setGcd (S : Set ℕ) ∣ componentLoopNumber A r := by
    apply Nat.dvd_setGcd_iff.mpr
    rintro _ ⟨v, _, p, _, _, rfl⟩
    obtain ⟨a⟩ := hsc r v
    obtain ⟨b⟩ := hsc v r
    have ab := divides (a.comp b)
    have apb := divides ((a.comp p).comp b)
    simp only [Path.length_comp] at ab apb
    rw [show a.length + p.length + b.length = (a.length + b.length) + p.length by omega] at apb
    exact (Nat.dvd_add_right ab).mp apb
  rw [hc, Nat.dvd_one] at hd
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (S : Set ℕ)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn (hd ▸ one_dvd n)
  rwa [AddSubmonoid.closure_eq] at h

private theorem pow_pos_of_path {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ)
    {i j : ι} : letI := dependencyQuiver A; ∀ p : Path j i, 0 < (A ^ p.length) i j := by
  let := dependencyQuiver A
  intro p
  induction p with
  | nil => simp
  | @cons b c q e ih =>
    rw [Path.length_cons, pow_succ', Matrix.mul_apply, Finset.sum_pos_iff]
    exact ⟨b, Finset.mem_univ _, Nat.mul_pos e.down ih⟩

/-- In a finite strongly connected dependency graph, if the component of a vertex `r` has
simple-cycle length gcd one, some positive power of the dependency matrix is positive in
every entry. Natural entries can record multiplicities without changing the assertion.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, Definition 2.4 and Remark 2.5 (primitivity),
<https://arxiv.org/abs/0805.0275v1>. -/
theorem exists_positive_power_of_componentLoopNumber_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℕ) (r : ι) (hsc : @IsStronglyConnected ι (dependencyQuiver A))
    (hc : componentLoopNumber A r = 1) : ∃ k > 0, ∀ i j, 0 < (A ^ k) i j := by
  classical
  let := dependencyQuiver A
  obtain ⟨N, hN⟩ := return_lengths_eventually A r hsc hc
  let into (i : ι) : Path i r := (hsc i r).some
  let out (i : ι) : Path r i := (hsc r i).some
  let d (ij : ι × ι) := (into ij.1).length + (out ij.2).length
  let k := Finset.univ.sup d + N + 1
  refine ⟨k, by dsimp [k]; omega, fun i j => ?_⟩
  have hb : d (j, i) ≤ Finset.univ.sup d := Finset.le_sup (f := d) (Finset.mem_univ _)
  have enough : N ≤ k - d (j, i) := by dsimp [k]; omega
  obtain ⟨p, hp⟩ := hN _ enough
  have len : (((into j).comp p).comp (out i)).length = k := by
    simp only [Path.length_comp, hp]
    have hle : d (j, i) ≤ k := by dsimp only [k]; omega
    calc
      (into j).length + (k - d (j, i)) + (out i).length = k - d (j, i) + d (j, i) := by
        dsimp only [d]
        omega
      _ = k := Nat.sub_add_cancel hle
  rw [← len]
  exact pow_pos_of_path A _

/-- In a finite strongly connected conjunctive network whose graph contains a nonempty simple
cycle, lcm one for the cyclic components implies that exactly the all-off and all-on states
are periodic and both are fixed. The cycle hypothesis rules out the empty-lcm exception.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, Definition 2.4 and Theorem 3.8, case `c = 1`,
<https://arxiv.org/abs/0805.0275v1>. -/
theorem periodicPts_of_loopNumber_one {ι : Type*} [Fintype ι] (A : Matrix ι ι ℕ)
    (hsc : @IsStronglyConnected ι (dependencyQuiver A))
    (hcycle : letI := dependencyQuiver A
              ∃ (r : ι) (p : Path r r), 0 < p.length ∧ p.toList.Nodup)
    (hc : cyclicComponentLcm A = 1) :
    let f := (rowInputs A).core
    periodicPts f = {∅, univ} ∧ IsFixedPt f ∅ ∧ IsFixedPt f univ := by
  classical
  let := dependencyQuiver A
  obtain ⟨r, p, hp, hsimple⟩ := hcycle
  have dvdlen : componentLoopNumber A r ∣ p.length :=
    Nat.setGcd_dvd_of_mem ⟨r, rfl, p, hp, hsimple, rfl⟩
  have hne : componentLoopNumber A r ≠ 0 := fun hz =>
    hp.ne' (Nat.zero_dvd.mp (hz ▸ dvdlen))
  have hd : componentLoopNumber A r ∣ cyclicComponentLcm A :=
    Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  obtain ⟨k, hk, hpow⟩ := exists_positive_power_of_componentLoopNumber_one A r hsc
    (Nat.dvd_one.mp (hc ▸ hd))
  exact periodicPts_of_positive_power A hk hpow

/-- On the one-vertex graph with no edges, strong connectivity by paths of length zero holds.
Its component gcd is zero, the lcm over cyclic components is one, and the empty conjunction
makes all-on the unique periodic state. In particular all-off is not fixed.

Sources: derived here for empty conjunctions and the empty lcm. Jarrah, Laubenbacher and
Veliz-Cuba, §2 assumes positive in-degree, and Definition 2.4 assigns the trivial strongly
connected graph loop number zero, <https://arxiv.org/abs/0805.0275v1>. -/
theorem loopless_singleton :
    let A := (0 : Matrix Unit Unit ℕ)
    let f := (rowInputs A).core
    @IsStronglyConnected Unit (dependencyQuiver A) ∧ componentLoopNumber A () = 0 ∧
      cyclicComponentLcm A = 1 ∧ periodicPts f = {univ} ∧ ¬ IsFixedPt f ∅ := by
  let A := (0 : Matrix Unit Unit ℕ)
  let := dependencyQuiver A
  have impossiblePath {i : Unit} (p : Path i i) : ¬ 0 < p.length := by
    cases p with
    | nil => simp
    | cons q e => exact False.elim (Nat.not_lt_zero _ e.down)
  have hzero (i : Unit) : componentLoopNumber A i = 0 := by
    apply Nat.setGcd_eq_zero_iff.mpr
    rintro _ ⟨_, _, p, hp, _, _⟩
    exact False.elim (impossiblePath p hp)
  have hconst (X : Set Unit) : (rowInputs A).core X = univ := by ext; simp [rowInputs, A]
  refine ⟨fun i j => ?_, hzero (), ?_, ?_, ?_⟩
  · cases i
    cases j
    exact ⟨Path.nil⟩
  · change cyclicComponentLcm A = 1
    simp only [cyclicComponentLcm, hzero, ne_eq, not_true_eq_false, Finset.filter_false,
      Finset.lcm_empty]
  · ext X
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hX
      obtain ⟨Y, rfl⟩ := periodicPts_subset_range hX
      exact hconst Y
    · rintro rfl
      exact mk_mem_periodicPts Nat.one_pos ((show IsFixedPt (rowInputs A).core univ from
        hconst _).isPeriodicPt 1)
  · intro h
    exact Set.univ_nonempty.ne_empty ((hconst ∅).symm.trans h)

end ConjunctiveBooleanNetwork
