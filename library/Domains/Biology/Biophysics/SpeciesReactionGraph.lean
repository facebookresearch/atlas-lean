/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Group.Nat.Even

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The species-reaction graph criterion for unique equilibria

`not_hasCapacityForMultipleEquilibria` proves the species-reaction graph criterion for
networks with natural-number stoichiometric coefficients.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.SpeciesReactionGraphWanted

section Networks

/-- A reaction network whose complexes have natural-number coefficients and whose reaction nodes
are reactions or reversible reaction pairs: node `r` has the distinct complexes `lhs r` and
`rhs r` in `ℕ^S`, the reaction `lhs r → rhs r`, and the reverse reaction `rhs r → lhs r` when
`reversible r`. -/
structure SRNetwork (S ρ : Type*) where
  /-- The left complex of each reaction node. -/
  lhs : ρ → S → ℕ
  /-- The right complex of each reaction node. -/
  rhs : ρ → S → ℕ
  /-- Whether the reaction node is a reversible pair. -/
  reversible : ρ → Bool
  /-- The two complexes of a reaction node are distinct. -/
  lhs_ne_rhs : ∀ r, lhs r ≠ rhs r

namespace SRNetwork

variable {S ρ : Type*} (N : SRNetwork S ρ)

/-- For finite species (`[Fintype S]`) and finitely many reaction nodes (`[Fintype ρ]`), the
CFSTR mass-action vector field with flow rate per volume `flow`, feed concentrations `cf`,
forward rate constants `kf` and reverse rate constants `kb`. -/
noncomputable def cfstrField [Fintype S] [Fintype ρ] (flow : ℝ) (cf : S → ℝ) (kf kb : ρ → ℝ)
    (c : S → ℝ) : S → ℝ :=
  fun s => flow * (cf s - c s) + ∑ r, (kf r * (∏ s', c s' ^ N.lhs r s') *
      ((N.rhs r s : ℝ) - N.lhs r s) +
    if N.reversible r then kb r * (∏ s', c s' ^ N.rhs r s') * ((N.lhs r s : ℝ) - N.rhs r s)
    else 0)

/-- For finite species (`[Fintype S]`) and finitely many reaction nodes (`[Fintype ρ]`), the
network has the capacity for multiple positive equilibria in the CFSTR: for some flow rate per
volume `g/V > 0`, some nonnegative feed concentrations and some positive forward and reverse rate
constants, the CFSTR mass-action system has two distinct equilibria with all concentrations
positive. -/
def HasCapacityForMultipleEquilibria [Fintype S] [Fintype ρ] : Prop :=
  ∃ (flow : ℝ) (cf : S → ℝ) (kf kb : ρ → ℝ), 0 < flow ∧ (∀ s, 0 ≤ cf s) ∧
    (∀ r, 0 < kf r) ∧ (∀ r, 0 < kb r) ∧
    ∃ a b : S → ℝ, a ≠ b ∧ (∀ s, 0 < a s) ∧ (∀ s, 0 < b s) ∧
      N.cfstrField flow cf kf kb a = 0 ∧ N.cfstrField flow cf kf kb b = 0

end SRNetwork

end Networks

section SpeciesReactionGraph

namespace SRNetwork

variable {S ρ : Type*} (N : SRNetwork S ρ)

/-- The complex on side `side` of reaction node `r` (`false`: `lhs`, `true`: `rhs`). -/
def complexOn (r : ρ) (side : Bool) : S → ℕ :=
  if side then N.rhs r else N.lhs r

/-- An edge descriptor of the SR graph: species `s`, reaction node `r`, and the side whose
complex would label the edge. Every triple is a descriptor; it describes an actual edge of the SR
graph of a network only when `s` occurs in that complex (`SRNetwork.IsEdge`). -/
structure EdgeDescriptor (S ρ : Type*) where
  /-- The species node. -/
  species : S
  /-- The reaction node. -/
  rxn : ρ
  /-- The side of the reaction node whose complex labels the edge. -/
  side : Bool

/-- The stoichiometric coefficient of an edge descriptor: the coefficient of its species in the
complex on its side. -/
def coeff (e : EdgeDescriptor S ρ) : ℕ :=
  N.complexOn e.rxn e.side e.species

/-- The edge descriptor `e` is an actual edge of the SR graph of `N`: its species occurs in the
complex on its side (positive stoichiometric coefficient). -/
def IsEdge (e : EdgeDescriptor S ρ) : Prop :=
  0 < N.coeff e

/-- A cycle of the SR graph of length `2 (k + 1)`: distinct species `sp i` and distinct reaction
nodes `rx i` for `i = 0, …, k`; the cycle enters `rx i` from `sp i` along the edge labeled by side
`inSide i` and leaves it to `sp (i + 1)` (indices mod `k + 1`) along the edge labeled by side
`outSide i`. Both are actual edges (positive coefficients), and they are different edges. -/
structure Cycle (k : ℕ) where
  /-- The species nodes, in order. -/
  sp : Fin (k + 1) → S
  /-- The reaction nodes, in order. -/
  rx : Fin (k + 1) → ρ
  /-- The label side of the edge entering `rx i`. -/
  inSide : Fin (k + 1) → Bool
  /-- The label side of the edge leaving `rx i`. -/
  outSide : Fin (k + 1) → Bool
  sp_injective : Function.Injective sp
  rx_injective : Function.Injective rx
  in_edge : ∀ i, 0 < N.complexOn (rx i) (inSide i) (sp i)
  out_edge : ∀ i, 0 < N.complexOn (rx i) (outSide i) (sp (i + 1))
  edges_ne : ∀ i, (sp i, inSide i) ≠ (sp (i + 1), outSide i)

variable {N}

namespace Cycle

variable {k : ℕ} (C : N.Cycle k)

/-- The edge entering reaction node `rx i`. -/
def inEdge (i : Fin (k + 1)) : EdgeDescriptor S ρ :=
  ⟨C.sp i, C.rx i, C.inSide i⟩

/-- The edge leaving reaction node `rx i`. -/
def outEdge (i : Fin (k + 1)) : EdgeDescriptor S ρ :=
  ⟨C.sp (i + 1), C.rx i, C.outSide i⟩

/-- The `j`-th edge of the cycle in cyclic order (period `2 (k + 1)`). -/
def edgeAt (j : ℕ) : EdgeDescriptor S ρ :=
  if j % 2 = 0 then C.inEdge ⟨j / 2 % (k + 1), Nat.mod_lt _ k.succ_pos⟩
  else C.outEdge ⟨j / 2 % (k + 1), Nat.mod_lt _ k.succ_pos⟩

/-- The set of edges of the cycle (all actual edges of the SR graph). -/
def edges : Set (EdgeDescriptor S ρ) :=
  Set.range C.inEdge ∪ Set.range C.outEdge

open scoped Classical in
/-- The number of c-pairs: reaction nodes whose two cycle edges carry the same complex label. -/
noncomputable def numCPairs : ℕ :=
  (Finset.univ.filter fun i => C.inSide i = C.outSide i).card

/-- An o-cycle: an odd number of c-pairs. -/
def IsOCycle : Prop :=
  Odd C.numCPairs

/-- An e-cycle: an even number of c-pairs. -/
def IsECycle : Prop :=
  Even C.numCPairs

/-- An s-cycle: alternately multiplying and dividing the stoichiometric coefficients along the
cycle gives `1`. -/
def IsSCycle : Prop :=
  ∏ i, ((N.coeff (C.inEdge i) : ℚ) / N.coeff (C.outEdge i)) = 1

end Cycle

/-- Two cycles have a species-to-reaction intersection: their common edges are nonempty, are not
all the edges of the first cycle, and every maximal run of consecutive common edges along the
first cycle has an odd number of edges (so joins a species node to a reaction node). -/
def STORIntersection {k l : ℕ} (C : N.Cycle k) (D : N.Cycle l) : Prop :=
  (C.edges ∩ D.edges).Nonempty ∧ ¬ C.edges ⊆ D.edges ∧
    ∀ a len : ℕ, 0 < len → (∀ i < len, C.edgeAt (a + i) ∈ D.edges) →
      C.edgeAt (a + 2 * (k + 1) - 1) ∉ D.edges → C.edgeAt (a + len) ∉ D.edges → Odd len

end SRNetwork

end SpeciesReactionGraph

section Helpers

open SRNetwork Matrix

variable {S ρ : Type*}

-- Express each reaction's mass-action difference through the same log concentration ratio.
private noncomputable def expFactor (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

private lemma expFactor_pos (x : ℝ) : 0 < expFactor x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simpa [expFactor, h.ne] using div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr h)) h
  · simp [expFactor]
  · simpa [expFactor, h.ne'] using div_pos
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr h)) h

private lemma expFactor_mul (x : ℝ) : expFactor x * x = Real.exp x - 1 := by
  by_cases hx : x = 0
  · simp [hx, expFactor]
  · simp [expFactor, hx]

private noncomputable def monomialFactor [Fintype S] (b u : S → ℝ) (m : S → ℕ) : ℝ :=
  (∏ s, b s ^ m s) * expFactor (∑ s, (m s : ℝ) * u s)

private lemma monomialFactor_pos [Fintype S] {b u : S → ℝ} (hb : ∀ s, 0 < b s) (m : S → ℕ) :
    0 < monomialFactor b u m :=
  mul_pos (Finset.prod_pos fun s _ => pow_pos (hb s) _) (expFactor_pos _)

private lemma monomial_sub [Fintype S] (b u : S → ℝ) (m : S → ℕ) :
    (∏ s, (b s * Real.exp (u s)) ^ m s) - (∏ s, b s ^ m s) =
      monomialFactor b u m * (∑ s, (m s : ℝ) * u s) := by
  have hprod : (∏ s, (b s * Real.exp (u s)) ^ m s) =
      (∏ s, b s ^ m s) * Real.exp (∑ s, (m s : ℝ) * u s) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul]
    rw [Real.exp_sum]
  rw [hprod, monomialFactor, mul_assoc, expFactor_mul, mul_sub, mul_one]

private noncomputable def stoich (N : SRNetwork S ρ) : Matrix S ρ ℝ :=
  fun s r => (N.lhs r s : ℝ) - N.rhs r s

private noncomputable def weightedComplex (N : SRNetwork S ρ) (f g : ρ → ℝ) :
    Matrix ρ S ℝ :=
  fun r s => f r * (N.lhs r s : ℝ) - g r * (N.rhs r s : ℝ)

private lemma equilibrium_kernel [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : SRNetwork S ρ) {flow : ℝ} {cf : S → ℝ} {kf kb : ρ → ℝ} {a b : S → ℝ}
    (hflow : 0 < flow) (hf : ∀ r, 0 < kf r) (hg : ∀ r, 0 < kb r)
    (hab : a ≠ b) (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s)
    (hea : N.cfstrField flow cf kf kb a = 0) (heb : N.cfstrField flow cf kf kb b = 0) :
    ∃ (d : S → ℝ) (f g : ρ → ℝ), (∀ s, 0 < d s) ∧ (∀ r, 0 < f r) ∧
      (∀ r, 0 ≤ g r) ∧ (diagonal d + stoich N * weightedComplex N f g).det = 0 := by
  let u : S → ℝ := fun s => Real.log (a s / b s)
  let d : S → ℝ := fun s => flow * b s * expFactor (u s)
  let f : ρ → ℝ := fun r => kf r * monomialFactor b u (N.lhs r)
  let g : ρ → ℝ := fun r => if N.reversible r then kb r * monomialFactor b u (N.rhs r) else 0
  have haexp (s : S) : b s * Real.exp (u s) = a s := by
    dsimp [u]
    rw [Real.exp_log (div_pos (ha s) (hb s)), mul_div_cancel₀ _ (hb s).ne']
  have hu : u ≠ 0 := by
    intro he
    apply hab
    funext s
    have hs : u s = 0 := congrFun he s
    simpa [hs] using (haexp s).symm
  refine ⟨d, f, g, fun s => mul_pos (mul_pos hflow (hb s)) (expFactor_pos _),
    fun r => mul_pos (hf r) (monomialFactor_pos hb _), ?_, ?_⟩
  · intro r
    dsimp [g]
    split
    · exact (mul_pos (hg r) (monomialFactor_pos hb _)).le
    · exact le_rfl
  · apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨u, hu, ?_⟩
    funext s
    have hmon (m : S → ℕ) :
        (∏ j, a j ^ m j) - (∏ j, b j ^ m j) =
          monomialFactor b u m * (∑ j, (m j : ℝ) * u j) := by
      simpa only [haexp] using monomial_sub b u m
    have hflowterm : d s * u s = flow * (a s - b s) := by
      rw [← haexp s]
      simp only [d, mul_assoc, expFactor_mul, mul_sub, mul_one]
    have hreact (r : ρ) :
        (weightedComplex N f g).mulVec u r =
          kf r * ((∏ j, a j ^ N.lhs r j) - (∏ j, b j ^ N.lhs r j)) -
            if N.reversible r then
              kb r * ((∏ j, a j ^ N.rhs r j) - (∏ j, b j ^ N.rhs r j)) else 0 := by
      simp only [Matrix.mulVec, dotProduct, weightedComplex, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum, hmon, f, g]
      split <;> simp_all [mul_assoc]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, Matrix.mulVec_diagonal, hflowterm, Pi.zero_apply]
    change flow * (a s - b s) + ∑ r, stoich N s r * (weightedComplex N f g).mulVec u r = 0
    have he := sub_eq_zero.mpr ((congrFun hea s).trans (congrFun heb s).symm)
    simp only [SRNetwork.cfstrField] at he
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib] at he
    have hterm (r : ρ) :
        stoich N s r * (weightedComplex N f g).mulVec u r =
          (kf r * (∏ j, b j ^ N.lhs r j) * ((N.rhs r s : ℝ) - N.lhs r s) +
            if N.reversible r then kb r * (∏ j, b j ^ N.rhs r j) *
              ((N.lhs r s : ℝ) - N.rhs r s) else 0) -
          (kf r * (∏ j, a j ^ N.lhs r j) * ((N.rhs r s : ℝ) - N.lhs r s) +
            if N.reversible r then kb r * (∏ j, a j ^ N.rhs r j) *
              ((N.lhs r s : ℝ) - N.rhs r s) else 0) := by
      rw [hreact]
      dsimp [stoich]
      by_cases hr : N.reversible r = true <;> simp [hr] <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [Finset.sum_sub_distrib] at he
    linarith

open Equiv Equiv.Perm Finset

private noncomputable def supportTerm {I : Type*} [DecidableEq I] [Fintype I]
    (A : Matrix I I ℝ) (p : Perm I) : ℝ :=
  ((sign p : ℤ) : ℝ) * ∏ i ∈ p.supportFinset, A (p i) i

private noncomputable def determinantTerm {I : Type*} [DecidableEq I] [Fintype I]
    (A : Matrix I I ℝ) (p : Perm I) : ℝ :=
  ((sign p : ℤ) : ℝ) * ∏ i, A (p i) i

private lemma supportTerm_mul {I : Type*} [DecidableEq I] [Fintype I]
    (A : Matrix I I ℝ) {p q : Perm I} (h : p.Disjoint q) :
    supportTerm A (p * q) = supportTerm A p * supportTerm A q := by
  have hp (i) (hi : i ∈ p.supportFinset) : (p * q) i = p i := by
    rw [mul_apply, (h i).resolve_left (mem_supportFinset_iff.mp hi)]
  have hq (i) (hi : i ∈ q.supportFinset) : (p * q) i = q i := by
    rw [h.commute.eq, mul_apply, (h i).resolve_right (mem_supportFinset_iff.mp hi)]
  rw [supportTerm, h.supportFinset_mul, prod_union h.disjoint_supportFinset,
    prod_congr rfl (fun i hi => congrArg (fun j => A j i) (hp i hi)),
    prod_congr rfl (fun i hi => congrArg (fun j => A j i) (hq i hi))]
  simp [supportTerm, map_mul]
  ring

private lemma detTerm_eq {I : Type*} [DecidableEq I] [Fintype I]
    (A : Matrix I I ℝ) (p : Perm I) :
    determinantTerm A p = supportTerm A p * ∏ i ∈ p.supportFinsetᶜ, A i i := by
  rw [determinantTerm, ← prod_mul_prod_compl p.supportFinset (fun i => A (p i) i), supportTerm,
    mul_assoc]
  congr 2
  apply prod_congr rfl
  intro i hi
  rw [notMem_supportFinset_iff.mp (mem_compl.mp hi)]

private lemma detTerm_mul {I : Type*} [DecidableEq I] [Fintype I] (A : Matrix I I ℝ)
    {p c : Perm I} (hd : p.Disjoint c) (h1 : ∀ i ∈ c.supportFinset, A i i = 1) :
    determinantTerm A (p * c) = supportTerm A c * determinantTerm A p := by
  have hcomp : (p * c).supportFinsetᶜ = p.supportFinsetᶜ \ c.supportFinset := by
    rw [hd.supportFinset_mul]
    ext i
    simp
  have hsub : c.supportFinset ⊆ p.supportFinsetᶜ := by
    intro i hi
    exact mem_compl.mpr fun hp => Finset.disjoint_left.mp hd.disjoint_supportFinset hp hi
  have hprod : ∏ i ∈ c.supportFinset, A i i = 1 := prod_eq_one h1
  have he : (∏ i ∈ (p * c).supportFinsetᶜ, A i i) = ∏ i ∈ p.supportFinsetᶜ, A i i := by
    rw [hcomp, ← prod_sdiff hsub, hprod, mul_one]
  rw [detTerm_eq, supportTerm_mul A hd, he, detTerm_eq]
  ring

private lemma supportTerm_nonneg {I : Type*} [DecidableEq I] [Fintype I]
    (A : Matrix I I ℝ) (p : Perm I)
    (h : ∀ c ∈ p.cycleFactorsFinset, 0 ≤ supportTerm A c) : 0 ≤ supportTerm A p := by
  induction p using cycle_induction_on with
  | base_one => simp [supportTerm]
  | base_cycles c hc => exact h c (by simp [hc.cycleFactorsFinset_eq_singleton])
  | induction_disjoint c q hd _ ihc ihq =>
    rw [supportTerm_mul A hd]
    rw [hd.cycleFactorsFinset_mul_eq_union] at h
    exact mul_nonneg (ihc fun c hc => h c (mem_union_left _ hc))
      (ihq fun c hc => h c (mem_union_right _ hc))

private lemma disjoint_iff_fixed {I : Type*} [DecidableEq I] [Fintype I] (p c : Perm I) :
    p.Disjoint c ↔ ∀ i ∈ c.supportFinset, p i = i := by
  constructor
  · exact fun h i hi => (h i).resolve_right (mem_supportFinset_iff.mp hi)
  · intro h i
    exact (em (c i = i)).elim Or.inr fun hn => Or.inl (h i (mem_supportFinset_iff.mpr hn))

private lemma det_nonneg_of_negative_cycles {I : Type*} [DecidableEq I] [Fintype I]
    (A : Matrix I I ℝ) (hdiag : ∀ i, 0 ≤ A i i)
    (hbal : ∀ c : Perm I, c.IsCycle → supportTerm A c < 0 →
      supportTerm A c = -1 ∧ ∀ i ∈ c.supportFinset, A i i = 1)
    (hdis : ∀ c q : Perm I, c.IsCycle → q.IsCycle →
      supportTerm A c < 0 → supportTerm A q < 0 → c ≠ q → c.Disjoint q) :
    0 ≤ A.det := by
  classical
  -- A negative cycle can be removed from a term that contains it, or inserted
  -- when the term fixes all its vertices.
  let active (p : Perm I) : Finset (Perm I) :=
    univ.filter fun c => c.IsCycle ∧ supportTerm A c < 0 ∧
      (c ∈ p.cycleFactorsFinset ∨ p.Disjoint c)
  have mem_active (p c : Perm I) : c ∈ active p ↔ c.IsCycle ∧ supportTerm A c < 0 ∧
      (c ∈ p.cycleFactorsFinset ∨ p.Disjoint c) := by simp [active]
  have add_cycle (p c : Perm I) (hc : c.IsCycle) (hn : supportTerm A c < 0)
      (hd : p.Disjoint c) : c ∈ (p * c).cycleFactorsFinset ∧ active (p * c) = active p := by
    have hmem : c ∈ (p * c).cycleFactorsFinset := by
      rw [hd.cycleFactorsFinset_mul_eq_union, hc.cycleFactorsFinset_eq_singleton]
      simp
    refine ⟨hmem, ?_⟩
    ext q
    by_cases he : q = c
    · subst q
      exact iff_of_true ((mem_active _ _).mpr ⟨hc, hn, Or.inl hmem⟩)
        ((mem_active _ _).mpr ⟨hc, hn, Or.inr hd⟩)
    rw [mem_active, mem_active]
    by_cases hq : q.IsCycle ∧ supportTerm A q < 0
    · have hdq := hdis q c hq.1 hc hq.2 hn he
      have heq (i) (hi : i ∈ q.supportFinset) : (p * c) i = p i := by
        rw [mul_apply, (hdq i).resolve_left (mem_supportFinset_iff.mp hi)]
      simp only [mem_cycleFactorsFinset_iff, disjoint_iff_fixed, hq.1, hq.2, true_and]
      exact or_congr (forall₂_congr fun i hi => by rw [heq i hi])
        (forall₂_congr fun i hi => by rw [heq i hi])
    · aesop
  let U := (univ : Finset (Perm I)).filter fun p => (active p).Nonempty
  let pick (t : Finset (Perm I)) := if h : t.Nonempty then h.choose else 1
  let chooseCycle (p : Perm I) := pick (active p)
  let toggle (p : Perm I) :=
    let c := chooseCycle p
    if c ∈ p.cycleFactorsFinset then p * c⁻¹ else p * c
  have toggle_spec (p : Perm I) (hp : p ∈ U) :
      active (toggle p) = active p ∧ toggle (toggle p) = p ∧
        determinantTerm A (toggle p) = -determinantTerm A p := by
    have hp' : (active p).Nonempty := (mem_filter.mp hp).2
    let c := chooseCycle p
    have cm : c ∈ active p := by simpa [c, chooseCycle, pick, hp'] using hp'.choose_spec
    obtain ⟨hc, hn, hmove⟩ := (mem_active _ _).mp cm
    obtain ⟨hb, h1⟩ := hbal c hc hn
    by_cases hmem : c ∈ p.cycleFactorsFinset
    · let q := p * c⁻¹
      have hadd : q * c = p := by simp [q, mul_assoc]
      have hd : q.Disjoint c := disjoint_mul_inv_of_mem_cycleFactorsFinset hmem
      obtain ⟨_, haa⟩ := add_cycle q c hc hn hd
      rw [hadd] at haa
      have hq : toggle p = q := by simp [toggle, ← show c = chooseCycle p from rfl, q, hmem]
      have hch : chooseCycle q = c := congrArg pick haa.symm
      have hnot : c ∉ q.cycleFactorsFinset := by
        simp [q, cycleFactorsFinset_mul_inv_mem_eq_sdiff hmem]
      refine ⟨hq ▸ haa.symm, ?_, ?_⟩
      · simp [hq, toggle, hch, hnot, hadd]
      · rw [hq]
        have he := detTerm_mul A hd h1
        rw [hadd, hb, neg_one_mul] at he
        linarith
    · have hd := hmove.resolve_left hmem
      let q := p * c
      obtain ⟨hqm, haa⟩ := add_cycle p c hc hn hd
      have hq : toggle p = q := by simp [toggle, q, c, hmem]
      have hch : chooseCycle q = c := congrArg pick haa
      refine ⟨hq ▸ haa, ?_, ?_⟩
      · simp [hq, toggle, hch, hqm, q, mul_assoc]
      · rw [hq, detTerm_mul A hd h1, hb, neg_one_mul]
  have hz : ∑ p ∈ U, determinantTerm A p = 0 := by
    apply sum_involution (fun p _ => toggle p)
    · intro p hp
      rw [(toggle_spec p hp).2.2, add_neg_cancel]
    · intro p hp hn he
      have hh := (toggle_spec p hp).2.2
      rw [he] at hh
      exact hn (by linarith)
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, (toggle_spec p hp).1.symm ▸ (mem_filter.mp hp).2⟩
    · exact fun p hp => (toggle_spec p hp).2.1
  rw [Matrix.det_apply', show (∑ p : Perm I, ((sign p : ℤ) : ℝ) * ∏ i, A (p i) i) =
    ∑ p : Perm I, determinantTerm A p from rfl]
  rw [← sum_sdiff (subset_univ U), hz, add_zero]
  apply sum_nonneg
  intro p hp
  rw [detTerm_eq]
  refine mul_nonneg (supportTerm_nonneg A p ?_) (prod_nonneg fun i _ => hdiag i)
  intro c hc
  apply le_of_not_gt
  intro hn
  exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,
    ⟨c, (mem_active _ _).mpr ⟨(mem_cycleFactorsFinset_iff.mp hc).1, hn, Or.inl hc⟩⟩⟩)

private lemma equal_parallel_coeff {N : SRNetwork S ρ}
    (h1 : ∀ k (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle) (r : ρ) (s : S)
    (hl : 0 < N.lhs r s) (hr : 0 < N.rhs r s) : N.lhs r s = N.rhs r s := by
  let C : N.Cycle 0 :=
    { sp := fun _ => s
      rx := fun _ => r
      inSide := fun _ => false
      outSide := fun _ => true
      sp_injective := fun i j _ => Fin.ext (by omega)
      rx_injective := fun i j _ => Fin.ext (by omega)
      in_edge := fun _ => hl
      out_edge := fun _ => hr
      edges_ne := by simp }
  have hp : C.numCPairs = 0 := by simp [C, Cycle.numCPairs]
  have hs := (h1 0 C).resolve_left (by simp [Cycle.IsOCycle, hp])
  change (∏ _ : Fin 1, (N.lhs r s : ℚ) / N.rhs r s) = 1 at hs
  rw [Fin.prod_univ_one] at hs
  have hr' : (N.rhs r s : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  exact_mod_cast (div_eq_one_iff_eq hr').mp hs

-- A nonzero determinant monomial chooses one reference edge at each matched reaction.
private structure Matching {I : Type*} (N : SRNetwork S ρ) where
  sp : I ↪ S
  rx : I ↪ ρ
  side : I → Bool
  positive : ∀ i, 0 < N.complexOn (rx i) (side i) (sp i)

private abbrev Matching.entry {I : Type*} {N : SRNetwork S ρ} (M : Matching (I := I) N)
    (i j : I) (b : Bool) : ℕ := N.complexOn (M.rx j) b (M.sp i)

private def Matching.edge {I : Type*} {N : SRNetwork S ρ} (M : Matching (I := I) N)
    (i j : I) (b : Bool) : EdgeDescriptor S ρ := ⟨M.sp i, M.rx j, b⟩

private lemma Matching.edge_eq {I : Type*} {N : SRNetwork S ρ} (M : Matching (I := I) N)
    {i j i' j' : I} {b b' : Bool} (h : M.edge i j b = M.edge i' j' b') :
    i = i' ∧ j = j' ∧ b = b' :=
  ⟨M.sp.injective (congrArg EdgeDescriptor.species h),
    M.rx.injective (congrArg EdgeDescriptor.rxn h), congrArg EdgeDescriptor.side h⟩

private noncomputable def Matching.matrix {I : Type*} {N : SRNetwork S ρ}
    (M : Matching (I := I) N) : Matrix I I ℝ :=
  fun i j => ((M.entry i j (M.side j) : ℝ) - M.entry i j (!(M.side j))) /
    M.entry j j (M.side j)

private def Matching.outSide {I : Type*} {N : SRNetwork S ρ} (M : Matching (I := I) N)
    (i j : I) : Bool := if M.entry i j false = 0 then true else false

private lemma Matching.entry_of_ne_zero {I : Type*} {N : SRNetwork S ρ}
    (M : Matching (I := I) N) (h1 : ∀ k (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle)
    {i j : I} (hn : M.matrix i j ≠ 0) :
    0 < M.entry i j (M.outSide i j) ∧ M.entry i j (!(M.outSide i j)) = 0 := by
  have hne : M.entry i j false ≠ M.entry i j true := by
    intro he
    apply hn
    unfold Matching.matrix
    cases M.side j <;> simp_all
  by_cases hl : M.entry i j false = 0
  · have hr : M.entry i j true ≠ 0 := fun h => hne (hl.trans h.symm)
    simpa [Matching.outSide, hl] using Nat.pos_of_ne_zero hr
  · have hr : M.entry i j true = 0 := by
      by_contra hn'
      exact hne (equal_parallel_coeff h1 (M.rx j) (M.sp i)
        (Nat.pos_of_ne_zero hl) (Nat.pos_of_ne_zero hn'))
    simp [Matching.outSide, hl, hr, Nat.pos_of_ne_zero hl]

private lemma Matching.diagonal_eq {I : Type*} {N : SRNetwork S ρ}
    (M : Matching (I := I) N) (h1 : ∀ k (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle) (i : I) :
    M.matrix i i = if M.entry i i (!(M.side i)) = 0 then 1 else 0 := by
  have hp : (M.entry i i (M.side i) : ℝ) ≠ 0 := by exact_mod_cast (M.positive i).ne'
  by_cases hz : M.entry i i (!(M.side i)) = 0
  · simp [Matching.matrix, hz, hp]
  · have he : M.entry i i (M.side i) = M.entry i i (!(M.side i)) := by
      have hpos := M.positive i
      have hpos' : 0 < N.complexOn (M.rx i) (!(M.side i)) (M.sp i) :=
        Nat.pos_of_ne_zero hz
      cases h : M.side i
      · exact equal_parallel_coeff h1 _ _ (by simpa [h, complexOn] using hpos)
          (by simpa [h, complexOn] using hpos')
      · exact (equal_parallel_coeff h1 _ _ (by simpa [h, complexOn] using hpos')
          (by simpa [h, complexOn] using hpos)).symm
    simp [Matching.matrix, hz, he]

private structure AlternatingCycle {I : Type*} {N : SRNetwork S ρ}
    (M : Matching (I := I) N) (k : ℕ) where
  cycle : N.Cycle k
  index : Fin (k + 1) → I
  in_eq : ∀ i, cycle.inEdge i = M.edge (index i) (index i) (M.side (index i))
  out_eq : ∀ i, cycle.outEdge i = M.edge (index (i + 1)) (index i) (cycle.outSide i)

private lemma Cycle.in_ne_out {N : SRNetwork S ρ} {k : ℕ} (C : N.Cycle k) (i : Fin (k + 1)) :
    C.inEdge i ≠ C.outEdge i := by
  intro he
  exact C.edges_ne i (congrArg (fun e => (e.species, e.side)) he)

private lemma AlternatingCycle.in_ne_out {I : Type*} {N : SRNetwork S ρ}
    {M : Matching (I := I) N} {k l : ℕ} (C : AlternatingCycle M k) (D : AlternatingCycle M l)
    (i : Fin (k + 1)) (j : Fin (l + 1)) : C.cycle.inEdge i ≠ D.cycle.outEdge j := by
  intro he
  have heq := M.edge_eq ((C.in_eq i).symm.trans (he.trans (D.out_eq j)))
  have hin : D.cycle.inEdge j = C.cycle.inEdge i := by rw [D.in_eq, C.in_eq, heq.2.1]
  exact Cycle.in_ne_out D.cycle j (hin.trans he)

private lemma AlternatingCycle.in_mem {I : Type*} {N : SRNetwork S ρ}
    {M : Matching (I := I) N} {k l : ℕ} (C : AlternatingCycle M k) (D : AlternatingCycle M l)
    (i : Fin (k + 1)) (j : Fin (l + 1)) (h : C.index i = D.index j) :
    C.cycle.inEdge i ∈ D.cycle.edges := by
  left
  exact ⟨j, by rw [D.in_eq, C.in_eq, h]⟩

private lemma AlternatingCycle.out_mem {I : Type*} {N : SRNetwork S ρ}
    {M : Matching (I := I) N} {k l : ℕ} (C : AlternatingCycle M k) (D : AlternatingCycle M l)
    {i : Fin (k + 1)} (h : C.cycle.outEdge i ∈ D.cycle.edges) :
    ∃ j : Fin (l + 1), C.index i = D.index j ∧ C.index (i + 1) = D.index (j + 1) := by
  rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact (D.in_ne_out C j i hj).elim
  · have he := M.edge_eq ((C.out_eq i).symm.trans (hj.symm.trans (D.out_eq j)))
    exact ⟨j, he.2.1, he.1⟩

private lemma AlternatingCycle.stor {I : Type*} {N : SRNetwork S ρ}
    {M : Matching (I := I) N} {k l : ℕ} (C : AlternatingCycle M k) (D : AlternatingCycle M l)
    (hcommon : ∃ i j, C.index i = D.index j) (hproper : ¬ C.cycle.edges ⊆ D.cycle.edges) :
    STORIntersection C.cycle D.cycle := by
  obtain ⟨i, j, hij⟩ := hcommon
  refine ⟨⟨C.cycle.inEdge i, Or.inl ⟨i, rfl⟩, C.in_mem D i j hij⟩, hproper, ?_⟩
  have heven (t : ℕ) :
      C.cycle.edgeAt (2 * t) = C.cycle.inEdge ⟨t % (k + 1), Nat.mod_lt _ k.succ_pos⟩ := by
    simp [Cycle.edgeAt, Nat.mul_comm]
  have hodd (t : ℕ) :
      C.cycle.edgeAt (2 * t + 1) = C.cycle.outEdge ⟨t % (k + 1), Nat.mod_lt _ k.succ_pos⟩ := by
    simp only [Cycle.edgeAt, show (2 * t + 1) % 2 ≠ 0 by omega, ite_false,
      show (2 * t + 1) / 2 = t by omega]
  intro a len hlen hrun hprev hnext
  -- A common outgoing edge forces both adjoining incoming edges to be common.
  have ha : a % 2 = 0 := by
    by_contra hn
    have hstart := hrun 0 hlen
    rw [Nat.add_zero, show a = 2 * (a / 2) + 1 by omega, hodd] at hstart
    obtain ⟨j, hj, _⟩ := C.out_mem D hstart
    have he : a + 2 * (k + 1) - 1 = 2 * (a / 2 + (k + 1)) := by omega
    apply hprev
    rw [he, heven]
    simpa using C.in_mem D _ j hj
  have hb : (a + len - 1) % 2 = 0 := by
    by_contra hn
    have he : a + (len - 1) = 2 * ((a + len - 1) / 2) + 1 := by omega
    have hlast := hrun (len - 1) (by omega)
    rw [he, hodd] at hlast
    obtain ⟨j, _, hj⟩ := C.out_mem D hlast
    have he' : a + len = 2 * ((a + len - 1) / 2 + 1) := by omega
    apply hnext
    rw [he', heven]
    have hi (t : ℕ) :
        (⟨t % (k + 1), Nat.mod_lt _ k.succ_pos⟩ : Fin (k + 1)) + 1 =
          ⟨(t + 1) % (k + 1), Nat.mod_lt _ k.succ_pos⟩ := by
      apply Fin.ext
      simp [Fin.val_add]
    rw [← hi]
    exact C.in_mem D _ _ hj
  exact ⟨len / 2, by omega⟩

private structure CycleOrbit {I : Type*} [DecidableEq I] [Fintype I] (p : Perm I) where
  length : ℕ
  enumerate : Fin (length + 1) ≃ p.supportFinset
  next : ∀ i, (enumerate (i + 1)).val = p (enumerate i).val

private noncomputable def cycleOrbit {I : Type*} [DecidableEq I] [Fintype I]
    {p : Perm I} (hc : p.IsCycle) : CycleOrbit p := by
  classical
  let a := hc.nonempty_supportFinset.choose
  have ha : a ∈ p.supportFinset := hc.nonempty_supportFinset.choose_spec
  have hcycle : p.IsCycleOn (p.supportFinset : Set I) := by
    simpa only [coe_supportFinset_eq_support] using hc.isCycleOn
  let k := p.supportFinset.card - 1
  have hcard : k + 1 = p.supportFinset.card := by
    have := hc.two_le_card_supportFinset
    omega
  let f : Fin (k + 1) → p.supportFinset := fun i => ⟨(p ^ i.val) a, pow_apply_mem_supportFinset.mpr ha⟩
  have hfi : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hcycle.injOn_pow_apply ha (hcard ▸ i.isLt) (hcard ▸ j.isLt)
      (congrArg Subtype.val hij)
  have hfs : Function.Surjective f := by
    intro i
    obtain ⟨n, hn, hi⟩ := hcycle.exists_pow_eq ha i.prop
    exact ⟨⟨n, hcard.symm ▸ hn⟩, Subtype.ext hi⟩
  refine ⟨k, Equiv.ofBijective f ⟨hfi, hfs⟩, ?_⟩
  intro i
  change (p ^ (i + 1).val) a = p ((p ^ i.val) a)
  have hval : (i + 1).val = (i.val + 1) % (k + 1) := by
    have hk : 1 < k + 1 := by rw [hcard]; exact hc.two_le_card_supportFinset
    rw [Fin.val_add, Fin.val_one']
    exact congrArg (fun n => (i.val + n) % (k + 1)) (Nat.mod_eq_of_lt hk)
  have he : (i.val + 1) % (k + 1) = (i.val + 1) % p.supportFinset.card :=
    congrArg (fun n => (i.val + 1) % n) hcard
  rw [hval, he]
  change _ = (p * p ^ i.val) a
  rw [← pow_succ', hcycle.pow_apply_eq_pow_apply ha]
  exact Nat.mod_modEq _ _

private noncomputable def Matching.permCycle {I : Type*} [DecidableEq I] [Fintype I]
    {N : SRNetwork S ρ} (M : Matching (I := I) N)
    (h1 : ∀ k (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle)
    {p : Perm I} (E : CycleOrbit p) (hn : ∀ i ∈ p.supportFinset, M.matrix (p i) i ≠ 0) :
    AlternatingCycle M E.length := by
  let f : Fin (E.length + 1) → I := fun i => (E.enumerate i).val
  let b : Fin (E.length + 1) → Bool := fun i => M.outSide (f (i + 1)) (f i)
  have hf : Function.Injective f := Subtype.val_injective.comp E.enumerate.injective
  have hp (i) : f i ∈ p.supportFinset := (E.enumerate i).prop
  have hstep (i) : f (i + 1) = p (f i) := E.next i
  refine ⟨⟨fun i => M.sp (f i), fun i => M.rx (f i), fun i => M.side (f i), b,
    M.sp.injective.comp hf, M.rx.injective.comp hf, fun i => M.positive (f i), ?_, ?_⟩,
    f, fun _ => rfl, fun _ => rfl⟩
  · intro i
    exact (M.entry_of_ne_zero h1 (hstep i ▸ hn (f i) (hp i))).1
  · intro i hi
    have he := M.sp.injective (congrArg Prod.fst hi)
    exact mem_supportFinset_iff.mp (hp i) ((hstep i).symm.trans he.symm)

private def Matching.parallelCycle {I : Type*} {N : SRNetwork S ρ}
    (M : Matching (I := I) N) (i : I) (h : 0 < M.entry i i (!(M.side i))) :
    AlternatingCycle M 0 :=
  ⟨⟨fun _ => M.sp i, fun _ => M.rx i, fun _ => M.side i, fun _ => !(M.side i),
    fun j k _ => Fin.ext (by omega), fun j k _ => Fin.ext (by omega), fun _ => M.positive i,
    fun _ => h, by intro j; cases M.side i <;> simp⟩, fun _ => i, fun _ => rfl, fun _ => rfl⟩

private lemma Matching.permCycle_term {I : Type*} [DecidableEq I] [Fintype I]
    {N : SRNetwork S ρ} (M : Matching (I := I) N)
    (h1 : ∀ k (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle)
    {p : Perm I} (hc : p.IsCycle) (E : CycleOrbit p)
    (hn : ∀ i ∈ p.supportFinset, M.matrix (p i) i ≠ 0) :
    let C := (M.permCycle h1 E hn).cycle
    supportTerm M.matrix p = -((-1 : ℝ) ^ C.numCPairs) *
      ∏ i, ((N.coeff (C.outEdge i) : ℝ) / N.coeff (C.inEdge i)) := by
  classical
  let C := (M.permCycle h1 E hn).cycle
  let ratio (i : Fin (E.length + 1)) : ℝ :=
    (N.coeff (C.outEdge i) : ℝ) / N.coeff (C.inEdge i)
  let sg (i : Fin (E.length + 1)) : ℝ :=
    if C.inSide i = C.outSide i then -1 else 1
  have hpar (i) :
      -M.matrix (p (E.enumerate i).val) (E.enumerate i).val = sg i * ratio i := by
    let j := (E.enumerate i).val
    rw [← E.next i]
    let t := (E.enumerate (i + 1)).val
    have hnt : M.matrix t j ≠ 0 := by
      simpa [t, j, E.next] using hn (E.enumerate i).val (E.enumerate i).prop
    obtain ⟨_, hz⟩ := M.entry_of_ne_zero h1 hnt
    change -M.matrix t j =
      (if M.side j = M.outSide t j then -1 else 1) *
        ((M.entry t j (M.outSide t j) : ℝ) / M.entry j j (M.side j))
    unfold Matching.matrix
    cases hi : M.side j <;> cases ho : M.outSide t j <;>
      simp_all <;> ring
  have hprod : (∏ j ∈ p.supportFinset, -M.matrix (p j) j) = ∏ i, sg i * ratio i := by
    rw [← prod_coe_sort]
    refine Fintype.prod_equiv E.enumerate.symm _ _ ?_
    intro j
    simpa using hpar (E.enumerate.symm j)
  have hsg : (∏ i, sg i) = (-1 : ℝ) ^ C.numCPairs := by
    simp [sg, Finset.prod_ite, Cycle.numCPairs]
  change supportTerm M.matrix p = -((-1 : ℝ) ^ C.numCPairs) * ∏ i, ratio i
  rw [Finset.prod_mul_distrib, hsg] at hprod
  have he : ((↑(↑(-(-1 : ℤˣ) ^ p.supportFinset.card) : ℤ)) : ℝ) =
      -((-1 : ℝ) ^ p.supportFinset.card) := by simp
  calc
    supportTerm M.matrix p = -(∏ i ∈ p.supportFinset, -M.matrix (p i) i) := by
      rw [supportTerm, hc.sign, he, Finset.prod_neg, neg_mul]
    _ = _ := by rw [hprod, neg_mul]

private lemma Matching.negative_perm_cycle {I : Type*} [DecidableEq I] [Fintype I]
    {N : SRNetwork S ρ} (M : Matching (I := I) N)
    (h1 : ∀ k (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle)
    {p : Perm I} (hc : p.IsCycle) (E : CycleOrbit p)
    (hn : ∀ i ∈ p.supportFinset, M.matrix (p i) i ≠ 0)
    (hneg : supportTerm M.matrix p < 0) :
    (M.permCycle h1 E hn).cycle.IsECycle ∧ supportTerm M.matrix p = -1 := by
  classical
  let C := (M.permCycle h1 E hn).cycle
  have hterm := M.permCycle_term h1 hc E hn
  change supportTerm M.matrix p = -((-1 : ℝ) ^ C.numCPairs) *
    ∏ i, ((N.coeff (C.outEdge i) : ℝ) / N.coeff (C.inEdge i)) at hterm
  have hpos : 0 < ∏ i, ((N.coeff (C.outEdge i) : ℝ) / N.coeff (C.inEdge i)) :=
    prod_pos fun i _ => div_pos (by exact_mod_cast C.out_edge i) (by exact_mod_cast C.in_edge i)
  have he : C.IsECycle := by
    rcases Nat.even_or_odd C.numCPairs with h | h
    · exact h
    · rw [hterm, h.neg_one_pow, neg_neg, one_mul] at hneg
      exact (not_lt_of_ge hpos.le hneg).elim
  have hs : C.IsSCycle := (h1 E.length C).resolve_left (Nat.not_odd_iff_even.mpr he)
  have hr : ∏ i, ((N.coeff (C.outEdge i) : ℚ) / N.coeff (C.inEdge i)) = 1 := by
    change (∏ i, ((N.coeff (C.inEdge i) : ℚ) / N.coeff (C.outEdge i))) = 1 at hs
    calc
      _ = (∏ i, ((N.coeff (C.inEdge i) : ℚ) / N.coeff (C.outEdge i)))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        exact prod_congr rfl fun i _ => (inv_div _ _).symm
      _ = 1 := by rw [hs, inv_one]
  refine ⟨he, ?_⟩
  have hr' := congrArg (Rat.castHom ℝ) hr
  simp only [map_prod, map_div₀, map_natCast, map_one] at hr'
  rw [hterm, Even.neg_one_pow he, hr', mul_one]

private lemma Matching.term_entries_ne_zero {I : Type*} [DecidableEq I] [Fintype I]
    {N : SRNetwork S ρ} (M : Matching (I := I) N) {p : Perm I}
    (hneg : supportTerm M.matrix p < 0) (i : I) (hi : i ∈ p.supportFinset) :
    M.matrix (p i) i ≠ 0 := by
  intro he
  rw [supportTerm, prod_eq_zero (f := fun j => M.matrix (p j) j) hi he, mul_zero] at hneg
  exact (lt_irrefl 0) hneg

private lemma Matching.det_nonneg {I : Type*} [DecidableEq I] [Fintype I]
    {N : SRNetwork S ρ} (M : Matching (I := I) N)
    (h1 : ∀ k (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle)
    (h2 : ∀ k l (C : N.Cycle k) (D : N.Cycle l), C.IsECycle → D.IsECycle →
      ¬ STORIntersection C D) : 0 ≤ M.matrix.det := by
  classical
  apply det_nonneg_of_negative_cycles
  · intro i
    rw [M.diagonal_eq h1]
    split <;> norm_num
  · intro p hp hneg
    let E := cycleOrbit hp
    let C := M.permCycle h1 E (M.term_entries_ne_zero hneg)
    obtain ⟨he, ht⟩ := M.negative_perm_cycle h1 hp E (M.term_entries_ne_zero hneg) hneg
    refine ⟨ht, ?_⟩
    intro i hi
    rw [M.diagonal_eq h1]
    by_contra hn
    have hpos : 0 < M.entry i i (!(M.side i)) := Nat.pos_of_ne_zero fun hz => hn (ite_eq_left hz)
    let D := M.parallelCycle i hpos
    have hd : D.cycle.IsECycle := by
      have hz : D.cycle.numCPairs = 0 := by
        cases h : M.side i <;> simp [D, Matching.parallelCycle, Cycle.numCPairs, h]
      simp [Cycle.IsECycle, hz]
    have hcommon : ∃ a b, D.index a = C.index b := by
      obtain ⟨b, hb⟩ := E.enumerate.surjective ⟨i, hi⟩
      exact ⟨0, b, (congrArg Subtype.val hb).symm⟩
    have hnsub : ¬ D.cycle.edges ⊆ C.cycle.edges := by
      intro hsub
      obtain ⟨b, hb, hb'⟩ := D.out_mem C (i := 0) (hsub (Or.inr ⟨0, rfl⟩))
      have hstep : C.index (b + 1) = p (C.index b) := E.next b
      have hm : p (C.index b) ≠ C.index b := mem_supportFinset_iff.mp (E.enumerate b).prop
      exact hm (hstep.symm.trans (hb'.symm.trans hb))
    exact h2 0 E.length D.cycle C.cycle hd he (D.stor C hcommon hnsub)
  · intro p q hp hq hnp hnq hpq
    rw [disjoint_iff_disjoint_supportFinset, Finset.disjoint_left]
    intro i hip hiq
    let E := cycleOrbit hp
    let F := cycleOrbit hq
    let C := M.permCycle h1 E (M.term_entries_ne_zero hnp)
    let D := M.permCycle h1 F (M.term_entries_ne_zero hnq)
    have hc := (M.negative_perm_cycle h1 hp E (M.term_entries_ne_zero hnp) hnp).1
    have hd := (M.negative_perm_cycle h1 hq F (M.term_entries_ne_zero hnq) hnq).1
    have hcommon : ∃ a b, C.index a = D.index b := by
      obtain ⟨a, ha⟩ := E.enumerate.surjective ⟨i, hip⟩
      obtain ⟨b, hb⟩ := F.enumerate.surjective ⟨i, hiq⟩
      exact ⟨a, b, (congrArg Subtype.val ha).trans (congrArg Subtype.val hb).symm⟩
    have hnsub : ¬ C.cycle.edges ⊆ D.cycle.edges := by
      intro hsub
      have hstep (x) (hx : x ∈ p.supportFinset) : x ∈ q.supportFinset ∧ p x = q x := by
        obtain ⟨a, ha⟩ := E.enumerate.surjective ⟨x, hx⟩
        obtain ⟨b, hb, hb'⟩ := C.out_mem D (i := a) (hsub (Or.inr ⟨a, rfl⟩))
        have hea : C.index a = x := congrArg Subtype.val ha
        have heb : D.index b = x := hb.symm.trans hea
        refine ⟨heb ▸ (F.enumerate b).prop, ?_⟩
        calc
          p x = C.index (a + 1) := by rw [← hea]; exact (E.next a).symm
          _ = D.index (b + 1) := hb'
          _ = q x := by rw [← heb]; exact F.next b
      exact hpq (hp.supportFinset_congr hq (fun x hx => (hstep x hx).1)
        (fun x hx => (hstep x hx).2))
    exact h2 E.length F.length C.cycle D.cycle hc hd (C.stor D hcommon hnsub)

private def sideSign (b : Bool) : ℝ := if b then -1 else 1

private lemma det_minor_product_nonneg {I : Type*} [DecidableEq I] [Fintype I]
    (N : SRNetwork S ρ) (sp : I ↪ S) (rx : I ↪ ρ) (f g : ρ → ℝ)
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (h1 : ∀ k (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle)
    (h2 : ∀ k l (C : N.Cycle k) (D : N.Cycle l), C.IsECycle → D.IsECycle →
      ¬ STORIntersection C D) :
    0 ≤ ((stoich N).submatrix sp rx).det * ((weightedComplex N f g).submatrix rx sp).det := by
  classical
  let A := (stoich N).submatrix sp rx
  let B := (weightedComplex N f g).submatrix rx sp
  let rate (j : I) (b : Bool) := if b then g (rx j) else f (rx j)
  let entry (i j : I) (b : Bool) : ℝ := N.complexOn (rx j) b (sp i)
  let w (i j : I) (b : Bool) := rate j b * sideSign b * entry i j b
  have hb (i j : I) : Bᵀ i j = ∑ b : Bool, w i j b := by
    simp [B, weightedComplex, w, rate, sideSign, entry, complexOn]
    ring
  change 0 ≤ A.det * B.det
  rw [← det_transpose B, det_apply' Bᵀ]
  simp_rw [hb, Fintype.prod_sum, Finset.mul_sum]
  apply sum_nonneg
  intro p _
  apply sum_nonneg
  intro side _
  by_cases hzero : ∃ j, entry (p j) j (side j) = 0
  · obtain ⟨j, hj⟩ := hzero
    rw [prod_eq_zero (f := fun i => w (p i) i (side i)) (mem_univ j) (by simp [w, hj]),
      mul_zero, mul_zero]
  · let M : Matching (I := I) N :=
      ⟨p.toEmbedding.trans sp, rx, side, fun j => by
        have hn : entry (p j) j (side j) ≠ 0 := fun h => hzero ⟨j, h⟩
        exact Nat.pos_of_ne_zero fun h => hn (by
          change N.complexOn (rx j) (side j) (sp (p j)) = 0 at h
          simp [entry, h])⟩
    let coeff (j : I) := entry (p j) j (side j)
    have hcoeff (j : I) : 0 < coeff j := by
      change 0 < (M.entry j j (M.side j) : ℝ)
      exact_mod_cast M.positive j
    -- Divide each column by its reference coefficient and orient it by the chosen side.
    have hmat : (Matrix.of fun i j => coeff j * M.matrix i j) =
        Matrix.of fun i j => sideSign (side j) * (A.submatrix p id) i j := by
      ext i j
      change coeff j * M.matrix i j =
        sideSign (side j) * ((N.lhs (rx j) (sp (p i)) : ℝ) - N.rhs (rx j) (sp (p i)))
      have hprod : coeff j * M.matrix i j =
          (M.entry i j (side j) : ℝ) - M.entry i j (!(side j)) := by
        unfold Matching.matrix
        exact mul_div_cancel₀ _ (hcoeff j).ne'
      rw [hprod]
      cases side j <;> simp [M, Matching.entry, complexOn, sideSign]
    have hdet := congrArg Matrix.det hmat
    rw [det_mul_row, det_mul_row, det_permute] at hdet
    have hr (i : I) : 0 ≤ rate i (side i) := by
      cases side i <;> simp [rate, hf, hg]
    have hprod : (∏ i, w (p i) i (side i)) =
        (∏ i, rate i (side i)) * (∏ i, sideSign (side i)) * ∏ i, coeff i := by
      simp only [w, coeff, Finset.prod_mul_distrib]
    have he : A.det * (((sign p : ℤ) : ℝ) * ∏ i, w (p i) i (side i)) =
        ((∏ i, rate i (side i)) * (∏ i, coeff i)) * ((∏ i, coeff i) * M.matrix.det) := by
      rw [hprod, hdet]
      ring
    rw [he]
    exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hr i)
      (prod_nonneg fun i _ => (hcoeff i).le))
      (mul_nonneg (prod_nonneg fun i _ => (hcoeff i).le) (M.det_nonneg h1 h2))

private lemma principal_det_nonneg {I : Type*} [DecidableEq I] [Fintype I] [Fintype ρ]
    (N : SRNetwork S ρ) (sp : I ↪ S) (f g : ρ → ℝ)
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (h1 : ∀ k (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle)
    (h2 : ∀ k l (C : N.Cycle k) (D : N.Cycle l), C.IsECycle → D.IsECycle →
      ¬ STORIntersection C D) :
    0 ≤ ((stoich N * weightedComplex N f g).submatrix sp sp).det := by
  classical
  let A := (stoich N).submatrix sp id
  let B := (weightedComplex N f g).submatrix id sp
  have hmat : (stoich N * weightedComplex N f g).submatrix sp sp = A * B := by
    ext i j
    rfl
  rw [hmat]
  let a (r : I → ρ) := (A.submatrix id r).det
  let t (r : I → ρ) := a r * ∏ i, B (r i) i
  have hexp : (A * B).det = ∑ r : I → ρ, t r := by
    rw [det_apply']
    have hent (p : Perm I) (i : I) : (A * B) (p i) i =
        ∑ j, A (p i) j * B j i := Matrix.mul_apply
    simp_rw [hent, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [t, a, det_apply', submatrix_apply, id_eq, Finset.sum_mul, mul_assoc]
  have hperm (p : Perm I) : (∑ r : I → ρ, t (r ∘ p)) = (A * B).det := by
    rw [hexp]
    exact Fintype.sum_equiv (Equiv.arrowCongr p.symm (Equiv.refl ρ)) _ _ fun _ => rfl
  have hp (r : I → ρ) (p : Perm I) :
      t (r ∘ p) = a r * (((sign p : ℤ) : ℝ) * ∏ i, B (r (p i)) i) := by
    have he : A.submatrix id (r ∘ p) = (A.submatrix id r).submatrix id p := rfl
    simp only [t, Function.comp_apply, a, he, det_permute']
    ring
  -- Average over all orders of the chosen reaction indices to obtain the second minor.
  have havg : (∑ _ : Perm I, (A * B).det) =
      ∑ r : I → ρ, a r * (B.submatrix r id).det := by
    calc
      _ = ∑ p : Perm I, ∑ r : I → ρ, t (r ∘ p) :=
        sum_congr rfl fun p _ => (hperm p).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro r _
        rw [det_apply', Finset.mul_sum]
        exact sum_congr rfl fun p _ => hp r p
  have hs : 0 ≤ ∑ r : I → ρ, a r * (B.submatrix r id).det := by
    apply sum_nonneg
    intro r _
    by_cases hr : Function.Injective r
    · exact det_minor_product_nonneg N sp ⟨r, hr⟩ f g hf hg h1 h2
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hr
      have hz : a r = 0 := det_zero_of_column_eq hne (fun k => by simp [hij])
      simp [hz]
  rw [← havg, Finset.sum_const, nsmul_eq_mul] at hs
  have hcard : 0 < ((univ : Finset (Perm I)).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨(1 : Perm I), mem_univ _⟩
  exact nonneg_of_mul_nonneg_right hs hcard

private lemma det_outflow_pos [DecidableEq S] [Fintype S] (A : Matrix S S ℝ) (d : S → ℝ)
    (hd : ∀ s, 0 < d s)
    (hA : ∀ t : Finset S, 0 ≤ (A.submatrix (Subtype.val : t → S) Subtype.val).det) :
    0 < (diagonal d + A).det := by
  classical
  let coeff (t : Finset S) (i : S) := if i ∈ t then 1 else d i
  have hmat (t : Finset S) :
      Matrix.of (t.piecewise A.row (diagonal d).row) = Matrix.of fun i j =>
        coeff t i * (Matrix.of (t.piecewise A.row (1 : Matrix S S ℝ).row)) i j := by
    ext i j
    by_cases h : i ∈ t
    · simp [coeff, Finset.piecewise, h]
    · by_cases he : i = j
      · subst j
        simp [coeff, Finset.piecewise, h]
      · simp [coeff, Finset.piecewise, h, Matrix.one_apply_ne he, Matrix.diagonal_apply_ne _ he]
  rw [add_comm]
  have hsum := (detRowAlternating (n := S) (R := ℝ)).map_add_univ
    (fun i j => A i j) (fun i j => diagonal d i j)
  change (A + diagonal d).det = ∑ t : Finset S,
    (Matrix.of (t.piecewise A.row (diagonal d).row)).det at hsum
  rw [hsum]
  simp_rw [hmat, det_mul_column, det_piecewise_one_eq_submatrix_det]
  have hp (t : Finset S) : 0 < ∏ i, coeff t i :=
    prod_pos fun i _ => by simpa [coeff] using (show 0 < if i ∈ t then (1 : ℝ) else d i by
      split <;> first | exact zero_lt_one | exact hd i)
  refine sum_pos' (fun t _ => mul_nonneg (hp t).le (hA t)) ⟨∅, mem_univ _, ?_⟩
  simpa using hp ∅

end Helpers

section Theorem

open SRNetwork

-- The frozen declaration supplies the decidable equality used in the determinant proof.
set_option linter.unusedDecidableInType false in
/-- **Species-reaction graph theorem for natural-number coefficients** (the case of
natural-number coefficients of Craciun–Feinberg 2006, Theorem 1.1). Let `N` be a network whose
complexes have natural-number coefficients, with finitely many species and reaction nodes. If in
the SR graph of `N` (i) each cycle is an o-cycle or an s-cycle and (ii) no two e-cycles have a
species-to-reaction intersection, then `N`, taken with mass-action kinetics in a CFSTR, does not
have the capacity for multiple positive equilibria.

Source: G. Craciun, M. Feinberg, SIAM J. Appl. Math. 66 (2006) 1321–1338, Theorem 1.1. -/
public theorem not_hasCapacityForMultipleEquilibria {S ρ : Type*} [Fintype S] [DecidableEq S]
    [Fintype ρ] (N : SRNetwork S ρ)
    (h1 : ∀ (k : ℕ) (C : N.Cycle k), C.IsOCycle ∨ C.IsSCycle)
    (h2 : ∀ (k l : ℕ) (C : N.Cycle k) (D : N.Cycle l), C.IsECycle → D.IsECycle →
      ¬ STORIntersection C D) :
    ¬ N.HasCapacityForMultipleEquilibria
    := by
  rintro ⟨flow, cf, kf, kb, hflow, _, hf, hg, a, b, hab, ha, hb, hea, heb⟩
  obtain ⟨d, f, g, hd, hf', hg', hz⟩ :=
    equilibrium_kernel N hflow hf hg hab ha hb hea heb
  have hp := det_outflow_pos (stoich N * weightedComplex N f g) d hd
    (fun t => principal_det_nonneg N (Function.Embedding.subtype (· ∈ t)) f g
      (fun r => (hf' r).le) hg' h1 h2)
  exact hp.ne' hz

end Theorem

end WantedExt.Biology.Biophysics.SpeciesReactionGraphWanted
