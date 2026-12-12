/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicSquareLattice
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.OnsagerFormula

/-!

# The free energy limit on the periodic square lattice

## i. Overview

The free energy density `log Z_L(β) / L²` of the Ising model on the periodic `L × L` square
lattice (`PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicSquareLattice`) converges, for
every real `β`, to Onsager's pressure at `|β|`.

For `L > 2` the periodic lattice is the torus graph `onsTorusGraph L`: its edges are exactly the
right and upward bonds, each counted once, so the free energy density is the finite-volume pressure
of that graph and Onsager's formula `ons_free_energy` applies for `β ≥ 0`. For `β < 0`, the
checkerboard gauge, which flips the spins on the sites with odd coordinate sum, reverses the sign
of every bond except the `2L` bonds that wrap around the torus. Hence `log Z_L(-β)` and
`log Z_L(β)` differ by at most `4 |β| L`, which is negligible against `L²`.

## ii. Key results

- `finiteIsingFreeEnergy_eq_ons_pressureFinite` : for `L > 2`, the free energy density is the
  finite-volume pressure of the torus graph
- `abs_log_isingPartitionFunction_neg_sub_le` : `|log Z_L(-β) - log Z_L(β)| ≤ 4 |β| L`
- `tendsto_finiteIsingFreeEnergySeq` : the free energy densities converge to `ons_pressure |β|`

## iii. Table of contents

- A. The torus edges as right and upward bonds
- B. The checkerboard gauge
- C. The thermodynamic limit

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. 65 (1944) 117-149

-/

@[expose] public section

open Filter
open scoped Topology

namespace StatMech.Onsager.SquareLattice

/-! ## A. The torus edges as right and upward bonds -/

private lemma one_ne_zero_of_two_lt (L : ℕ) [Fact (2 < L)] : (1 : ZMod L) ≠ 0 := by
  have hL : 2 < L := Fact.out
  exact mt (ZMod.one_eq_zero_iff (n := L)).mp (by omega)

private lemma two_ne_zero_of_two_lt (L : ℕ) [Fact (2 < L)] : (2 : ZMod L) ≠ 0 := by
  have hL : 2 < L := Fact.out
  apply ZMod.val_pos.mp
  simpa only [ZMod.val_ofNat_of_lt hL] using (two_pos : 0 < (2 : ℕ))

private lemma rightEdge_mem (L : ℕ) [Fact (2 < L)] (p : ZMod L × ZMod L) :
    s(p, rightNeighbour p) ∈ (onsTorusGraph L).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  change onsTorusAdj L _ _
  exact Or.inr ⟨rfl, Or.inr (by simp [rightNeighbour])⟩

private lemma upEdge_mem (L : ℕ) [Fact (2 < L)] (p : ZMod L × ZMod L) :
    s(p, upNeighbour p) ∈ (onsTorusGraph L).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  change onsTorusAdj L _ _
  exact Or.inl ⟨rfl, Or.inr (by simp [upNeighbour])⟩

private lemma rightEdge_injective (L : ℕ) [Fact (2 < L)] :
    Function.Injective fun p : ZMod L × ZMod L => s(p, rightNeighbour p) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have e1 : p.1 = q.1 + 1 := congrArg Prod.fst h1
    have e2 : p.1 + 1 = q.1 := congrArg Prod.fst h2
    exact two_ne_zero_of_two_lt L (by linear_combination e2 - e1)

private lemma upEdge_injective (L : ℕ) [Fact (2 < L)] :
    Function.Injective fun p : ZMod L × ZMod L => s(p, upNeighbour p) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have e1 : p.2 = q.2 + 1 := congrArg Prod.snd h1
    have e2 : p.2 + 1 = q.2 := congrArg Prod.snd h2
    exact two_ne_zero_of_two_lt L (by linear_combination e2 - e1)

private lemma rightEdge_ne_upEdge (L : ℕ) [Fact (2 < L)] (p q : ZMod L × ZMod L) :
    s(p, rightNeighbour p) ≠ s(q, upNeighbour q) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : p.1 = q.1 := congrArg Prod.fst h1
    have e2 : p.1 + 1 = (upNeighbour q).1 := congrArg Prod.fst h2
    change p.1 + 1 = q.1 at e2
    exact one_ne_zero_of_two_lt L (by linear_combination e2 - e1)
  · have e1 : p.1 = (upNeighbour q).1 := congrArg Prod.fst h1
    change p.1 = q.1 at e1
    have e2 : p.1 + 1 = q.1 := congrArg Prod.fst h2
    exact one_ne_zero_of_two_lt L (by linear_combination e2 - e1)

/-- For `L > 2`, the sum of the bond variables over the edges of the torus graph is the sum over
the right bonds plus the sum over the upward bonds. -/
private lemma sum_edgeFinset_bond (L : ℕ) [Fact (2 < L)] (s : ZMod L × ZMod L → Bool) :
    ∑ e ∈ (onsTorusGraph L).edgeFinset, Ising.bond s e =
      ∑ p, Ising.spin s p * Ising.spin s (rightNeighbour p) +
        ∑ p, Ising.spin s p * Ising.spin s (upNeighbour p) := by
  set R : Finset (Sym2 (ZMod L × ZMod L)) :=
    Finset.univ.image fun p => s(p, rightNeighbour p) with hR
  set U : Finset (Sym2 (ZMod L × ZMod L)) :=
    Finset.univ.image fun p => s(p, upNeighbour p) with hU
  have hdisj : Disjoint R U := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp he'
    exact rightEdge_ne_upEdge L p q hq.symm
  have hcardR : R.card = L ^ 2 := by
    rw [hR, Finset.card_image_of_injective _ (rightEdge_injective L), Finset.card_univ,
      onsTorus_card_verts]
  have hcardU : U.card = L ^ 2 := by
    rw [hU, Finset.card_image_of_injective _ (upEdge_injective L), Finset.card_univ,
      onsTorus_card_verts]
  have hsub : R ∪ U ⊆ (onsTorusGraph L).edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp he
      exact rightEdge_mem L p
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp he
      exact upEdge_mem L p
  have heq : R ∪ U = (onsTorusGraph L).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [onsTorus_card_edges, Finset.card_union_of_disjoint hdisj, hcardR, hcardU]
    omega
  rw [← heq, Finset.sum_union hdisj, hR, hU,
    Finset.sum_image fun x _ y _ h => rightEdge_injective L h,
    Finset.sum_image fun x _ y _ h => upEdge_injective L h]
  rfl

/-- For an integer $L > 2$ and real $\beta$, the free energy density of the periodic $L \times L$
square lattice equals the finite-volume pressure `ons_pressureFinite` of the torus graph
`onsTorusGraph L` at $\beta$. -/
lemma finiteIsingFreeEnergy_eq_ons_pressureFinite (L : ℕ) [Fact (2 < L)] (β : ℝ) :
    finiteIsingFreeEnergy L β = ons_pressureFinite (onsTorusGraph L) β := by
  have hZ : isingPartitionFunction L β = ons_Z (onsTorusGraph L) β := by
    unfold isingPartitionFunction ons_Z Ising.isingZ Ising.isingWeight Ising.hamiltonian
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [sum_edgeFinset_bond]
    simp only [isingEnergy, zero_mul, sub_zero]
    rfl
  unfold finiteIsingFreeEnergy ons_pressureFinite
  rw [hZ, onsTorus_card_verts, Nat.cast_pow]

/-! ## B. The checkerboard gauge -/

/-- **Checkerboard colour.** The colour of a site `(i, j)` of the periodic `L × L` lattice is
`true` when `i + j` is odd, with `i` and `j` read as integers in `[0, L)`. -/
private def checker {L : ℕ} [NeZero L] (p : IsingSite L) : Bool :=
  decide ((p.1.val + p.2.val) % 2 = 1)

/-- **Checkerboard gauge.** The involution of spin configurations that flips the spins on the
sites of odd colour. -/
private def gauge (L : ℕ) [NeZero L] : (IsingSite L → Bool) ≃ (IsingSite L → Bool) where
  toFun σ p := xor (σ p) (checker p)
  invFun σ p := xor (σ p) (checker p)
  left_inv σ := by funext p; simp
  right_inv σ := by funext p; simp

private lemma abs_bond_gauge_add_le {L : ℕ} [NeZero L] (σ : IsingSite L → Bool)
    (p q : IsingSite L) :
    |spinValue (gauge L σ p) * spinValue (gauge L σ q) + spinValue (σ p) * spinValue (σ q)| ≤
      if checker q = !checker p then 0 else 2 := by
  simp only [gauge, Equiv.coe_fn_mk]
  cases σ p <;> cases σ q <;> cases checker p <;> cases checker q <;> norm_num [spinValue]

private lemma checker_rightNeighbour {L : ℕ} [NeZero L] (p : IsingSite L)
    (hp : p.1.val ≠ L - 1) : checker (rightNeighbour p) = !checker p := by
  have hlt := ZMod.val_lt p.1
  have hL1 : L ≠ 1 := by intro h; apply hp; omega
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' hL1
  have hval : (p.1 + 1).val = p.1.val + 1 := by
    rw [ZMod.val_add_of_lt (by rw [h1]; omega), h1]
  unfold checker rightNeighbour
  simp only [hval]
  by_cases h : (p.1.val + p.2.val) % 2 = 1
  · have h' : ¬ (p.1.val + 1 + p.2.val) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (p.1.val + 1 + p.2.val) % 2 = 1 := by omega
    simp [h, h']

private lemma checker_upNeighbour {L : ℕ} [NeZero L] (p : IsingSite L)
    (hp : p.2.val ≠ L - 1) : checker (upNeighbour p) = !checker p := by
  have hlt := ZMod.val_lt p.2
  have hL1 : L ≠ 1 := by intro h; apply hp; omega
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' hL1
  have hval : (p.2 + 1).val = p.2.val + 1 := by
    rw [ZMod.val_add_of_lt (by rw [h1]; omega), h1]
  unfold checker upNeighbour
  simp only [hval]
  by_cases h : (p.1.val + p.2.val) % 2 = 1
  · have h' : ¬ (p.1.val + (p.2.val + 1)) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (p.1.val + (p.2.val + 1)) % 2 = 1 := by omega
    simp [h, h']

private lemma abs_rightBond_gauge_add_le {L : ℕ} [NeZero L] (σ : IsingSite L → Bool)
    (p : IsingSite L) :
    |spinValue (gauge L σ p) * spinValue (gauge L σ (rightNeighbour p)) +
        spinValue (σ p) * spinValue (σ (rightNeighbour p))| ≤
      if p.1.val = L - 1 then 2 else 0 := by
  refine (abs_bond_gauge_add_le σ p _).trans ?_
  by_cases hp : p.1.val = L - 1
  · split_ifs <;> norm_num
  · simp [hp, checker_rightNeighbour p hp]

private lemma abs_upBond_gauge_add_le {L : ℕ} [NeZero L] (σ : IsingSite L → Bool)
    (p : IsingSite L) :
    |spinValue (gauge L σ p) * spinValue (gauge L σ (upNeighbour p)) +
        spinValue (σ p) * spinValue (σ (upNeighbour p))| ≤
      if p.2.val = L - 1 then 2 else 0 := by
  refine (abs_bond_gauge_add_le σ p _).trans ?_
  by_cases hp : p.2.val = L - 1
  · split_ifs <;> norm_num
  · simp [hp, checker_upNeighbour p hp]

private lemma val_eq_sub_one_iff {L : ℕ} [NeZero L] (i : ZMod L) :
    i.val = L - 1 ↔ i = ((L - 1 : ℕ) : ZMod L) := by
  have hL := NeZero.pos L
  constructor
  · intro h
    apply ZMod.val_injective L
    rw [h, ZMod.val_cast_of_lt (by omega)]
  · intro h
    rw [h, ZMod.val_cast_of_lt (by omega)]

private lemma sum_ite_fst_val_eq (L : ℕ) [NeZero L] :
    ∑ p : IsingSite L, (if p.1.val = L - 1 then (2 : ℝ) else 0) = 2 * L := by
  simp only [val_eq_sub_one_iff]
  rw [Fintype.sum_prod_type_right]
  simp [mul_comm]

private lemma sum_ite_snd_val_eq (L : ℕ) [NeZero L] :
    ∑ p : IsingSite L, (if p.2.val = L - 1 then (2 : ℝ) else 0) = 2 * L := by
  simp only [val_eq_sub_one_iff]
  rw [Fintype.sum_prod_type]
  simp [mul_comm]

/-- The checkerboard gauge reverses the energy up to the `2L` wrap-around bonds. -/
private lemma abs_isingEnergy_gauge_add_le (L : ℕ) [NeZero L] (σ : IsingSite L → Bool) :
    |isingEnergy L (gauge L σ) + isingEnergy L σ| ≤ 4 * L := by
  have h : isingEnergy L (gauge L σ) + isingEnergy L σ =
      -((∑ p, (spinValue (gauge L σ p) * spinValue (gauge L σ (rightNeighbour p)) +
            spinValue (σ p) * spinValue (σ (rightNeighbour p)))) +
        ∑ p, (spinValue (gauge L σ p) * spinValue (gauge L σ (upNeighbour p)) +
            spinValue (σ p) * spinValue (σ (upNeighbour p)))) := by
    unfold isingEnergy
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  rw [h, abs_neg]
  refine (abs_add_le _ _).trans <|
    (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans <|
    (add_le_add (Finset.sum_le_sum fun p _ => abs_rightBond_gauge_add_le σ p)
      (Finset.sum_le_sum fun p _ => abs_upBond_gauge_add_le σ p)).trans ?_
  rw [sum_ite_fst_val_eq, sum_ite_snd_val_eq]
  linarith

private lemma isingPartitionFunction_pos (L : ℕ) [NeZero L] (β : ℝ) :
    0 < isingPartitionFunction L β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma isingPartitionFunction_neg_le (L : ℕ) [NeZero L] (β : ℝ) :
    isingPartitionFunction L (-β) ≤ Real.exp (4 * |β| * L) * isingPartitionFunction L β := by
  unfold isingPartitionFunction
  rw [← Equiv.sum_comp (gauge L), Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := abs_isingEnergy_gauge_add_le L σ
  have h2 : β * (isingEnergy L (gauge L σ) + isingEnergy L σ) ≤ |β| * (4 * L) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
  linarith

/-- For a positive integer $L$ and real $\beta$, reversing the sign of $\beta$ changes
$\log Z_L(\beta)$ by at most $4 |\beta| L$, that is,
$|\log Z_L(-\beta) - \log Z_L(\beta)| \le 4 |\beta| L$. -/
lemma abs_log_isingPartitionFunction_neg_sub_le (L : ℕ) [NeZero L] (β : ℝ) :
    |Real.log (isingPartitionFunction L (-β)) - Real.log (isingPartitionFunction L β)| ≤
      4 * |β| * L := by
  have hpos := isingPartitionFunction_pos L
  have h1 := Real.log_le_log (hpos _) (isingPartitionFunction_neg_le L β)
  have h2 := Real.log_le_log (hpos _) (isingPartitionFunction_neg_le L (-β))
  rw [Real.log_mul (Real.exp_pos _).ne' (hpos _).ne', Real.log_exp] at h1 h2
  rw [neg_neg, abs_neg] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ## C. The thermodynamic limit -/

private lemma tendsto_finiteIsingFreeEnergySeq_of_nonneg (β : ℝ) (hβ : 0 ≤ β) :
    Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n β) atTop (𝓝 (ons_pressure β)) := by
  refine ((tendsto_add_atTop_iff_nat 1).mpr (ons_free_energy β hβ)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hL : 2 < n + 1 := by omega
  have : Fact (2 < n + 1) := ⟨hL⟩
  unfold ons_torusPressureSeq
  rw [dite_eq_left_of_eq_true (eq_true hL)]
  exact (finiteIsingFreeEnergy_eq_ons_pressureFinite (n + 1) β).symm

private lemma tendsto_finiteIsingFreeEnergySeq_sub_neg (β : ℝ) :
    Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n β - finiteIsingFreeEnergySeq n (-β))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 4 * |β| * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * |β|)
  refine squeeze_zero_norm (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  unfold finiteIsingFreeEnergySeq finiteIsingFreeEnergy
  have hL : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := abs_log_isingPartitionFunction_neg_sub_le (n + 1) β
  rw [abs_sub_comm] at h
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hL 2), div_le_iff₀ (pow_pos hL 2)]
  calc _ ≤ 4 * |β| * ((n + 1 : ℕ) : ℝ) := h
    _ = 4 * |β| * (1 / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        field_simp

/-- For every real $\beta$, the free energy densities $\log Z_{n+1}(\beta) / (n + 1)^2$ converge,
as $n \to \infty$, to Onsager's pressure `ons_pressure` at $|\beta|$. -/
lemma tendsto_finiteIsingFreeEnergySeq (β : ℝ) :
    Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n β) atTop (𝓝 (ons_pressure |β|)) := by
  rcases le_or_gt 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
    exact tendsto_finiteIsingFreeEnergySeq_of_nonneg β hβ
  · rw [abs_of_neg hβ]
    have h1 := tendsto_finiteIsingFreeEnergySeq_of_nonneg (-β) (by linarith)
    have h2 := tendsto_finiteIsingFreeEnergySeq_sub_neg β
    simpa using h1.add h2

end StatMech.Onsager.SquareLattice
