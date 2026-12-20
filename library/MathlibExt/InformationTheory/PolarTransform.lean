/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformation
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Capacity conservation for one binary polar transform

The joint law of two independent uses of the channel is relabeled by the bijection
`(x₁, x₂) ↦ (x₁ XOR x₂, x₂)` of the two input bits. The minus channel observes only the
outputs; the plus channel also observes the first transformed input bit. We express both
channels by their joint laws with uniform input. The entropy identity gives conservation of
symmetric capacity, and the chain rule bounds the plus channel by retaining its second output.

## References

* E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Transactions on Information Theory 55(7)
  (2009), Section I-B and Proposition 5, equations (25) and (26), arXiv:0807.3917v3.
-/

@[expose] public section

namespace InformationTheory.PolarTransform

open scoped ENNReal BigOperators

variable {α β γ δ : Type*}

/-- Drawing `a` from `p` and then `y` from `K a`, the pair `(a, y)` has mass `p a * K a y`. -/
private theorem bind_map_prodMk_apply (p : PMF α) (K : α → PMF β) (a : α) (y : β) :
    (p.bind fun a ↦ (K a).map fun y ↦ (a, y)) (a, y) = p a * K a y := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single y] <;> simp +contextual [eq_comm]
  · intro a' ha'
    simp [PMF.map_apply, Ne.symm ha']

private theorem prodJoint_mass (p : PMF α) (q : PMF β) (x : α) (y : β) :
    prodJoint p q (x, y) = p x * q y :=
  bind_map_prodMk_apply p (fun _ ↦ q) x y

/-- Drawing `a` from `p` and then `y` from `K a`, the first coordinate of `(a, y)` has law `p`. -/
private theorem bind_map_prodMk_fst (p : PMF α) (K : α → PMF β) :
    (p.bind fun a ↦ (K a).map fun y ↦ (a, y)).map Prod.fst = p := by
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (p.bind fun a ↦ (K a).map (Function.const β a)) = p
  simp only [PMF.map_const]
  exact PMF.bind_pure p

private theorem prodJoint_fst (p : PMF α) (q : PMF β) :
    (prodJoint p q).map Prod.fst = p :=
  bind_map_prodMk_fst p fun _ ↦ q

private theorem prodJoint_snd (p : PMF α) (q : PMF β) :
    (prodJoint p q).map Prod.snd = q := by
  simp only [prodJoint, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id q

private theorem map_prodJoint (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) :
    (prodJoint p q).map (Prod.map f g) = prodJoint (p.map f) (q.map g) := by
  simp [prodJoint, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Prod.map]

private theorem sum_toReal_pmf [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h : ∑ a : α, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a), h, ENNReal.toReal_one]

private theorem shannonEntropy_prodJoint [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) :
    shannonEntropy (prodJoint p q) = shannonEntropy p + shannonEntropy q := by
  unfold shannonEntropy
  rw [← add_div]
  congr 1
  simp only [Fintype.sum_prod_type, prodJoint_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
  have inner (x : α) :
      (∑ y, ((q y).toReal * Real.negMulLog (p x).toReal +
        (p x).toReal * Real.negMulLog (q y).toReal)) =
      Real.negMulLog (p x).toReal + (p x).toReal * (∑ y, Real.negMulLog (q y).toReal) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_toReal_pmf, one_mul]
  simp_rw [inner]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]

local notation "fairBit" => PMF.uniformFintype Bool

private theorem fairBit_apply (b : Bool) : fairBit b = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniformFintype_apply]
  norm_num

/-- The joint law of a binary-input channel `W` with a uniform input bit. -/
noncomputable def uniformChannelJoint (W : Bool → PMF α) : PMF (Bool × α) :=
  (fairBit).bind fun b ↦ (W b).map fun y ↦ (b, y)

private theorem uniformChannelJoint_fst (W : Bool → PMF α) :
    (uniformChannelJoint W).map Prod.fst = fairBit :=
  bind_map_prodMk_fst fairBit W

private theorem uniformChannelJoint_apply (W : Bool → PMF α) (b : Bool) (y : α) :
    uniformChannelJoint W (b, y) = (2 : ℝ≥0∞)⁻¹ * W b y := by
  rw [uniformChannelJoint, bind_map_prodMk_apply, fairBit_apply]

/-- The polar change of coordinates on two bits. Applying it twice is the identity. -/
def polarBits : Bool × Bool ≃ Bool × Bool where
  toFun b := (Bool.xor b.1 b.2, b.2)
  invFun b := (Bool.xor b.1 b.2, b.2)
  left_inv := fun ⟨x, y⟩ ↦ by cases x <;> cases y <;> rfl
  right_inv := fun ⟨x, y⟩ ↦ by cases x <;> cases y <;> rfl

private theorem fairBits_map_polar :
    (prodJoint fairBit fairBit).map polarBits = prodJoint fairBit fairBit := by
  classical
  refine PMF.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := polarBits.surjective y
  rw [PMF.map_apply]
  simp only [polarBits.apply_eq_iff_eq, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · obtain ⟨x₁, x₂⟩ := x
    cases x₁ <;> cases x₂ <;>
      simp [polarBits, prodJoint_apply]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- Joint law of the two transformed bits and the outputs of two independent uses of `W` with
independent uniform input bits. The channel sees `(u₁ XOR u₂, u₂)` at transformed input `(u₁, u₂)`.
-/
noncomputable def polarJoint (W : Bool → PMF α) : PMF ((Bool × Bool) × (α × α)) :=
  (prodJoint (uniformChannelJoint W) (uniformChannelJoint W)).map
    ((Equiv.prodProdProdComm Bool α Bool α).trans
      (polarBits.prodCongr (Equiv.refl (α × α))))

/-- Under uniform independent inputs, the mass of `(u₁, u₂, y₁, y₂)` factors into the two
channel probabilities at `u₁ XOR u₂` and `u₂`, each multiplied by its fair-bit mass. -/
theorem polarJoint_apply (W : Bool → PMF α) (u₁ u₂ : Bool) (y₁ y₂ : α) :
    polarJoint W ((u₁, u₂), (y₁, y₂)) =
      ((2 : ℝ≥0∞)⁻¹ * W (Bool.xor u₁ u₂) y₁) * ((2 : ℝ≥0∞)⁻¹ * W u₂ y₂) := by
  classical
  let e : ((Bool × α) × (Bool × α)) ≃ ((Bool × Bool) × (α × α)) :=
    (Equiv.prodProdProdComm Bool α Bool α).trans (polarBits.prodCongr (Equiv.refl (α × α)))
  let x := ((Bool.xor u₁ u₂, y₁), (u₂, y₂))
  have hx : e x = ((u₁, u₂), (y₁, y₂)) := by cases u₁ <;> cases u₂ <;> rfl
  change ((prodJoint (uniformChannelJoint W) (uniformChannelJoint W)).map e)
    ((u₁, u₂), (y₁, y₂)) = _
  rw [← hx, PMF.map_apply]
  simp only [e.apply_eq_iff_eq]
  rw [tsum_eq_single x]
  · simp only [ite_true, x, prodJoint_mass, uniformChannelJoint_apply]
  · intro z hz
    simp [Ne.symm hz]

/-- The joint law of the minus synthetic channel with uniform input `u₁`. -/
noncomputable def polarMinusJoint (W : Bool → PMF α) : PMF (Bool × (α × α)) :=
  (polarJoint W).map fun x ↦ (x.1.1, x.2)

/-- The joint law of the plus synthetic channel with uniform input `u₂`. Its output includes
both channel outputs and the first transformed input bit `u₁`. -/
noncomputable def polarPlusJoint (W : Bool → PMF α) : PMF (Bool × ((α × α) × Bool)) :=
  (polarJoint W).map fun x ↦ (x.1.2, x.2, x.1.1)

/-- The symmetric capacity of a binary-input channel with a finite output alphabet is the
mutual information in bits under a uniform input. -/
noncomputable def symmetricCapacity [Fintype α] (W : Bool → PMF α) : ℝ :=
  finiteMutualInformation (uniformChannelJoint W)

private theorem polarJoint_fst (W : Bool → PMF α) :
    (polarJoint W).map Prod.fst = prodJoint fairBit fairBit := by
  unfold polarJoint
  rw [PMF.map_comp]
  change (prodJoint (uniformChannelJoint W) (uniformChannelJoint W)).map
    (polarBits ∘ Prod.map Prod.fst Prod.fst) = _
  rw [← PMF.map_comp, map_prodJoint, uniformChannelJoint_fst, fairBits_map_polar]

private theorem polarJoint_snd (W : Bool → PMF α) :
    (polarJoint W).map Prod.snd = prodJoint ((uniformChannelJoint W).map Prod.snd)
      ((uniformChannelJoint W).map Prod.snd) := by
  unfold polarJoint
  rw [PMF.map_comp]
  exact map_prodJoint (uniformChannelJoint W) (uniformChannelJoint W) Prod.snd Prod.snd

private theorem info_map_equiv [Finite α] [Finite β] [Finite γ] [Finite δ]
    (p : PMF (α × β)) (e : α ≃ γ) (f : β ≃ δ) :
    finiteMutualInformation (p.map (e.prodCongr f)) = finiteMutualInformation p := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  let := Fintype.ofFinite δ
  simp only [finiteMutualInformation_eq, PMF.map_comp]
  change shannonEntropy (p.map (e ∘ Prod.fst)) + shannonEntropy (p.map (f ∘ Prod.snd)) -
    shannonEntropy (p.map (e.prodCongr f)) = _
  rw [shannonEntropy_map_equiv_comp p Prod.fst e, shannonEntropy_map_equiv_comp p Prod.snd f,
    shannonEntropy_map_equiv]

private theorem info_polarJoint [Fintype α] (W : Bool → PMF α) :
    finiteMutualInformation (polarJoint W) = 2 * symmetricCapacity W := by
  rw [finiteMutualInformation_eq, polarJoint_fst, polarJoint_snd]
  simp only [shannonEntropy_prodJoint]
  rw [polarJoint, shannonEntropy_map_equiv, shannonEntropy_prodJoint, symmetricCapacity,
    finiteMutualInformation_eq, uniformChannelJoint_fst]
  ring

private theorem split_information [Finite α] (p : PMF ((Bool × Bool) × α))
    (h : shannonEntropy (p.map Prod.fst) = shannonEntropy (p.map fun t ↦ t.1.1) +
      shannonEntropy (p.map fun t ↦ t.1.2)) :
    finiteMutualInformation (p.map fun t ↦ (t.1.1, t.2)) +
      finiteMutualInformation (p.map fun t ↦ (t.1.2, t.2, t.1.1)) = finiteMutualInformation p := by
  let := Fintype.ofFinite α
  let reorder : ((Bool × Bool) × α) ≃ (Bool × α × Bool) :=
    ⟨fun t ↦ (t.1.2, t.2, t.1.1), fun t ↦ ((t.2.2, t.1), t.2.1),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have he : shannonEntropy (p.map (fun t ↦ (t.1.2, t.2, t.1.1))) = shannonEntropy p :=
    shannonEntropy_map_equiv p reorder
  have hc : shannonEntropy (p.map (fun t ↦ (t.2, t.1.1))) =
      shannonEntropy (p.map fun t ↦ (t.1.1, t.2)) :=
    shannonEntropy_map_equiv_comp p (fun t ↦ (t.1.1, t.2)) (Equiv.prodComm Bool α)
  simp only [finiteMutualInformation_eq, PMF.map_comp, Function.comp_def]
  rw [he, hc, h]
  ring

/-- For a binary-input channel with a finite output alphabet, the symmetric capacities of the
minus and plus synthetic channels sum to twice the original symmetric capacity. -/
theorem polar_capacity_conservation [Fintype α] (W : Bool → PMF α) :
    finiteMutualInformation (polarMinusJoint W) + finiteMutualInformation (polarPlusJoint W) =
      2 * symmetricCapacity W := by
  rw [polarMinusJoint, polarPlusJoint, ← info_polarJoint]
  apply split_information
  have h₁ : (polarJoint W).map (fun t ↦ t.1.1) = fairBit := by
    change (polarJoint W).map (Prod.fst ∘ Prod.fst) = _
    rw [← PMF.map_comp, polarJoint_fst, prodJoint_fst]
  have h₂ : (polarJoint W).map (fun t ↦ t.1.2) = fairBit := by
    change (polarJoint W).map (Prod.snd ∘ Prod.fst) = _
    rw [← PMF.map_comp, polarJoint_fst, prodJoint_snd]
  rw [polarJoint_fst, h₁, h₂, shannonEntropy_prodJoint]

/-- For a binary-input channel with a finite output alphabet, the plus synthetic channel has
symmetric capacity at least that of the original channel. The proof projects its output to `y₂`,
using that `(u₂, y₂)` has the original uniform-input joint law. -/
theorem symmetricCapacity_le_polarPlus [Fintype α] (W : Bool → PMF α) :
    symmetricCapacity W ≤ finiteMutualInformation (polarPlusJoint W) := by
  let e : (α × α) × Bool ≃ (α × Bool) × α :=
    ⟨fun x ↦ ((x.1.1, x.2), x.1.2), fun x ↦ ((x.1.1, x.2), x.1.2),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  let q := (polarPlusJoint W).map ((Equiv.refl Bool).prodCongr e)
  have hI : finiteMutualInformation q = finiteMutualInformation (polarPlusJoint W) :=
    info_map_equiv (polarPlusJoint W) (Equiv.refl Bool) e
  have hm : (q.map fun t ↦ (t.1, t.2.2)) = uniformChannelJoint W := by
    simp only [q, polarPlusJoint, polarJoint, PMF.map_comp]
    change (prodJoint (uniformChannelJoint W) (uniformChannelJoint W)).map Prod.snd = _
    exact prodJoint_snd _ _
  rw [finiteMutualInformation_chain_rule q, hm, ← symmetricCapacity] at hI
  linarith [finiteConditionalMutualInformation_nonneg q]

/-- For a binary-input channel with a finite output alphabet, the minus synthetic channel has
symmetric capacity at most that of the original channel. -/
theorem polarMinus_le_symmetricCapacity [Fintype α] (W : Bool → PMF α) :
    finiteMutualInformation (polarMinusJoint W) ≤ symmetricCapacity W := by
  linarith [polar_capacity_conservation W, symmetricCapacity_le_polarPlus W]

end InformationTheory.PolarTransform
