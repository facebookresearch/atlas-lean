/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformation
public import MathlibExt.InformationTheory.StationaryEntropyRate
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Testing equality of uniform support sizes

We work with the joint law, so extending it need not be possible on the original sample space.
In the forward direction a single independent cyclic shift masks both support indices. In the
reverse direction the two ways to recover a pair force equality of atom masses, even before
we know that the supports are finite.
-/

public section

namespace InformationTheory

open scoped ENNReal

variable {Ω α β γ : Type}

/-- A discrete law has finite support and gives each point of that support the reciprocal
of its size. Values outside the support have probability zero. -/
@[expose] def IsUniformOnFiniteSupport (p : PMF α) : Prop :=
  p.support.Finite ∧ ∀ x ∈ p.support, p x = (p.support.ncard : ℝ≥0∞)⁻¹

/-- The three variables are pairwise independent, and each can be recovered from the other
two almost surely, i.e. on the support of the sample law. -/
@[expose] def IsRecoverableTriple (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  p.map (fun w ↦ (X w, Y w)) = prodJoint (p.map X) (p.map Y) ∧
  p.map (fun w ↦ (X w, Z w)) = prodJoint (p.map X) (p.map Z) ∧
  p.map (fun w ↦ (Y w, Z w)) = prodJoint (p.map Y) (p.map Z) ∧
  (∃ f : β → γ → α, ∀ w ∈ p.support, f (Y w) (Z w) = X w) ∧
  (∃ g : α → γ → β, ∀ w ∈ p.support, g (X w) (Z w) = Y w) ∧
  (∃ h : α → β → γ, ∀ w ∈ p.support, h (X w) (Y w) = Z w)

/-- The extension test $E(Y,Z)$: on one countable sample space the prescribed pair law is
preserved and there are countable-valued variables $U,V,W$ of finite entropy making
$(Y,U,V)$ and $(Z,U,W)$ recoverable, pairwise independent triples. -/
@[expose] def HasTwoTripleExtension (p : PMF (α × β)) : Prop :=
  ∃ (Ω A B C : Type) (q : PMF Ω) (Y : Ω → α) (Z : Ω → β) (U : Ω → A) (V : Ω → B) (W : Ω → C),
    Countable Ω ∧ Countable A ∧ Countable B ∧ Countable C ∧
    q.map (fun w ↦ (Y w, Z w)) = p ∧
    entropyBits (q.map U) ≠ ∞ ∧ entropyBits (q.map V) ≠ ∞ ∧ entropyBits (q.map W) ≠ ∞ ∧
    IsRecoverableTriple q Y U V ∧ IsRecoverableTriple q Z U W

private theorem prodJoint_atom (p : PMF α) (q : PMF β) (x : α) (y : β) :
    prodJoint p q (x, y) = p x * q y := by
  classical
  simp only [prodJoint, PMF.bind_apply, PMF.map_apply, Prod.mk.injEq, ite_and]
  rw [tsum_eq_single x]
  · simp
  · intro a ha
    simp [Ne.symm ha]

-- Fixing the third coordinate, either of the first two singles out the same event.
private theorem IsRecoverableTriple.mass_eq {p : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : IsRecoverableTriple p X Y Z) (x : α) (hx : x ∈ (p.map X).support)
    (y : β) (hy : y ∈ (p.map Y).support) : p.map X x = p.map Y y := by
  classical
  obtain ⟨hxy, hxz, hyz, ⟨f, hf⟩, ⟨g, hg⟩, -⟩ := h
  have hpair : (x, y) ∈ (p.map fun w ↦ (X w, Y w)).support := by
    rw [hxy, PMF.mem_support_iff, prodJoint_atom]
    exact mul_ne_zero hx hy
  obtain ⟨w, hw, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hpair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hz : p.map Z (Z w) ≠ 0 := (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
  have heq : p.map X (X w) * p.map Z (Z w) = p.map Y (Y w) * p.map Z (Z w) := by
    rw [← prodJoint_atom, ← prodJoint_atom, ← hxz, ← hyz, PMF.map_apply, PMF.map_apply]
    apply tsum_congr
    intro t
    by_cases ht : t ∈ p.support
    · have hp : (X w, Z w) = (X t, Z t) ↔ (Y w, Z w) = (Y t, Z t) := by
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨h₁, h₂⟩
          exact ⟨by rw [← hg w hw, ← hg t ht, h₁, h₂], h₂⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨by rw [← hf w hw, ← hf t ht, h₁, h₂], h₂⟩
      by_cases ht' : (Y w, Z w) = (Y t, Z t)
      · rw [ite_eq_left (hp.mpr ht'), ite_eq_left ht']
      · rw [ite_eq_right (mt hp.mp ht'), ite_eq_right ht']
    · simp [(p.apply_eq_zero_iff t).mpr ht]
  simpa only [ENNReal.mul_inv_cancel_right hz ((p.map Z).apply_ne_top _)] using
    congrArg (· * (p.map Z (Z w))⁻¹) heq

private theorem uniform_of_constant_mass (p : PMF α) (c : ℝ≥0∞)
    (h : ∀ x ∈ p.support, p x = c) : IsUniformOnFiniteSupport p := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hc : c ≠ 0 := (h a ha) ▸ (show p a ≠ 0 from ha)
  have hs : (∑' _ : p.support, c) = 1 := by
    calc
      _ = ∑' x : p.support, p x := tsum_congr fun x ↦ (h x x.property).symm
      _ = 1 := (tsum_subtype_support p).trans p.tsum_coe
  have hf : p.support.Finite := by
    by_contra hi
    have : Infinite p.support := not_finite_iff_infinite.mp (mt Set.finite_coe_iff.mp hi)
    exact ENNReal.one_ne_top (hs.symm.trans (ENNReal.tsum_const_eq_top_of_ne_zero hc))
  let := hf.fintype
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, mul_comm] at hs
  exact ⟨hf, fun x hx ↦ (h x hx).trans (ENNReal.eq_inv_of_mul_eq_one_left hs)⟩

private theorem HasTwoTripleExtension.uniform {p : PMF (α × β)} (h : HasTwoTripleExtension p) :
    IsUniformOnFiniteSupport (p.map Prod.fst) ∧ IsUniformOnFiniteSupport (p.map Prod.snd) ∧
      (p.map Prod.fst).support.ncard = (p.map Prod.snd).support.ncard := by
  obtain ⟨Ω, A, B, C, q, Y, Z, U, V, W, -, -, -, -, rfl, -, -, -, hY, hZ⟩ := h
  simp only [PMF.map_comp, Function.comp_def]
  obtain ⟨u, hu⟩ := (q.map U).support_nonempty
  have hy := uniform_of_constant_mass (q.map Y) (q.map U u) (fun y h ↦ hY.mass_eq y h u hu)
  have hz := uniform_of_constant_mass (q.map Z) (q.map U u) (fun z h ↦ hZ.mass_eq z h u hu)
  refine ⟨hy, hz, ?_⟩
  obtain ⟨y, hy'⟩ := (q.map Y).support_nonempty
  obtain ⟨z, hz'⟩ := (q.map Z).support_nonempty
  apply Nat.cast_injective (R := ℝ≥0∞)
  apply inv_inj.mp
  rw [← hy.2 y hy', ← hz.2 z hz', hY.mass_eq y hy' u hu, hZ.mass_eq z hz' u hu]

variable {n : ℕ} [NeZero n]

-- Extend a numbering of the support arbitrarily to the null values of the alphabet.
private theorem IsUniformOnFiniteSupport.numbering {p : PMF α} (h : IsUniformOnFiniteSupport p)
    (hn : p.support.ncard = n) :
    ∃ (f : α → Fin n) (g : Fin n → α), p.map f = PMF.uniformFintype (Fin n) ∧
      ∀ x ∈ p.support, g (f x) = x := by
  classical
  let := h.1.fintype
  let e := Fintype.equivFinOfCardEq (α := p.support)
    ((Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)).trans hn)
  let f (x : α) := if hx : x ∈ p.support then e ⟨x, hx⟩ else 0
  let g (i : Fin n) : α := e.symm i
  have hgf (x : α) (hx : x ∈ p.support) : g (f x) = x := by
    simp only [g, f, hx, dite_true, Equiv.symm_apply_apply]
  refine ⟨f, g, ?_, hgf⟩
  ext i
  rw [PMF.map_apply, tsum_eq_single (g i)]
  · have hi : g i ∈ p.support := (e.symm i).property
    have hfg : f (g i) = i := by
      simp only [f, hi, dite_true]
      exact e.apply_symm_apply i
    rw [hfg, ite_eq_left rfl, h.2 _ hi, hn, PMF.uniformFintype_apply, Fintype.card_fin]
  · intro x hx
    by_cases hmem : x ∈ p.support
    · rw [ite_eq_right (show i ≠ f x from fun he ↦ hx (by rw [he, hgf x hmem]))]
    · simp [(p.apply_eq_zero_iff x).mpr hmem]

private theorem uniform_permute (e : Equiv.Perm (Fin n)) :
    (PMF.uniformFintype (Fin n)).map e = PMF.uniformFintype (Fin n) := by
  ext i
  rw [PMF.map_apply]
  simp only [← e.symm_apply_eq, tsum_ite_eq', PMF.uniformFintype_apply]

private theorem prodJoint_first (p : PMF α) (q : PMF β) :
    (prodJoint p q).map Prod.fst = p := by
  rw [prodJoint, PMF.map_bind]
  have h (a : α) : (q.map fun b ↦ (a, b)).map Prod.fst = PMF.pure a := by
    rw [PMF.map_comp]
    exact PMF.map_const q a
  simp only [h, PMF.bind_pure]

-- With U uniform and independent, V = index(X) + U is independent of X by translation
-- in U, and independent of U by translation in the uniform index.
private theorem exists_mask (p : PMF Ω) (X : Ω → α) (hX : IsUniformOnFiniteSupport (p.map X))
    (hn : (p.map X).support.ncard = n) :
    ∃ V : Ω × Fin n → Fin n, IsRecoverableTriple (prodJoint p (PMF.uniformFintype (Fin n)))
      (X ∘ Prod.fst) Prod.snd V := by
  obtain ⟨f, g, hf, hg⟩ := hX.numbering hn
  let u := PMF.uniformFintype (Fin n)
  let q := prodJoint p u
  let V (w : Ω × Fin n) := f (X w.1) + w.2
  have h₁ : q.map (X ∘ Prod.fst) = p.map X := by rw [← PMF.map_comp, prodJoint_first]
  have h₂ : q.map Prod.snd = u := by
    simp only [q, prodJoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact (congrArg (fun r ↦ p.bind fun _ ↦ r) (PMF.map_id u)).trans (p.bind_const u)
  have h₃ : q.map V = u := by
    rw [show q = p.bind (fun a ↦ u.map fun b ↦ (a, b)) from rfl, PMF.map_bind]
    refine Eq.trans ?_ (p.bind_const u)
    apply congrArg p.bind
    funext a
    rw [PMF.map_comp]
    exact uniform_permute (Equiv.addLeft (f (X a)))
  refine ⟨V, ?_, ?_, ?_, ⟨fun i j ↦ g (j - i), ?_⟩, ⟨fun x j ↦ j - f x, ?_⟩,
    ⟨fun x i ↦ f x + i, fun _ _ ↦ rfl⟩⟩
  · rw [h₁, h₂]
    simp only [prodJoint, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, u]
  · rw [h₁, h₃, prodJoint, prodJoint, PMF.map_bind, PMF.bind_map]
    apply congrArg p.bind
    funext a
    rw [PMF.map_comp]
    exact (PMF.map_comp (Equiv.addLeft (f (X a))) u (Prod.mk (X a))).symm.trans
      (congrArg (PMF.map (Prod.mk (X a))) (uniform_permute _))
  · rw [h₂, h₃, prodJoint, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, V]
    refine (PMF.bind_comm p u (fun a b ↦ PMF.pure (b, f (X a) + b))).trans ?_
    apply congrArg u.bind
    funext b
    have h : p.map (fun a ↦ f (X a) + b) = u := by
      rw [← show (Equiv.addRight b) ∘ (f ∘ X) = (fun a ↦ f (X a) + b) from rfl,
        ← PMF.map_comp, ← PMF.map_comp, hf]
      exact uniform_permute _
    exact (PMF.map_comp (fun a ↦ f (X a) + b) p (Prod.mk b)).symm.trans
      (congrArg (PMF.map (Prod.mk b)) h)
  · intro w hw
    have hm : (X ∘ Prod.fst) w ∈ (q.map (X ∘ Prod.fst)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    rw [h₁] at hm
    simpa only [V, add_sub_cancel_right, Function.comp_apply] using hg _ hm
  · intro w _
    exact add_sub_cancel_left _ _

/-- Every law on a finite alphabet has finite Shannon entropy in bits. -/
theorem entropyBits_ne_top_of_finite [Finite α] (p : PMF α) : entropyBits p ≠ ∞ := by
  let := Fintype.ofFinite α
  rw [entropyBits, tsum_fintype, ENNReal.sum_ne_top]
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  · exact ENNReal.mul_ne_top (p.apply_ne_top _) (mt surprisal_eq_top_iff.mp hx)

private theorem twoTripleExtension_iff [Countable α] [Countable β] (p : PMF (α × β)) :
    (IsUniformOnFiniteSupport (p.map Prod.fst) ∧ IsUniformOnFiniteSupport (p.map Prod.snd) ∧
      (p.map Prod.fst).support.ncard = (p.map Prod.snd).support.ncard) ↔
      HasTwoTripleExtension p := by
  refine ⟨?_, HasTwoTripleExtension.uniform⟩
  rintro ⟨hY, hZ, he⟩
  let n := (p.map Prod.fst).support.ncard
  have : NeZero n := ⟨((Set.ncard_pos hY.1).mpr (p.map Prod.fst).support_nonempty).ne'⟩
  obtain ⟨V, hV⟩ := exists_mask (n := n) p Prod.fst hY rfl
  obtain ⟨W, hW⟩ := exists_mask (n := n) p Prod.snd hZ he.symm
  exact ⟨(α × β) × Fin n, Fin n, Fin n, Fin n, prodJoint p (PMF.uniformFintype (Fin n)),
    Prod.fst ∘ Prod.fst, Prod.snd ∘ Prod.fst, Prod.snd, V, W, inferInstance, inferInstance,
    inferInstance, inferInstance, prodJoint_first _ _, entropyBits_ne_top_of_finite _,
    entropyBits_ne_top_of_finite _, entropyBits_ne_top_of_finite _, hV, hW⟩

/-- **Testing equal uniform support sizes by two triples.** For a joint law of two
countable-valued variables with finite entropies in bits, both marginals are uniform on
finite supports of the same cardinality if and only if the law extends by three countable-valued
variables of finite entropy to satisfy the two recoverable triple tests with a common second
variable. The original pair need not be independent. The entropy assumptions retain the stated
setting; the proof uses only atom masses and constructs finite auxiliary alphabets.

Source: ATLAS roadmap `af_bce11a77598acd303fc3032d`, which credits [C. T. Li,
*The undecidability of conditional affine information inequalities and conditional independence
implication with a binary constraint*, IEEE Transactions on Information Theory 68 (2022)
(arXiv:2104.05634v4, §IV-A (1), p. 5 and §V-A, proof of Theorem 2, p. 13)][li2022undecidability]
(not read; unverified) -/
theorem uniformSupportSize_eq_iff_hasTwoTripleExtension [Countable α] [Countable β]
    (p : PMF (α × β)) (_hY : entropyBits (p.map Prod.fst) ≠ ∞)
    (_hZ : entropyBits (p.map Prod.snd) ≠ ∞) :
    (IsUniformOnFiniteSupport (p.map Prod.fst) ∧ IsUniformOnFiniteSupport (p.map Prod.snd) ∧
      (p.map Prod.fst).support.ncard = (p.map Prod.snd).support.ncard) ↔
      HasTwoTripleExtension p :=
  twoTripleExtension_iff p

end InformationTheory
