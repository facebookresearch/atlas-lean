/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState

/-!
# Mutual predictability in mutually unbiased bases

## i. Coincidences in local measurements

Each party's bases are pairwise mutually unbiased; the two parties need not use the same
family. A coincidence means that the outcomes in the two labelled bases agree.

## ii. The separability witness

The centered diagonal components of a local density are orthogonal across settings. Their
squared norms control the coincidence sum for product states and hence for separable states.
For isotropic inputs Bob uses the complex conjugates of Alice's bases.
-/

noncomputable section
open Matrix HermitianMat Finset
open scoped InnerProductSpace ComplexOrder Matrix Kronecker
namespace PhyslibExt.QuantumInfo.MutualPredictability

variable {d m : ℕ}
/-- A basis specified by the columns of a unitary matrix. -/
private abbrev U (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ
/-- Normalized ket for one measurement outcome. -/
private def column (u : U d) (i : Fin d) : Ket (Fin d) :=
  ⟨fun a ↦ u.val a i, Matrix.unitary_col_sum_norm_sq _ (mem_unitaryGroup_iff'.mp u.2) _⟩
/-- Rank-one density matrix of a basis column. -/
private abbrev proj (u : U d) (i : Fin d) := MState.pure (column u i)

/-- **Pairwise mutually unbiased bases.** Between columns of distinct bases in the family,
every squared overlap is $1/d$.

Source: C. Spengler, M. Huber, S. Brierley, T. Adaktylos and B. C. Hiesmayr,
*Entanglement detection via mutually unbiased bases*, Phys. Rev. A 86 (2012), no. 2, 022311,
[DOI](https://doi.org/10.1103/PhysRevA.86.022311), read in
[arXiv:1202.5058v2, (1), p. 2](https://arxiv.org/pdf/1202.5058v2#page=2). -/
@[expose] public def PairwiseUnbiased (A : Fin m → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∀ k l, k ≠ l → ∀ i j, Complex.normSq (((A k).valᴴ * (A l).val) i j) = 1 / d

private lemma complete (u : U d) : ∑ i, (proj u i).M = 1 := by
  apply Subtype.ext; change (∑ i, (proj u i).M).mat = 1; rw [mat_finset_sum]; ext a b
  rw [Matrix.sum_apply]
  change (∑ i, u.val a i * star (u.val b i)) = (1 : Matrix (Fin d) (Fin d) ℂ) a b
  exact congrFun₂ (mem_unitaryGroup_iff.mp u.2) a b
private lemma gram (u v : U d) (i j : Fin d) :
    inner ℝ (proj u i).M (proj v j).M = Complex.normSq ((u.valᴴ * v.val) i j) := by
  have h := MState.pure_inner (column u i) (column v j)
  change inner ℝ (proj u i).M (proj v j).M = _ at h
  rw [h, Complex.sq_norm]; rfl
private lemma same (u : U d) (i j : Fin d) :
    inner ℝ (proj u i).M (proj u j).M = if i = j then 1 else 0 := by
  have uu : u.valᴴ * u.val = 1 := mem_unitaryGroup_iff'.mp u.2
  rw [gram, uu]; by_cases e : i = j <;> simp [Matrix.one_apply, e]

private lemma collision [NeZero d] (A : Fin m → U d) (hA : PairwiseUnbiased A)
    (ρ : MState (Fin d)) :
    (∑ k, ∑ i, (inner ℝ ρ.M (proj (A k) i).M) ^ 2) ≤ 1 + ((m : ℝ) - 1) / d := by
  let u : ℝ := 1 / d
  let p k i := inner ℝ ρ.M (proj (A k) i).M
  let x k i := p k i - u
  let H k := ∑ i, x k i • (proj (A k) i).M
  let Y := ρ.M - u • (1 : HermitianMat (Fin d) ℂ)
  let Z := ∑ k, H k
  have du : (d : ℝ) * u = 1 := by
    dsimp [u]; field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast NeZero.ne d]
  have normp k : ∑ i, p k i = 1 := by dsimp [p]; rw [← inner_sum, complete, inner_one, ρ.tr]
  have sumx k : ∑ i, x k i = 0 := by
    simp only [x, sum_sub_distrib, normp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      du, sub_self]
  -- The traceless part from another setting is orthogonal to every basis projector here.
  have hproj k l i : inner ℝ (H k) (proj (A l) i).M = if k = l then x k i else 0 := by
    dsimp only [H]; rw [sum_inner]; simp only [real_inner_smul_left]
    by_cases e : k = l
    · subst l; simp [same, mul_ite]
    · simp_rw [gram, hA k l e]; change (∑ j, x k j * u) = _
      rw [← Finset.sum_mul, sumx, zero_mul, ite_eq_right e]
  have zproj k i : inner ℝ Z (proj (A k) i).M = x k i := by
    dsimp only [Z]; rw [sum_inner]; simp [hproj]
  have yproj k i : inner ℝ Y (proj (A k) i).M = x k i := by
    simp [Y, x, p, inner_sub_left, one_inner]
  have eval (W) (h : ∀ k i, inner ℝ W (proj (A k) i).M = x k i) :
      inner ℝ W Z = ∑ k, ∑ i, x k i ^ 2 := by
    dsimp only [Z, H]; simp_rw [inner_sum, real_inner_smul_right, h, pow_two]
  have yz := eval Y yproj; have zz := eval Z zproj
  have yy : inner ℝ Y Y = (ρ.purity : ℝ) - u := by
    simp only [Y, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      one_inner, inner_one, ρ.tr, HermitianMat.trace_smul, HermitianMat.trace_one, Fintype.card_fin,
      mul_one]
    change _ = inner ℝ ρ.M ρ.M - u
    nlinarith only [du, congrArg (· * u) du]
  have nn := real_inner_self_nonneg (x := Y - Z)
  rw [inner_sub_left, inner_sub_right Y Y Z, inner_sub_right Z Y Z, yz, zz,
    real_inner_comm Y Z, yz, yy] at nn
  have row k : ∑ i, x k i ^ 2 = (∑ i, p k i ^ 2) - u := by
    have term i : x k i ^ 2 = p k i ^ 2 - 2 * u * p k i + u ^ 2 := by dsimp [x]; ring
    simp_rw [term, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, normp, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]; nlinarith only [congrArg (· * u) du]
  simp_rw [row, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at nn
  change (∑ k, ∑ i, p k i ^ 2) ≤ _
  rw [sub_div, div_eq_mul_one_div (m : ℝ)]; change _ ≤ 1 + ((m : ℝ) * u - u)
  linarith [ρ.purity.coe_le_one]

/-- **Mutual predictability.** For a bipartite state and a labelled basis on each side,
this is the sum of the Born probabilities of matching joint outcomes $(i,i)$. The bases are
the columns of $u$ (first factor) and of $v$ (second factor).

Source: C. Spengler, M. Huber, S. Brierley, T. Adaktylos and B. C. Hiesmayr,
*Entanglement detection via mutually unbiased bases*, Phys. Rev. A 86 (2012), no. 2, 022311,
[DOI](https://doi.org/10.1103/PhysRevA.86.022311), read in
[arXiv:1202.5058v2, (2), p. 2](https://arxiv.org/pdf/1202.5058v2#page=2). -/
public def coincidence (u v : Matrix.unitaryGroup (Fin d) ℂ) (ρ : MState (Fin d × Fin d)) : ℝ :=
  ∑ i, inner ℝ ρ.M ((proj u i) ⊗ᴹ (proj v i)).M

private lemma coincidence_prod (u v : U d) (a b : MState (Fin d)) :
    coincidence u v (a ⊗ᴹ b) = ∑ i, inner ℝ a.M (proj u i).M * inner ℝ b.M (proj v i).M := by
  apply Finset.sum_congr rfl; intro i _
  exact congrArg Subtype.val (MState.prod_inner_prod a (proj u i) b (proj v i))
private lemma product_bound [NeZero d] (A B : Fin m → U d) (ha : PairwiseUnbiased A)
    (hb : PairwiseUnbiased B) (a b : MState (Fin d)) :
    ∑ k, coincidence (A k) (B k) (a ⊗ᴹ b) ≤ 1 + ((m : ℝ) - 1) / d := by
  let x k i := inner ℝ a.M (proj (A k) i).M; let y k i := inner ℝ b.M (proj (B k) i).M
  have le : (∑ k, ∑ i, 2 * (x k i * y k i)) ≤ ∑ k, ∑ i, ((x k i) ^ 2 + (y k i) ^ 2) := by
    apply sum_le_sum; intro k _; apply sum_le_sum; intro i _; nlinarith [sq_nonneg (x k i - y k i)]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at le
  simp_rw [coincidence_prod]; change (∑ k, ∑ i, x k i * y k i) ≤ _
  linarith [collision A ha a, collision B hb b]
private lemma sep_bound [NeZero d] (A B : Fin m → U d) (ha : PairwiseUnbiased A)
    (hb : PairwiseUnbiased B) (ρ : MState (Fin d × Fin d)) (sep : ρ.IsSeparable) :
    ∑ k, coincidence (A k) (B k) ρ ≤ 1 + ((m : ℝ) - 1) / d := by
  classical
  obtain ⟨F, p, repr⟩ := sep
  let E k i := ((proj (A k) i) ⊗ᴹ (proj (B k) i)).M
  have lin k i : inner ℝ ρ.M (E k i) =
      ∑ t : F, (p t : ℝ) * inner ℝ (t.val.1 ⊗ᴹ t.val.2).M (E k i) := by
    rw [repr, sum_inner]; simp only [real_inner_smul_left]; rfl
  have rowlin k : coincidence (A k) (B k) ρ = ∑ t : F, (p t : ℝ) *
      coincidence (A k) (B k) (t.val.1 ⊗ᴹ t.val.2) := by
    change (∑ i, inner ℝ ρ.M (E k i)) = _
    simp_rw [lin]; rw [Finset.sum_comm]; apply sum_congr rfl; intro t _
    rw [coincidence, Finset.mul_sum]
  simp_rw [rowlin]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ t : F, (p t : ℝ) * (1 + ((m : ℝ) - 1) / d) := Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_left (product_bound A B ha hb _ _) (p t).2.1
    _ = _ := by rw [← Finset.sum_mul, p.normalized, one_mul]

/-- **Sharp separability bound for paired mutually unbiased bases.** Choose $m\ge1$
labelled bases on each side of a bipartite $d$-level system. Each local family is pairwise
mutually unbiased, but Alice's bases need not agree with Bob's. The largest sum of
matching-outcome probabilities over separable states is $1+(m-1)/d$.

Source: Spengler, Huber, Brierley, Adaktylos and Hiesmayr, Phys. Rev. A 86 (2012), no. 2, 022311,
[DOI](https://doi.org/10.1103/PhysRevA.86.022311), read in
[arXiv:1202.5058v2, (7)–(11), p. 3](https://arxiv.org/pdf/1202.5058v2#page=3).
The authors credit the single-party bound (11) to Wu, Yu and Mølmer [33], generalizing
Larsen [34] (as attributed, not read). -/
public theorem separable_maximum [NeZero d] [NeZero m] (A B : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (ha : PairwiseUnbiased A) (hb : PairwiseUnbiased B) :
    IsGreatest {s : ℝ | ∃ ρ : MState (Fin d × Fin d), ρ.IsSeparable ∧
      s = ∑ k, coincidence (A k) (B k) ρ} (1 + ((m : ℝ) - 1) / d) := by
  let a := proj (A 0) 0; let b := proj (B 0) 0
  have row k : coincidence (A k) (B k) (a ⊗ᴹ b) = if k = 0 then 1 else (1 : ℝ) / d := by
    rw [coincidence_prod]; dsimp only [a, b]; by_cases h : k = 0
    · subst k; simp [same]
    · simp_rw [gram, ha 0 k (Ne.symm h), hb 0 k (Ne.symm h)]; simp [h]; field_simp
  refine ⟨⟨a ⊗ᴹ b, MState.IsSeparable_prod _ _, ?_⟩, ?_⟩
  · simp_rw [row]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
    simp only [ite_true]
    rw [Finset.sum_congr rfl (fun k hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk)),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (NeZero.one_le), Nat.cast_one]; ring
  · rintro _ ⟨ρ, h, rfl⟩; exact sep_bound A B ha hb ρ h

private lemma conjugates (A : Fin m → U d) (h : PairwiseUnbiased A) :
    PairwiseUnbiased (fun k ↦ Matrix.UnitaryGroup.map_star (A k)) := by
  intro k l ne i j
  have eq : (((Matrix.UnitaryGroup.map_star (A k)).valᴴ *
      (Matrix.UnitaryGroup.map_star (A l)).val) i j) =
      star (((A k).valᴴ * (A l).val) i j) := by
    simp [Matrix.UnitaryGroup.map_star, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul']
  rw [eq, RCLike.star_def, Complex.normSq_conj, h k l ne]
private lemma mes_coincidence [NeZero d] (u : U d) :
    coincidence u (Matrix.UnitaryGroup.map_star u) (MState.pure (Ket.MES (Fin d))) = 1 := by
  let h : ℝ := (Real.sqrt d)⁻¹
  let v := Matrix.UnitaryGroup.map_star u
  have amp i : Braket.dot (Ket.MES (Fin d)) ((column u i) ⊗ᵠ (column v i)) = (h : ℂ) := by
    change (∑ t : Fin d × Fin d, star ((Ket.MES (Fin d)).vec t) *
      (u.val t.1 i * star (u.val t.2 i))) = _
    have entry (a b : Fin d) :
        star ((Ket.MES (Fin d)).vec (a, b)) = if a = b then (h : ℂ) else 0 := by
      classical
      by_cases eq : a = b <;> simp [Ket.MES, eq, h, one_div, RCLike.star_def]
    rw [Fintype.sum_prod_type]; simp only [entry, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [← Finset.mul_sum]; have cols := congrFun₂ (mem_unitaryGroup_iff'.mp u.2) i i
    change ∑ a, star (u.val a i) * u.val a i = (1 : Matrix (Fin d) (Fin d) ℂ) i i at cols
    simp_rw [mul_comm (u.val _ i)]; rw [cols, Matrix.one_apply_eq, mul_one]
  have each i : inner ℝ (MState.pure (Ket.MES (Fin d))).M ((proj u i) ⊗ᴹ (proj v i)).M =
      1 / (d : ℝ) := by
    rw [← MState.pure_prod_pure]
    have e := MState.pure_inner (Ket.MES (Fin d)) ((column u i) ⊗ᵠ (column v i))
    change inner ℝ _ _ = _ at e; rw [e, amp]; simp [h, inv_pow, Real.sq_sqrt, one_div]
  change ∑ i, inner ℝ _ ((proj u i) ⊗ᴹ (proj v i)).M = _
  simp_rw [each]; simp [NeZero.ne d]
private lemma uniform_coincidence [NeZero d] (u v : U d) :
    coincidence u v MState.uniform = (1 : ℝ) / d := by
  let C := Fin d × Fin d; let c : ℝ := 1 / ((d : ℝ) * d)
  have unit : (MState.uniform : MState C).M = c • (1 : HermitianMat C ℂ) := by
    apply Subtype.ext
    change Matrix.diagonal (fun i : C ↦ ((ProbDistribution.uniform i : ℝ) : ℂ)) =
      c • (1 : Matrix C C ℂ)
    ext i j; by_cases h : i = j <;>
      simp [h, c, C, ProbDistribution.uniform_def]
  rw [coincidence]; simp only [unit, real_inner_smul_left, one_inner, MState.tr, mul_one,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [c]; field_simp

/-- **Conjugate-basis score of an isotropic state.** Let $d\ge2$ and let Alice's $m\ge1$
bases of $\mathbb C^d$ be pairwise mutually unbiased. Mix the maximally entangled state
$\frac1{\sqrt d}\sum_i|i\rangle|i\rangle$ with weight $\alpha$ and the maximally mixed state
with weight $1-\alpha$. Give Bob the entrywise complex conjugate, in the basis $|i\rangle$,
of each of Alice's bases. Then the coincidence sum is $m(\alpha+(1-\alpha)/d)$. It exceeds
the separable bound $1+(m-1)/d$ exactly when $\alpha>1/m$, and for $\alpha>1/m$ the state
is not separable. No converse is asserted.

Source: C. Spengler, M. Huber, S. Brierley, T. Adaktylos and B. C. Hiesmayr,
*Entanglement detection via mutually unbiased bases*, Phys. Rev. A 86 (2012), no. 2, 022311,
[DOI](https://doi.org/10.1103/PhysRevA.86.022311), read in
[arXiv:1202.5058v2, after (11) and Fig. 1, p. 3](https://arxiv.org/pdf/1202.5058v2#page=3).
-/
public theorem isotropic_threshold [NeZero d] [NeZero m] (hd : 2 ≤ d)
    (A : Fin m → Matrix.unitaryGroup (Fin d) ℂ) (hA : PairwiseUnbiased A) (α : Prob) :
    let ρ := Mixable.mix α (MState.pure (Ket.MES (Fin d))) MState.uniform
    let I := ∑ k, coincidence (A k) (Matrix.UnitaryGroup.map_star (A k)) ρ
    I = m * ((α : ℝ) + (1 - (α : ℝ)) / d) ∧
      (1 + ((m : ℝ) - 1) / d < I ↔ (1 : ℝ) / m < α) ∧
      ((1 : ℝ) / m < α → ¬ρ.IsSeparable) := by
  let φ := MState.pure (Ket.MES (Fin d)); let ω : MState (Fin d × Fin d) := MState.uniform
  let ρ := Mixable.mix α φ ω; let B k := Matrix.UnitaryGroup.map_star (A k)
  have mix : ρ.M = (α : ℝ) • φ.M + (1 - (α : ℝ)) • ω.M := by
    change Mixable.to_U (Mixable.mix α φ ω) = _
    unfold Mixable.mix Mixable.mix_ab; generalize_proofs h
    have e := (MState.instMixable.mkT h).property
    exact e.trans (by
      change (α : ℝ) • φ.M + ((1 - α : Prob) : ℝ) • ω.M = _; rw [Prob.coe_one_minus])
  have row k : coincidence (A k) (B k) ρ = (α : ℝ) + (1 - (α : ℝ)) / d := by
    rw [coincidence]
    simp_rw [mix, inner_add_left, real_inner_smul_left, sum_add_distrib, ← Finset.mul_sum]
    change (α : ℝ) * coincidence (A k) (B k) φ + (1 - (α : ℝ)) * coincidence (A k) (B k) ω = _
    rw [mes_coincidence, uniform_coincidence]; ring
  let I := ∑ k, coincidence (A k) (B k) ρ
  have val : I = m * ((α : ℝ) + (1 - (α : ℝ)) / d) := by dsimp [I]; simp_rw [row]; simp [mul_add]
  have dp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have mp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have diff : 0 < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  have criterion : 1 + ((m : ℝ) - 1) / d < I ↔ (1 : ℝ) / m < α := by
    rw [val, div_lt_iff₀ mp, ← sub_pos (b := 1 + ((m : ℝ) - 1) / d)]
    have eq : m * ((α : ℝ) + (1 - (α : ℝ)) / d) - (1 + ((m : ℝ) - 1) / d) =
        (((α : ℝ) * m - 1) * ((d : ℝ) - 1)) / d := by field_simp; ring
    rw [eq, div_pos_iff_of_pos_right dp, mul_pos_iff_of_pos_right diff, sub_pos]
  refine ⟨val, criterion, ?_⟩; intro h hs
  exact (not_lt_of_ge (sep_bound A B hA (conjugates A hA) ρ hs)) (criterion.mpr h)

end PhyslibExt.QuantumInfo.MutualPredictability
