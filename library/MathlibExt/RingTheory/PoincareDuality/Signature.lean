/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Signatures of real quadratic and symmetric bilinear forms

For a quadratic form `Q` on a finite-dimensional real vector space `V`, Mathlib defines the
positive index `sigPos Q` (the largest dimension of a subspace on which `Q` is positive definite)
and the negative index `sigNeg Q = sigPos (-Q)`. This file develops the properties of these
indices that are used when signatures of real symmetric bilinear forms are computed by
decomposing the space and by deforming the form.

## Main results

For a quadratic form `Q : QuadraticForm ℝ V`:

* `QuadraticForm.sigPos_eq_add_of_isCompl`, `QuadraticForm.sigPos_eq_sum_of_isInternal`: the
  indices are additive over orthogonal decompositions (orthogonality meaning that the polar form
  of `Q` vanishes between distinct summands).
* `QuadraticForm.radical_eq_bot_iff_sigPos_add_sigNeg_eq`: the radical of `Q` is trivial if and
  only if `sigPos Q + sigNeg Q = finrank ℝ V`.
* `QuadraticForm.posDef_iff_sigPos_eq_finrank`: `Q` is positive definite if and only if
  `sigPos Q = finrank ℝ V`.
* `QuadraticForm.sigPos_eq_of_map_eq_mul_of_pos`,
  `QuadraticForm.sigPos_eq_sigNeg_of_map_eq_mul_of_neg`: invariance under a linear equivalence
  that rescales the form by a positive constant, and the exchange of the two indices under
  rescaling by a negative constant.
* `QuadraticForm.eventually_sigPos_le_of_tendsto`: lower semicontinuity of `sigPos` (and
  `sigNeg`) for a family of forms converging pointwise along a filter.
* `QuadraticForm.eventually_radical_eq_bot_and_sig_eq_of_tendsto`: near a form with trivial
  radical, the radical stays trivial and both indices are constant.
* `QuadraticForm.sig_eq_of_isPreconnected`: the indices are constant along a continuous family of
  forms with trivial radical parametrized by a preconnected set.

The namespace `LinearMap.BilinForm` contains the corresponding statements for real bilinear forms
`B`, through the quadratic form `B.toQuadraticMap : x ↦ B x x`; for symmetric `B`,
`LinearMap.BilinForm.nondegenerate_iff_radical_eq_bot` identifies nondegeneracy of `B` with the
triviality of the radical of `B.toQuadraticMap`.
-/

open Module QuadraticMap

public section

section Finrank

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem finrank_sup_of_disjoint {U₁ U₂ : Submodule K V} (hd : Disjoint U₁ U₂) :
    finrank K ↥(U₁ ⊔ U₂) = finrank K U₁ + finrank K U₂ := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  rwa [hd.eq_bot, finrank_bot, add_zero] at this

private theorem finrank_biSup {ι : Type*} {W : ι → Submodule K V} (hW : iSupIndep W)
    (s : Finset ι) : finrank K ↥(⨆ i ∈ s, W i) = ∑ i ∈ s, finrank K (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hi, ← ih]
    refine finrank_sup_of_disjoint ?_
    simpa using hW.disjoint_biSup (y := (s : Set ι)) (by simpa using hi)

/-- Let $V$ be a finite-dimensional vector space over a division ring $K$. If $V$ is the internal
direct sum of subspaces $W_i$ (`W i`), indexed by a finite type, then
$\dim_K V = \sum_i \dim_K W_i$ (`finrank`). -/
theorem DirectSum.IsInternal.finrank_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Submodule K V} (hW : DirectSum.IsInternal W) :
    finrank K V = ∑ i, finrank K (W i) := by
  have h : (⨆ i ∈ Finset.univ, W i) = ⊤ := by simp [hW.submodule_iSup_eq_top]
  rw [← finrank_biSup hW.submodule_iSupIndep Finset.univ, h, finrank_top]

end Finrank

namespace QuadraticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

section Subspace

variable (Q : QuadraticForm ℝ V)

/-- A real quadratic form `Q` on a finite-dimensional space `V` is negative semidefinite on some
subspace `N` with `sigPos Q + finrank N = finrank V`. -/
theorem exists_nonpos_sigPos_add_finrank_eq :
    ∃ N : Submodule ℝ V, (∀ x ∈ N, Q x ≤ 0) ∧ sigPos Q + finrank ℝ N = finrank ℝ V := by
  obtain ⟨Vn, hVn, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  have hdisj : Vn ⊓ Q.radical = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx₁, hx₂⟩
    rw [Submodule.mem_bot]
    by_contra h
    have h1 := hneg ⟨x, hx₁⟩ (by simpa using h)
    have h2 := (mem_radical_iff'.1 hx₂).1
    simp [h2] at h1
  refine ⟨Vn ⊔ Q.radical, fun x hx => ?_, ?_⟩
  · obtain ⟨n, hn, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
    rw [add_comm, (mem_radical_iff'.1 hr).2]
    rcases eq_or_ne n 0 with rfl | h
    · simp
    · have := hneg ⟨n, hn⟩ (by simpa using h)
      simp at this
      linarith
  · have h₁ := Submodule.finrank_sup_add_finrank_inf_eq Vn Q.radical
    rw [hdisj, finrank_bot, add_zero] at h₁
    have h₂ := sigPos_add_sigNeg_add_radical (Q := Q)
    omega

variable {Q}

/-- For a quadratic form $Q$ on a finite-dimensional real vector space $V$ and a subspace $U$ of
$V$, there is a subspace $P \le U$ with $\dim P = \operatorname{sigPos}(Q|_U)$, the positive index
of the restriction $Q|_U$ (`Q.restrict U`) of $Q$ to $U$, such that $0 < Q(x)$ for every nonzero
$x \in P$. -/
theorem exists_le_finrank_eq_sigPos_restrict (U : Submodule ℝ V) :
    ∃ P ≤ U, finrank ℝ P = sigPos (Q.restrict U) ∧ ∀ x ∈ P, x ≠ 0 → 0 < Q x := by
  obtain ⟨P, hP, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.restrict U)
  refine ⟨P.map U.subtype, Submodule.map_subtype_le _ _, by
    rw [Submodule.finrank_map_subtype_eq, hP], ?_⟩
  rintro _ ⟨y, hy, rfl⟩ hne
  have := hpos ⟨y, hy⟩ (fun h => hne (by simp [← Submodule.coe_eq_zero.mpr h]))
  simpa using this

/-- For a quadratic form $Q$ on a finite-dimensional real vector space $V$, if $P \le U$ are
subspaces of $V$ and $0 < Q(x)$ for every nonzero $x \in P$, then $\dim P$ is at most the positive
index $\operatorname{sigPos}(Q|_U)$ of the restriction $Q|_U$ (`Q.restrict U`) of $Q$ to $U$. -/
theorem finrank_le_sigPos_restrict {U P : Submodule ℝ V} (hPU : P ≤ U)
    (hP : ∀ x ∈ P, x ≠ 0 → 0 < Q x) : finrank ℝ P ≤ sigPos (Q.restrict U) := by
  have hmap : (P.comap U.subtype).map U.subtype = P := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hPU]
  calc finrank ℝ P = finrank ℝ (P.comap U.subtype) := by
        conv_lhs => rw [← hmap]
        exact Submodule.finrank_map_subtype_eq _ _
    _ ≤ sigPos (Q.restrict U) := le_sigPos_of_posDef _ fun x hx => by
        simpa using hP x.1.1 x.2 (by simpa using hx)

/-- For a quadratic form $Q$ on a finite-dimensional real vector space $V$, if $N \le U$ are
subspaces of $V$ and $Q(x) \le 0$ for every $x \in N$, then
$\operatorname{sigPos}(Q|_U) + \dim N \le \dim U$, where $\operatorname{sigPos}(Q|_U)$ is the
positive index of the restriction $Q|_U$ (`Q.restrict U`) of $Q$ to $U$. -/
theorem sigPos_restrict_add_finrank_le {U N : Submodule ℝ V} (hNU : N ≤ U)
    (hN : ∀ x ∈ N, Q x ≤ 0) : sigPos (Q.restrict U) + finrank ℝ N ≤ finrank ℝ U := by
  have hmap : (N.comap U.subtype).map U.subtype = N := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hNU]
  have h := sigPos_add_finrank_le_of_nonpos (Q := Q.restrict U) (V := N.comap U.subtype)
    fun x hx => by simpa using hN x hx
  rwa [← Submodule.finrank_map_subtype_eq U (N.comap U.subtype), hmap] at h

/-- For a quadratic form $Q$ on a finite-dimensional real vector space $V$ and a subspace $U$ of
$V$, there is a subspace $N \le U$ with $\operatorname{sigPos}(Q|_U) + \dim N = \dim U$ such that
$Q(x) \le 0$ for every $x \in N$, where $\operatorname{sigPos}(Q|_U)$ is the positive index of the
restriction $Q|_U$ (`Q.restrict U`) of $Q$ to $U$. -/
theorem exists_le_nonpos_sigPos_restrict_add_finrank_eq (U : Submodule ℝ V) :
    ∃ N ≤ U, (∀ x ∈ N, Q x ≤ 0) ∧ sigPos (Q.restrict U) + finrank ℝ N = finrank ℝ U := by
  obtain ⟨N, hN, h⟩ := exists_nonpos_sigPos_add_finrank_eq (Q.restrict U)
  refine ⟨N.map U.subtype, Submodule.map_subtype_le _ _, ?_, by
    rw [Submodule.finrank_map_subtype_eq, h]⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa using hN y hy

/-- For a quadratic form $Q$ on a finite-dimensional real vector space $V$, the positive index
(`sigPos`) of the restriction `Q.restrict ⊤` of $Q$ to the whole space $V$ equals that of $Q$. -/
@[simp]
theorem sigPos_restrict_top : sigPos (Q.restrict ⊤) = sigPos Q := by
  apply le_antisymm
  · obtain ⟨P, -, hP, hpos⟩ := exists_le_finrank_eq_sigPos_restrict (Q := Q) ⊤
    rw [← hP]
    exact le_sigPos_of_posDef Q fun x hx => by simpa using hpos x.1 x.2 (by simpa using hx)
  · obtain ⟨P, hP, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hP]
    exact finrank_le_sigPos_restrict le_top fun x hx hx0 => by
      simpa using hpos ⟨x, hx⟩ (by simpa using hx0)

/-- For a quadratic form $Q$ on a finite-dimensional real vector space $V$, the negative index
(`sigNeg`) of the restriction `Q.restrict ⊤` of $Q$ to the whole space $V$ equals that of $Q$. -/
@[simp]
theorem sigNeg_restrict_top : sigNeg (Q.restrict ⊤) = sigNeg Q := by
  rw [← sigPos_neg, ← sigPos_neg]
  exact sigPos_restrict_top (Q := -Q)

omit [FiniteDimensional ℝ V] in
/-- The positive index of the restriction of `Q` to `⊥` is zero. -/
theorem sigPos_restrict_bot : sigPos (Q.restrict ⊥) = 0 :=
  Nat.eq_zero_of_le_zero ((sigPos_le_finrank _).trans (by simp))

end Subspace

section OrthogonalSum

variable {Q : QuadraticForm ℝ V}

omit [FiniteDimensional ℝ V] in
private theorem polar_neg_apply (x y : V) : polar (⇑(-Q)) x y = -polar Q x y := by
  simp only [polar, neg_apply]
  ring

omit [FiniteDimensional ℝ V] in
private theorem restrict_neg (U : Submodule ℝ V) : (-Q).restrict U = -(Q.restrict U) := rfl

/-- **Additivity of `sigPos` over an orthogonal sum**: let $Q$ be a quadratic form on a
finite-dimensional real vector space $V$. If $U_1$ and $U_2$ are subspaces of $V$ with
$U_1 \cap U_2 = 0$ (`Disjoint`) and $\operatorname{polar}_Q(x, y) = 0$ for all $x \in U_1$,
$y \in U_2$, where $\operatorname{polar}_Q$ is the polar form `polar Q` of $Q$, then the positive
index of the restriction of $Q$ to $U_1 + U_2$ (`Q.restrict (U₁ ⊔ U₂)`) is the sum of the positive
indices of the restrictions `Q.restrict U₁` and `Q.restrict U₂`. -/
theorem sigPos_restrict_sup {U₁ U₂ : Submodule ℝ V} (hd : Disjoint U₁ U₂)
    (horth : ∀ x ∈ U₁, ∀ y ∈ U₂, polar Q x y = 0) :
    sigPos (Q.restrict (U₁ ⊔ U₂)) = sigPos (Q.restrict U₁) + sigPos (Q.restrict U₂) := by
  have hadd : ∀ x ∈ U₁, ∀ y ∈ U₂, Q (x + y) = Q x + Q y := fun x hx y hy => by
    have := horth x hx y hy
    rw [polar] at this
    linarith
  apply le_antisymm
  · obtain ⟨N₁, h₁, hN₁, e₁⟩ := exists_le_nonpos_sigPos_restrict_add_finrank_eq (Q := Q) U₁
    obtain ⟨N₂, h₂, hN₂, e₂⟩ := exists_le_nonpos_sigPos_restrict_add_finrank_eq (Q := Q) U₂
    have hle := sigPos_restrict_add_finrank_le (Q := Q) (N := N₁ ⊔ N₂) (sup_le_sup h₁ h₂) ?_
    · rw [finrank_sup_of_disjoint (hd.mono h₁ h₂), finrank_sup_of_disjoint hd] at hle
      omega
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      rw [hadd a (h₁ ha) b (h₂ hb)]
      linarith [hN₁ a ha, hN₂ b hb]
  · obtain ⟨P₁, h₁, e₁, hP₁⟩ := exists_le_finrank_eq_sigPos_restrict (Q := Q) U₁
    obtain ⟨P₂, h₂, e₂, hP₂⟩ := exists_le_finrank_eq_sigPos_restrict (Q := Q) U₂
    rw [← e₁, ← e₂, ← finrank_sup_of_disjoint (hd.mono h₁ h₂)]
    refine finrank_le_sigPos_restrict (sup_le_sup h₁ h₂) fun x hx hne => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [hadd a (h₁ ha) b (h₂ hb)]
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [zero_add, ne_eq] at hne ⊢
      simpa using hP₂ b hb hne
    · have hb' : 0 ≤ Q b := by
        rcases eq_or_ne b 0 with rfl | hb0
        · simp
        · exact (hP₂ b hb hb0).le
      linarith [hP₁ a ha ha0]

/-- **Additivity of `sigPos` over a complementary orthogonal pair**: let $Q$ be a quadratic form
on a finite-dimensional real vector space $V$. If $U_1$ and $U_2$ are complementary subspaces of
$V$, $V = U_1 \oplus U_2$ (`IsCompl`), with $\operatorname{polar}_Q(x, y) = 0$ for all $x \in U_1$,
$y \in U_2$, where $\operatorname{polar}_Q$ is the polar form `polar Q` of $Q$, then the positive
index of $Q$ is the sum of those of the restrictions `Q.restrict U₁` and `Q.restrict U₂`. -/
theorem sigPos_eq_add_of_isCompl {U₁ U₂ : Submodule ℝ V} (hc : IsCompl U₁ U₂)
    (horth : ∀ x ∈ U₁, ∀ y ∈ U₂, polar Q x y = 0) :
    sigPos Q = sigPos (Q.restrict U₁) + sigPos (Q.restrict U₂) := by
  rw [← sigPos_restrict_sup hc.disjoint horth, hc.sup_eq_top, sigPos_restrict_top]

/-- **Additivity of `sigNeg` over a complementary orthogonal pair**: let $Q$ be a quadratic form
on a finite-dimensional real vector space $V$. If $U_1$ and $U_2$ are complementary subspaces of
$V$, $V = U_1 \oplus U_2$ (`IsCompl`), with $\operatorname{polar}_Q(x, y) = 0$ for all $x \in U_1$,
$y \in U_2$, where $\operatorname{polar}_Q$ is the polar form `polar Q` of $Q$, then the negative
index of $Q$ is the sum of those of the restrictions `Q.restrict U₁` and `Q.restrict U₂`. -/
theorem sigNeg_eq_add_of_isCompl {U₁ U₂ : Submodule ℝ V} (hc : IsCompl U₁ U₂)
    (horth : ∀ x ∈ U₁, ∀ y ∈ U₂, polar Q x y = 0) :
    sigNeg Q = sigNeg (Q.restrict U₁) + sigNeg (Q.restrict U₂) := by
  rw [← sigPos_neg, ← sigPos_neg, ← sigPos_neg]
  exact sigPos_eq_add_of_isCompl (Q := -Q) hc fun x hx y hy => by
    rw [polar_neg_apply, horth x hx y hy, neg_zero]

/-- **Additivity of `sigPos` over an independent orthogonal family**: let $Q$ be a quadratic form
on a finite-dimensional real vector space $V$ and $(W_i)_{i \in \iota}$ (`W`) a family of subspaces
of $V$ that is independent (`iSupIndep`) and pairwise orthogonal for the polar form
$\operatorname{polar}_Q$ (`polar Q`) of $Q$: $\operatorname{polar}_Q(x, y) = 0$ for $x \in W_i$,
$y \in W_j$, $i \ne j$. Then for every finite set $s$ of indices, the positive index of the
restriction of $Q$ to $\sum_{i \in s} W_i$ is the sum over $i \in s$ of the positive indices of the
restrictions `Q.restrict (W i)`. -/
theorem sigPos_restrict_biSup {ι : Type*} {W : ι → Submodule ℝ V} (hW : iSupIndep W)
    (horth : Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, polar Q x y = 0) (s : Finset ι) :
    sigPos (Q.restrict (⨆ i ∈ s, W i)) = ∑ i ∈ s, sigPos (Q.restrict (W i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by simp
    rw [h, sigPos_restrict_bot, Finset.sum_empty]
  | insert i s hi ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hi, ← ih]
    refine sigPos_restrict_sup ?_ fun x hx y hy => ?_
    · simpa using hW.disjoint_biSup (y := (s : Set ι)) (by simpa using hi)
    · have hle : (⨆ j ∈ s, W j) ≤ LinearMap.ker (polarBilin Q x) :=
        iSup₂_le fun j hj z hz => by
          simpa using horth (ne_of_mem_of_not_mem hj hi).symm x hx z hz
      simpa using hle hy

/-- **Additivity of `sigPos` over an internal orthogonal direct sum**: let $Q$ be a quadratic form
on a finite-dimensional real vector space $V$. If $V$ is the internal direct sum of subspaces $W_i$
(`W i`), indexed by a finite type, with $\operatorname{polar}_Q(x, y) = 0$ for $x \in W_i$,
$y \in W_j$, $i \ne j$, where $\operatorname{polar}_Q$ is the polar form `polar Q` of $Q$, then the
positive index of $Q$ is the sum of those of the restrictions `Q.restrict (W i)`. -/
theorem sigPos_eq_sum_of_isInternal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Submodule ℝ V} (hW : DirectSum.IsInternal W)
    (horth : Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, polar Q x y = 0) :
    sigPos Q = ∑ i, sigPos (Q.restrict (W i)) := by
  have h : (⨆ i ∈ Finset.univ, W i) = ⊤ := by simp [hW.submodule_iSup_eq_top]
  rw [← sigPos_restrict_biSup hW.submodule_iSupIndep horth Finset.univ, h, sigPos_restrict_top]

/-- **Additivity of `sigNeg` over an internal orthogonal direct sum**: let $Q$ be a quadratic form
on a finite-dimensional real vector space $V$. If $V$ is the internal direct sum of subspaces $W_i$
(`W i`), indexed by a finite type, with $\operatorname{polar}_Q(x, y) = 0$ for $x \in W_i$,
$y \in W_j$, $i \ne j$, where $\operatorname{polar}_Q$ is the polar form `polar Q` of $Q$, then the
negative index of $Q$ is the sum of those of the restrictions `Q.restrict (W i)`. -/
theorem sigNeg_eq_sum_of_isInternal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Submodule ℝ V} (hW : DirectSum.IsInternal W)
    (horth : Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, polar Q x y = 0) :
    sigNeg Q = ∑ i, sigNeg (Q.restrict (W i)) := by
  have := sigPos_eq_sum_of_isInternal (Q := -Q) hW fun i j hij x hx y hy => by
    rw [polar_neg_apply, horth hij x hx y hy, neg_zero]
  simpa only [restrict_neg, sigPos_neg] using this

/-- For a quadratic form $Q$ on a finite-dimensional real vector space $V$, its positive and
negative indices satisfy $\operatorname{sigPos}(Q) + \operatorname{sigNeg}(Q) \le \dim V$. -/
theorem sigPos_add_sigNeg_le (Q : QuadraticForm ℝ V) : sigPos Q + sigNeg Q ≤ finrank ℝ V := by
  have := sigPos_add_sigNeg_add_radical (Q := Q)
  omega

/-- **Nondegeneracy via the signature**: for a quadratic form $Q$ on a finite-dimensional real
vector space $V$, the radical of $Q$ is trivial if and only if its positive and negative indices
satisfy $\operatorname{sigPos}(Q) + \operatorname{sigNeg}(Q) = \dim V$. -/
theorem radical_eq_bot_iff_sigPos_add_sigNeg_eq (Q : QuadraticForm ℝ V) :
    Q.radical = ⊥ ↔ sigPos Q + sigNeg Q = finrank ℝ V := by
  have := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [← Submodule.finrank_eq_zero]
  omega

/-- For a quadratic form $Q$ on a finite-dimensional real vector space $V$, if $U_1$ and $U_2$ are
complementary subspaces of $V$, $V = U_1 \oplus U_2$ (`IsCompl`), with
$\operatorname{polar}_Q(x, y) = 0$ for all $x \in U_1$, $y \in U_2$, where $\operatorname{polar}_Q$
is the polar form `polar Q` of $Q$, then the radical of $Q$ is trivial if and only if the radicals
of both restrictions `Q.restrict U₁` and `Q.restrict U₂` are. -/
theorem radical_eq_bot_iff_of_isCompl {U₁ U₂ : Submodule ℝ V} (hc : IsCompl U₁ U₂)
    (horth : ∀ x ∈ U₁, ∀ y ∈ U₂, polar Q x y = 0) :
    Q.radical = ⊥ ↔ (Q.restrict U₁).radical = ⊥ ∧ (Q.restrict U₂).radical = ⊥ := by
  simp only [radical_eq_bot_iff_sigPos_add_sigNeg_eq, sigPos_eq_add_of_isCompl hc horth,
    sigNeg_eq_add_of_isCompl hc horth, ← Submodule.finrank_add_eq_of_isCompl hc]
  have h₁ := sigPos_add_sigNeg_le (Q.restrict U₁)
  have h₂ := sigPos_add_sigNeg_le (Q.restrict U₂)
  omega

/-- Let $Q$ be a quadratic form on a finite-dimensional real vector space $V$. If $V$ is the
internal direct sum of subspaces $W_i$ (`W i`), indexed by a finite type, with
$\operatorname{polar}_Q(x, y) = 0$ for $x \in W_i$, $y \in W_j$, $i \ne j$, where
$\operatorname{polar}_Q$ is the polar form `polar Q` of $Q$, then the radical of $Q$ is trivial if
and only if the radical of every restriction `Q.restrict (W i)` is. -/
theorem radical_eq_bot_iff_of_isInternal {ι : Type*} [Finite ι] [DecidableEq ι]
    {W : ι → Submodule ℝ V} (hW : DirectSum.IsInternal W)
    (horth : Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, polar Q x y = 0) :
    Q.radical = ⊥ ↔ ∀ i, (Q.restrict (W i)).radical = ⊥ := by
  have := Fintype.ofFinite ι
  simp only [radical_eq_bot_iff_sigPos_add_sigNeg_eq, sigPos_eq_sum_of_isInternal hW horth,
    sigNeg_eq_sum_of_isInternal hW horth, hW.finrank_eq_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_sum_iff_of_le fun i _ => sigPos_add_sigNeg_le (Q.restrict (W i))]
  simp

end OrthogonalSum

section PosDef

/-- **Positive definiteness via the signature**: for a quadratic form $Q$ on a finite-dimensional
real vector space $V$, $Q$ is positive definite (`PosDef`) if and only if its positive index
satisfies $\operatorname{sigPos}(Q) = \dim V$. -/
theorem posDef_iff_sigPos_eq_finrank (Q : QuadraticForm ℝ V) :
    Q.PosDef ↔ sigPos Q = finrank ℝ V := by
  constructor
  · intro h
    refine le_antisymm (sigPos_le_finrank Q) ?_
    have := le_sigPos_of_posDef Q (V := ⊤) fun x hx => h x (by simpa using hx)
    rwa [finrank_top] at this
  · intro h
    obtain ⟨P, hP, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    obtain rfl : P = ⊤ := Submodule.eq_top_of_finrank_eq (hP.trans h)
    intro x hx
    simpa using hpos ⟨x, trivial⟩ fun h0 => hx (by simpa using congrArg Subtype.val h0)

end PosDef

section Transport

variable {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {Q : QuadraticForm ℝ V}
  {Q' : QuadraticForm ℝ V'}

omit [FiniteDimensional ℝ V] in
/-- If a linear equivalence `e` satisfies `Q' (e x) = c * Q x` with `c > 0`, then
`sigPos Q' = sigPos Q`. -/
theorem sigPos_eq_of_map_eq_mul_of_pos (e : V ≃ₗ[ℝ] V') {c : ℝ} (hc : 0 < c)
    (h : ∀ x, Q' (e x) = c * Q x) : sigPos Q' = sigPos Q := by
  have ha : (Real.sqrt c)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hc).ne'
  refine (QuadraticMap.Equivalent.sigPos_eq ⟨{
    toLinearEquiv := (LinearEquiv.smulOfNeZero ℝ V _ ha).trans e
    map_app' := fun x => ?_ }⟩).symm
  change Q' (e ((Real.sqrt c)⁻¹ • x)) = Q x
  rw [h, QuadraticMap.map_smul, smul_eq_mul, ← mul_inv, Real.mul_self_sqrt hc.le, ← mul_assoc,
    mul_inv_cancel₀ hc.ne', one_mul]

omit [FiniteDimensional ℝ V] in
/-- If a linear equivalence `e` satisfies `Q' (e x) = c * Q x` with `c > 0`, then
`sigNeg Q' = sigNeg Q`. -/
theorem sigNeg_eq_of_map_eq_mul_of_pos (e : V ≃ₗ[ℝ] V') {c : ℝ} (hc : 0 < c)
    (h : ∀ x, Q' (e x) = c * Q x) : sigNeg Q' = sigNeg Q := by
  rw [← sigPos_neg, ← sigPos_neg]
  exact sigPos_eq_of_map_eq_mul_of_pos e hc fun x => by simp [h]

omit [FiniteDimensional ℝ V] in
/-- If a linear equivalence `e` satisfies `Q' (e x) = c * Q x` with `c < 0`, then
`sigPos Q' = sigNeg Q`. -/
theorem sigPos_eq_sigNeg_of_map_eq_mul_of_neg (e : V ≃ₗ[ℝ] V') {c : ℝ} (hc : c < 0)
    (h : ∀ x, Q' (e x) = c * Q x) : sigPos Q' = sigNeg Q := by
  rw [← sigPos_neg]
  exact sigPos_eq_of_map_eq_mul_of_pos (c := -c) e (neg_pos.2 hc) fun x => by simp [h]

omit [FiniteDimensional ℝ V] in
/-- If a linear equivalence `e` satisfies `Q' (e x) = c * Q x` with `c < 0`, then
`sigNeg Q' = sigPos Q`. -/
theorem sigNeg_eq_sigPos_of_map_eq_mul_of_neg (e : V ≃ₗ[ℝ] V') {c : ℝ} (hc : c < 0)
    (h : ∀ x, Q' (e x) = c * Q x) : sigNeg Q' = sigPos Q := by
  rw [← sigPos_neg]
  exact sigPos_eq_of_map_eq_mul_of_pos (c := -c) e (neg_pos.2 hc) fun x => by simp [h]

end Transport

section Semicontinuity

open Filter Topology

variable {ι : Type*} {l : Filter ι}

omit [FiniteDimensional ℝ V] in
private theorem apply_sum_smul (R : QuadraticForm ℝ V) {s : ℕ} (w : Fin s → V)
    (c : Fin s → ℝ) :
    R (∑ i, c i • w i) = ∑ i, ∑ j, c i * c j * associated R (w i) (w j) := by
  rw [← associated_eq_self_apply ℝ R]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [FiniteDimensional ℝ V] in
private theorem tendsto_associated {Q : ι → QuadraticForm ℝ V} {Q₀ : QuadraticForm ℝ V}
    (h : ∀ x, Tendsto (fun t => Q t x) l (𝓝 (Q₀ x))) (x y : V) :
    Tendsto (fun t => associated (Q t) x y) l (𝓝 (associated Q₀ x y)) := by
  simp only [associated_apply]
  exact (((h (x + y)).sub (h x)).sub (h y)).const_smul _

private theorem eventually_pos_of_tendsto {Q : ι → QuadraticForm ℝ V} {Q₀ : QuadraticForm ℝ V}
    (h : ∀ x, Tendsto (fun t => Q t x) l (𝓝 (Q₀ x))) {P : Submodule ℝ V}
    (hP : ∀ x ∈ P, x ≠ 0 → 0 < Q₀ x) : ∀ᶠ t in l, ∀ x ∈ P, x ≠ 0 → 0 < Q t x := by
  let b := Module.finBasis ℝ P
  let w : Fin (finrank ℝ P) → V := fun i => b i
  let G : QuadraticForm ℝ V → (Fin (finrank ℝ P) → ℝ) → ℝ := fun R c => R (∑ i, c i • w i)
  have hG : ∀ R c, G R c = ∑ i, ∑ j, c i * c j * associated R (w i) (w j) :=
    fun R c => apply_sum_smul R w c
  have hmem : ∀ c : Fin (finrank ℝ P) → ℝ, ∑ i, c i • w i ∈ P := fun c =>
    Submodule.sum_mem _ fun i _ => P.smul_mem _ (b i).2
  have hne : ∀ c : Fin (finrank ℝ P) → ℝ, c ≠ 0 → ∑ i, c i • w i ≠ 0 := by
    intro c hc h0
    apply hc
    have : b.equivFun.symm c = 0 := by
      ext
      simpa [Module.Basis.equivFun_symm_apply, w] using h0
    exact b.equivFun.symm.injective (this.trans (map_zero _).symm)
  let K := Metric.sphere (0 : Fin (finrank ℝ P) → ℝ) 1
  have hK : IsCompact K := isCompact_sphere 0 1
  have hcont : Continuous (G Q₀) := by
    have : G Q₀ = fun c => ∑ i, ∑ j, c i * c j * associated Q₀ (w i) (w j) := funext (hG Q₀)
    rw [this]
    fun_prop
  obtain ⟨ε, hε, hεK⟩ := hK.exists_forall_le' (f := G Q₀) hcont.continuousOn (a := 0)
    fun c (hc : c ∈ K) =>
    hP _ (hmem c) (hne c (by rintro rfl; simp [K] at hc))
  let D : ι → ℝ := fun t =>
    ∑ i, ∑ j, |associated (Q t) (w i) (w j) - associated Q₀ (w i) (w j)|
  have hD : Tendsto D l (𝓝 0) := by
    have : Tendsto D l (𝓝 (∑ i, ∑ j,
        |associated Q₀ (w i) (w j) - associated Q₀ (w i) (w j)|)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((tendsto_associated h _ _).sub_const _).abs
    simpa using this
  filter_upwards [(tendsto_order.1 hD).2 ε hε] with t ht x hx hx0
  have hbound : ∀ c ∈ K, G Q₀ c - D t ≤ G (Q t) c := by
    intro c hc
    have hc1 : ∀ i, |c i| ≤ 1 := fun i => by
      have := norm_le_pi_norm c i
      simp only [K, mem_sphere_iff_norm, sub_zero] at hc
      simpa [Real.norm_eq_abs, hc] using this
    rw [hG, hG]
    have : |∑ i, ∑ j, c i * c j * associated (Q t) (w i) (w j) -
        ∑ i, ∑ j, c i * c j * associated Q₀ (w i) (w j)| ≤ D t := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, abs_mul, abs_mul]
      calc |c i| * |c j| * |associated (Q t) (w i) (w j) - associated Q₀ (w i) (w j)|
          ≤ 1 * 1 * |associated (Q t) (w i) (w j) - associated Q₀ (w i) (w j)| := by
            gcongr
            exacts [hc1 i, hc1 j]
        _ = _ := by ring
    linarith [(abs_le.1 this).1]
  set c := b.equivFun ⟨x, hx⟩
  have hxc : ∑ i, c i • w i = x := by
    calc ∑ i, c i • w i = ((∑ i, c i • b i : P) : V) := by simp [w]
      _ = x := by rw [b.sum_equivFun]
  have hc0 : c ≠ 0 := by
    intro h0
    apply hx0
    rw [← hxc, h0]
    simp
  have hr : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hcK : ‖c‖⁻¹ • c ∈ K := by
    simp [K, norm_smul, hr.ne']
  have hpos : 0 < G (Q t) (‖c‖⁻¹ • c) := by linarith [hbound _ hcK, hεK _ hcK]
  have : G (Q t) (‖c‖⁻¹ • c) = (‖c‖⁻¹ * ‖c‖⁻¹) * Q t x := by
    simp only [G, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hxc,
      QuadraticMap.map_smul]
  rw [this] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

/-- **Lower semicontinuity of `sigPos`**: let $V$ be a finite-dimensional real vector space,
$(Q_t)_{t \in \iota}$ (`Q`) a family of quadratic forms on $V$, $Q_0$ (`Q₀`) a quadratic form on
$V$ and $l$ a filter on $\iota$. If $Q_t(x) \to Q_0(x)$ along $l$ for every $x \in V$, then
eventually along $l$ the positive index of $Q_t$ is at least that of $Q_0$:
$\operatorname{sigPos}(Q_0) \le \operatorname{sigPos}(Q_t)$. -/
theorem eventually_sigPos_le_of_tendsto {Q : ι → QuadraticForm ℝ V} {Q₀ : QuadraticForm ℝ V}
    (h : ∀ x, Tendsto (fun t => Q t x) l (𝓝 (Q₀ x))) :
    ∀ᶠ t in l, sigPos Q₀ ≤ sigPos (Q t) := by
  obtain ⟨P, -, hP, hpos⟩ := exists_le_finrank_eq_sigPos_restrict (Q := Q₀) ⊤
  rw [sigPos_restrict_top] at hP
  filter_upwards [eventually_pos_of_tendsto h hpos] with t ht
  rw [← hP, ← sigPos_restrict_top]
  exact finrank_le_sigPos_restrict le_top ht

/-- **Lower semicontinuity of `sigNeg`**: let $V$ be a finite-dimensional real vector space,
$(Q_t)_{t \in \iota}$ (`Q`) a family of quadratic forms on $V$, $Q_0$ (`Q₀`) a quadratic form on
$V$ and $l$ a filter on $\iota$. If $Q_t(x) \to Q_0(x)$ along $l$ for every $x \in V$, then
eventually along $l$ the negative index of $Q_t$ is at least that of $Q_0$:
$\operatorname{sigNeg}(Q_0) \le \operatorname{sigNeg}(Q_t)$. -/
theorem eventually_sigNeg_le_of_tendsto {Q : ι → QuadraticForm ℝ V} {Q₀ : QuadraticForm ℝ V}
    (h : ∀ x, Tendsto (fun t => Q t x) l (𝓝 (Q₀ x))) :
    ∀ᶠ t in l, sigNeg Q₀ ≤ sigNeg (Q t) := by
  simp only [← sigPos_neg]
  exact eventually_sigPos_le_of_tendsto (Q := fun t => -Q t) fun x => by
    simpa using (h x).neg

/-- **Limit lemma for signatures**: let $V$ be a finite-dimensional real vector space,
$(Q_t)_{t \in \iota}$ (`Q`) a family of quadratic forms on $V$, $Q_0$ (`Q₀`) a quadratic form on
$V$ with trivial radical and $l$ a filter on $\iota$. If $Q_t(x) \to Q_0(x)$ along $l$ for every
$x \in V$, then eventually along $l$ the radical of $Q_t$ is trivial and $Q_t$ has the same
positive and negative indices as $Q_0$: $\operatorname{sigPos}(Q_t) = \operatorname{sigPos}(Q_0)$
and $\operatorname{sigNeg}(Q_t) = \operatorname{sigNeg}(Q_0)$. -/
theorem eventually_radical_eq_bot_and_sig_eq_of_tendsto {Q : ι → QuadraticForm ℝ V}
    {Q₀ : QuadraticForm ℝ V} (h : ∀ x, Tendsto (fun t => Q t x) l (𝓝 (Q₀ x)))
    (h₀ : Q₀.radical = ⊥) :
    ∀ᶠ t in l, (Q t).radical = ⊥ ∧ sigPos (Q t) = sigPos Q₀ ∧ sigNeg (Q t) = sigNeg Q₀ := by
  filter_upwards [eventually_sigPos_le_of_tendsto h, eventually_sigNeg_le_of_tendsto h]
    with t h₁ h₂
  have h₀' := (radical_eq_bot_iff_sigPos_add_sigNeg_eq Q₀).1 h₀
  have h₃ := sigPos_add_sigNeg_le (Q t)
  exact ⟨(radical_eq_bot_iff_sigPos_add_sigNeg_eq _).2 (by omega), by omega, by omega⟩

/-- **Constancy of the signature along a path of nondegenerate forms**: let $S$ be a preconnected
subset of a topological space $X$, $V$ a finite-dimensional real vector space and
$(Q_t)_{t \in X}$ (`Q`) a family of quadratic forms on $V$ such that $t \mapsto Q_t(x)$ is
continuous on $S$ for every $x \in V$ and the radical of $Q_t$ is trivial for every $t \in S$.
Then $\operatorname{sigPos}(Q_{t_1}) = \operatorname{sigPos}(Q_{t_2})$ and
$\operatorname{sigNeg}(Q_{t_1}) = \operatorname{sigNeg}(Q_{t_2})$ for all $t_1, t_2 \in S$, where
`sigPos` and `sigNeg` are the positive and negative indices. -/
theorem sig_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {Q : X → QuadraticForm ℝ V}
    (hcont : ∀ x, ContinuousOn (fun t => Q t x) S) (hrad : ∀ t ∈ S, (Q t).radical = ⊥)
    {t₁ t₂ : X} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    sigPos (Q t₁) = sigPos (Q t₂) ∧ sigNeg (Q t₁) = sigNeg (Q t₂) := by
  have key : ∀ t ∈ S, ∀ᶠ u in 𝓝[S] t, sigPos (Q u) = sigPos (Q t) ∧
      sigNeg (Q u) = sigNeg (Q t) := fun t ht => by
    filter_upwards [eventually_radical_eq_bot_and_sig_eq_of_tendsto
      (fun x => hcont x t ht) (hrad t ht)] with u hu using hu.2
  refine ⟨hS.constant (f := fun t => sigPos (Q t)) (fun t ht => ?_) ht₁ ht₂,
    hS.constant (f := fun t => sigNeg (Q t)) (fun t ht => ?_) ht₁ ht₂⟩
  · rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    filter_upwards [key t ht] with u hu using hu.1
  · rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    filter_upwards [key t ht] with u hu using hu.2

end Semicontinuity

end QuadraticForm

namespace LinearMap.BilinForm

open QuadraticForm Filter Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V}

omit [FiniteDimensional ℝ V] in
/-- A symmetric real bilinear form `B` is nondegenerate if and only if the radical of the
quadratic form `x ↦ B x x` is trivial. -/
theorem nondegenerate_iff_radical_eq_bot (hB : B.IsSymm) :
    B.Nondegenerate ↔ B.toQuadraticMap.radical = ⊥ := by
  rw [← QuadraticMap.nondegenerate_iff_radical_eq_bot,
    ← QuadraticMap.nondegenerate_associated_iff, QuadraticMap.associated_left_inverse ℝ hB.eq]

/-- **Nondegeneracy via the signature**: a symmetric real bilinear form `B` on a
finite-dimensional space `V` is nondegenerate if and only if
`sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = finrank V`. -/
theorem nondegenerate_iff_sigPos_add_sigNeg_eq (hB : B.IsSymm) :
    B.Nondegenerate ↔ sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = finrank ℝ V := by
  rw [nondegenerate_iff_radical_eq_bot hB, radical_eq_bot_iff_sigPos_add_sigNeg_eq]

/-- **Positive definiteness via the signature**: for a bilinear form $B$ on a finite-dimensional
real vector space $V$, $0 < B(x, x)$ for every nonzero $x \in V$ if and only if the positive index
(`sigPos`) of the quadratic form $x \mapsto B(x, x)$ (`B.toQuadraticMap`) equals $\dim V$. -/
theorem pos_iff_sigPos_eq_finrank :
    (∀ x, x ≠ 0 → 0 < B x x) ↔ sigPos B.toQuadraticMap = finrank ℝ V := by
  rw [← posDef_iff_sigPos_eq_finrank]
  rfl

section OrthogonalSum

variable {W₁ W₂ : Submodule ℝ V}

omit [FiniteDimensional ℝ V] in
private theorem polar_eq_zero_of_isSymm (hB : B.IsSymm)
    (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) :
    ∀ x ∈ W₁, ∀ y ∈ W₂, QuadraticMap.polar B.toQuadraticMap x y = 0 := fun x hx y hy => by
  rw [LinearMap.BilinMap.polar_toQuadraticMap, hB.eq y x, horth x hx y hy, add_zero]

/-- **Additivity of `sigPos` over an orthogonal decomposition**: let $B$ be a symmetric bilinear
form on a finite-dimensional real vector space $V$. If $W_1$ and $W_2$ are complementary subspaces
of $V$, $V = W_1 \oplus W_2$ (`IsCompl`), with $B(x, y) = 0$ for all $x \in W_1$, $y \in W_2$,
then the positive index of $B$ (of $x \mapsto B(x, x)$) is the sum of those of the restrictions
`B.restrict W₁` and `B.restrict W₂`. -/
theorem sigPos_eq_add_of_isCompl (hB : B.IsSymm) (hc : IsCompl W₁ W₂)
    (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) :
    sigPos B.toQuadraticMap =
      sigPos (B.restrict W₁).toQuadraticMap + sigPos (B.restrict W₂).toQuadraticMap :=
  QuadraticForm.sigPos_eq_add_of_isCompl hc (polar_eq_zero_of_isSymm hB horth)

/-- **Additivity of `sigNeg` over an orthogonal decomposition**: let $B$ be a symmetric bilinear
form on a finite-dimensional real vector space $V$. If $W_1$ and $W_2$ are complementary subspaces
of $V$, $V = W_1 \oplus W_2$ (`IsCompl`), with $B(x, y) = 0$ for all $x \in W_1$, $y \in W_2$,
then the negative index of $B$ (of $x \mapsto B(x, x)$) is the sum of those of the restrictions
`B.restrict W₁` and `B.restrict W₂`. -/
theorem sigNeg_eq_add_of_isCompl (hB : B.IsSymm) (hc : IsCompl W₁ W₂)
    (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) :
    sigNeg B.toQuadraticMap =
      sigNeg (B.restrict W₁).toQuadraticMap + sigNeg (B.restrict W₂).toQuadraticMap :=
  QuadraticForm.sigNeg_eq_add_of_isCompl hc (polar_eq_zero_of_isSymm hB horth)

/-- Let $B$ be a symmetric bilinear form on a finite-dimensional real vector space $V$. If $W_1$
and $W_2$ are complementary subspaces of $V$, $V = W_1 \oplus W_2$ (`IsCompl`), with
$B(x, y) = 0$ for all $x \in W_1$, $y \in W_2$, then $B$ is nondegenerate if and only if both
restrictions `B.restrict W₁` and `B.restrict W₂` are. -/
theorem nondegenerate_iff_of_isCompl (hB : B.IsSymm) (hc : IsCompl W₁ W₂)
    (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) :
    B.Nondegenerate ↔ (B.restrict W₁).Nondegenerate ∧ (B.restrict W₂).Nondegenerate := by
  rw [nondegenerate_iff_radical_eq_bot hB, nondegenerate_iff_radical_eq_bot (hB.restrict W₁),
    nondegenerate_iff_radical_eq_bot (hB.restrict W₂)]
  exact QuadraticForm.radical_eq_bot_iff_of_isCompl hc (polar_eq_zero_of_isSymm hB horth)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Submodule ℝ V}

omit [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] in
private theorem polar_eq_zero_of_pairwise
    (horth : Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, B x y = 0) :
    Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, QuadraticMap.polar B.toQuadraticMap x y = 0 :=
  fun i j hij x hx y hy => by
    rw [LinearMap.BilinMap.polar_toQuadraticMap, horth hij x hx y hy,
      horth hij.symm y hy x hx, add_zero]

/-- **Additivity of `sigPos` over an orthogonal direct sum**: let $B$ be a bilinear form on a
finite-dimensional real vector space $V$. If $V$ is the internal direct sum of subspaces $W_i$
(`W i`), indexed by a finite type, with $B(x, y) = 0$ for $x \in W_i$, $y \in W_j$, $i \ne j$, then
the positive index of $B$ (of $x \mapsto B(x, x)$) is the sum of those of the restrictions
`B.restrict (W i)`. -/
theorem sigPos_eq_sum_of_isInternal (hW : DirectSum.IsInternal W)
    (horth : Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, B x y = 0) :
    sigPos B.toQuadraticMap = ∑ i, sigPos (B.restrict (W i)).toQuadraticMap :=
  QuadraticForm.sigPos_eq_sum_of_isInternal hW (polar_eq_zero_of_pairwise horth)

/-- **Additivity of `sigNeg` over an orthogonal direct sum**: let $B$ be a bilinear form on a
finite-dimensional real vector space $V$. If $V$ is the internal direct sum of subspaces $W_i$
(`W i`), indexed by a finite type, with $B(x, y) = 0$ for $x \in W_i$, $y \in W_j$, $i \ne j$, then
the negative index of $B$ (of $x \mapsto B(x, x)$) is the sum of those of the restrictions
`B.restrict (W i)`. -/
theorem sigNeg_eq_sum_of_isInternal (hW : DirectSum.IsInternal W)
    (horth : Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, B x y = 0) :
    sigNeg B.toQuadraticMap = ∑ i, sigNeg (B.restrict (W i)).toQuadraticMap :=
  QuadraticForm.sigNeg_eq_sum_of_isInternal hW (polar_eq_zero_of_pairwise horth)

omit [Fintype ι] in
/-- Let $B$ be a symmetric bilinear form on a finite-dimensional real vector space $V$. If $V$ is
the internal direct sum of subspaces $W_i$ (`W i`), indexed by a finite type, with $B(x, y) = 0$
for $x \in W_i$, $y \in W_j$, $i \ne j$, then $B$ is nondegenerate if and only if every restriction
`B.restrict (W i)` is. -/
theorem nondegenerate_iff_of_isInternal [Finite ι] (hB : B.IsSymm) (hW : DirectSum.IsInternal W)
    (horth : Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, B x y = 0) :
    B.Nondegenerate ↔ ∀ i, (B.restrict (W i)).Nondegenerate := by
  rw [nondegenerate_iff_radical_eq_bot hB,
    QuadraticForm.radical_eq_bot_iff_of_isInternal hW (polar_eq_zero_of_pairwise horth)]
  exact forall_congr' fun i => (nondegenerate_iff_radical_eq_bot (hB.restrict (W i))).symm

end OrthogonalSum

section Transport

variable {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {B' : LinearMap.BilinForm ℝ V'} {c : ℝ}

omit [FiniteDimensional ℝ V]

/-- If a linear equivalence `e` satisfies `B' (e x) (e y) = c * B x y` with `c > 0`, then `B'`
and `B` have the same positive index. -/
theorem sigPos_eq_of_map_eq_mul_of_pos (e : V ≃ₗ[ℝ] V') (hc : 0 < c)
    (h : ∀ x y, B' (e x) (e y) = c * B x y) :
    sigPos B'.toQuadraticMap = sigPos B.toQuadraticMap :=
  QuadraticForm.sigPos_eq_of_map_eq_mul_of_pos e hc fun x => h x x

/-- If a linear equivalence `e` satisfies `B' (e x) (e y) = c * B x y` with `c > 0`, then `B'`
and `B` have the same negative index. -/
theorem sigNeg_eq_of_map_eq_mul_of_pos (e : V ≃ₗ[ℝ] V') (hc : 0 < c)
    (h : ∀ x y, B' (e x) (e y) = c * B x y) :
    sigNeg B'.toQuadraticMap = sigNeg B.toQuadraticMap :=
  QuadraticForm.sigNeg_eq_of_map_eq_mul_of_pos e hc fun x => h x x

/-- If a linear equivalence `e` satisfies `B' (e x) (e y) = c * B x y` with `c < 0`, then the
positive index of `B'` is the negative index of `B`. -/
theorem sigPos_eq_sigNeg_of_map_eq_mul_of_neg (e : V ≃ₗ[ℝ] V') (hc : c < 0)
    (h : ∀ x y, B' (e x) (e y) = c * B x y) :
    sigPos B'.toQuadraticMap = sigNeg B.toQuadraticMap :=
  QuadraticForm.sigPos_eq_sigNeg_of_map_eq_mul_of_neg e hc fun x => h x x

/-- If a linear equivalence `e` satisfies `B' (e x) (e y) = c * B x y` with `c < 0`, then the
negative index of `B'` is the positive index of `B`. -/
theorem sigNeg_eq_sigPos_of_map_eq_mul_of_neg (e : V ≃ₗ[ℝ] V') (hc : c < 0)
    (h : ∀ x y, B' (e x) (e y) = c * B x y) :
    sigNeg B'.toQuadraticMap = sigPos B.toQuadraticMap :=
  QuadraticForm.sigNeg_eq_sigPos_of_map_eq_mul_of_neg e hc fun x => h x x

/-- If a linear equivalence `e` satisfies `B' (e x) (e y) = c * B x y` with `c ≠ 0`, then `B'`
is nondegenerate if and only if `B` is. -/
theorem nondegenerate_iff_of_map_eq_mul (e : V ≃ₗ[ℝ] V') (hc : c ≠ 0)
    (h : ∀ x y, B' (e x) (e y) = c * B x y) : B'.Nondegenerate ↔ B.Nondegenerate := by
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · refine e.map_eq_zero_iff.1 (hl (e x) fun y' => ?_)
      obtain ⟨y, rfl⟩ := e.surjective y'
      rw [h, hx, mul_zero]
    · refine e.map_eq_zero_iff.1 (hr (e y) fun x' => ?_)
      obtain ⟨x, rfl⟩ := e.surjective x'
      rw [h, hy, mul_zero]
  · rintro ⟨hl, hr⟩
    refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective x'
      rw [hl x fun y => (mul_eq_zero.1 ((h x y).symm.trans (hx' (e y)))).resolve_left hc,
        map_zero]
    · obtain ⟨y, rfl⟩ := e.surjective y'
      rw [hr y fun x => (mul_eq_zero.1 ((h x y).symm.trans (hy' (e x)))).resolve_left hc,
        map_zero]

end Transport

section Semicontinuity

variable {ι : Type*} {l : Filter ι}

/-- **Lower semicontinuity of the indices**: let $V$ be a finite-dimensional real vector space,
$(B_t)_{t \in \iota}$ (`B`) a family of bilinear forms on $V$, $B_0$ (`B₀`) a bilinear form on $V$
and $l$ a filter on $\iota$. If $B_t(x, y) \to B_0(x, y)$ along $l$ for all $x, y \in V$, then
eventually along $l$ the positive and negative indices of $x \mapsto B_t(x, x)$ are at least those
of $x \mapsto B_0(x, x)$. -/
theorem eventually_sig_le_of_tendsto {B : ι → LinearMap.BilinForm ℝ V}
    {B₀ : LinearMap.BilinForm ℝ V}
    (h : ∀ x y, Tendsto (fun t => B t x y) l (𝓝 (B₀ x y))) :
    ∀ᶠ t in l, sigPos B₀.toQuadraticMap ≤ sigPos (B t).toQuadraticMap ∧
      sigNeg B₀.toQuadraticMap ≤ sigNeg (B t).toQuadraticMap :=
  (QuadraticForm.eventually_sigPos_le_of_tendsto (Q := fun t => (B t).toQuadraticMap)
    (Q₀ := B₀.toQuadraticMap) fun x => h x x).and
    (QuadraticForm.eventually_sigNeg_le_of_tendsto (Q := fun t => (B t).toQuadraticMap)
      (Q₀ := B₀.toQuadraticMap) fun x => h x x)

/-- **Lower semicontinuity of the indices**: let $V$ be a finite-dimensional real vector space,
$X$ a topological space, $(B_t)_{t \in X}$ (`B`) a family of bilinear forms on $V$ and $t_0 \in X$.
If $t \mapsto B_t(x, y)$ is continuous at $t_0$ for all $x, y \in V$, then for all $t$ in some
neighbourhood of $t_0$ the positive and negative indices of $x \mapsto B_t(x, x)$ are at least
those of $x \mapsto B_{t_0}(x, x)$. -/
theorem eventually_sig_le {X : Type*} [TopologicalSpace X] {B : X → LinearMap.BilinForm ℝ V}
    {t₀ : X}
    (h : ∀ x y, ContinuousAt (fun t => B t x y) t₀) :
    ∀ᶠ t in 𝓝 t₀, sigPos (B t₀).toQuadraticMap ≤ sigPos (B t).toQuadraticMap ∧
      sigNeg (B t₀).toQuadraticMap ≤ sigNeg (B t).toQuadraticMap :=
  eventually_sig_le_of_tendsto h

/-- **Constancy of the indices along a path of nondegenerate forms**: let $S$ be a preconnected
subset of a topological space $X$, $V$ a finite-dimensional real vector space and
$(B_t)_{t \in X}$ (`B`) a family of bilinear forms on $V$ such that $t \mapsto B_t(x, y)$ is
continuous on $S$ for all $x, y \in V$ and $B_t$ is symmetric and nondegenerate for every
$t \in S$. Then for all $t_1, t_2 \in S$ the quadratic forms $x \mapsto B_{t_1}(x, x)$ and
$x \mapsto B_{t_2}(x, x)$ have the same positive and the same negative index. -/
theorem sig_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {B : X → LinearMap.BilinForm ℝ V}
    (hcont : ∀ x y, ContinuousOn (fun t => B t x y) S) (hB : ∀ t ∈ S, (B t).IsSymm)
    (hnd : ∀ t ∈ S, (B t).Nondegenerate) {t₁ t₂ : X} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    sigPos (B t₁).toQuadraticMap = sigPos (B t₂).toQuadraticMap ∧
      sigNeg (B t₁).toQuadraticMap = sigNeg (B t₂).toQuadraticMap :=
  QuadraticForm.sig_eq_of_isPreconnected hS (Q := fun t => (B t).toQuadraticMap)
    (fun x => hcont x x)
    (fun t ht => (nondegenerate_iff_radical_eq_bot (hB t ht)).1 (hnd t ht)) ht₁ ht₂

/-- **Limit lemma for signatures**: let $V$ be a finite-dimensional real vector space,
$(B_t)_{t \in \iota}$ (`B`) a family of bilinear forms on $V$, $B_0$ (`B₀`) a symmetric
nondegenerate bilinear form on $V$ and $l$ a filter on $\iota$. If $B_t(x, y) \to B_0(x, y)$ along
$l$ for all $x, y \in V$ and $B_t$ is eventually symmetric along $l$, then eventually along $l$ the
form $B_t$ is nondegenerate and $x \mapsto B_t(x, x)$ has the same positive and negative indices
as $x \mapsto B_0(x, x)$. -/
theorem eventually_nondegenerate_and_sig_eq_of_tendsto {B : ι → LinearMap.BilinForm ℝ V}
    {B₀ : LinearMap.BilinForm ℝ V} (h : ∀ x y, Tendsto (fun t => B t x y) l (𝓝 (B₀ x y)))
    (hB : ∀ᶠ t in l, (B t).IsSymm) (hB₀ : B₀.IsSymm) (h₀ : B₀.Nondegenerate) :
    ∀ᶠ t in l, (B t).Nondegenerate ∧
      sigPos (B t).toQuadraticMap = sigPos B₀.toQuadraticMap ∧
      sigNeg (B t).toQuadraticMap = sigNeg B₀.toQuadraticMap := by
  filter_upwards [QuadraticForm.eventually_radical_eq_bot_and_sig_eq_of_tendsto
    (Q := fun t => (B t).toQuadraticMap) (Q₀ := B₀.toQuadraticMap) (fun x => h x x)
    ((nondegenerate_iff_radical_eq_bot hB₀).1 h₀), hB] with t ht hs
  exact ⟨(nondegenerate_iff_radical_eq_bot hs).2 ht.1, ht.2⟩

/-- **Limit lemma for signatures**: let $V$ be a finite-dimensional real vector space, $X$ a
topological space, $(B_t)_{t \in X}$ (`B`) a family of symmetric bilinear forms on $V$ and
$t_0 \in X$ with $B_{t_0}$ nondegenerate. If $t \mapsto B_t(x, y)$ is continuous at $t_0$ for all
$x, y \in V$, then for all $t$ in some neighbourhood of $t_0$ the form $B_t$ is nondegenerate and
$x \mapsto B_t(x, x)$ has the same positive and negative indices as $x \mapsto B_{t_0}(x, x)$. -/
theorem eventually_nondegenerate_and_sig_eq {X : Type*} [TopologicalSpace X]
    {B : X → LinearMap.BilinForm ℝ V} {t₀ : X} (h : ∀ x y, ContinuousAt (fun t => B t x y) t₀)
    (hB : ∀ t, (B t).IsSymm) (h₀ : (B t₀).Nondegenerate) :
    ∀ᶠ t in 𝓝 t₀, (B t).Nondegenerate ∧
      sigPos (B t).toQuadraticMap = sigPos (B t₀).toQuadraticMap ∧
      sigNeg (B t).toQuadraticMap = sigNeg (B t₀).toQuadraticMap :=
  eventually_nondegenerate_and_sig_eq_of_tendsto h (Eventually.of_forall hB) (hB t₀) h₀

/-- **One-sided limit lemma for signatures**: let $V$ be a finite-dimensional real vector space,
$(B_t)_{t \in \mathbb{R}}$ (`B`) a family of bilinear forms on $V$, $\bar{B}$ (`B₀`) a symmetric
nondegenerate bilinear form on $V$ and $t_0 \in \mathbb{R}$. If $B_t(x, y) \to \bar{B}(x, y)$ as
$t \to t_0$ with $t > t_0$, for all $x, y \in V$, and $B_t$ is symmetric for every $t > t_0$, then
for all $t > t_0$ close enough to $t_0$ the form $B_t$ is nondegenerate and $x \mapsto B_t(x, x)$
has the same positive and negative indices as $x \mapsto \bar{B}(x, x)$. -/
theorem eventually_nhdsGT_nondegenerate_and_sig_eq {B : ℝ → LinearMap.BilinForm ℝ V}
    {B₀ : LinearMap.BilinForm ℝ V} {t₀ : ℝ}
    (h : ∀ x y, Tendsto (fun t => B t x y) (𝓝[>] t₀) (𝓝 (B₀ x y)))
    (hB : ∀ t, t₀ < t → (B t).IsSymm) (hB₀ : B₀.IsSymm) (h₀ : B₀.Nondegenerate) :
    ∀ᶠ t in 𝓝[>] t₀, (B t).Nondegenerate ∧
      sigPos (B t).toQuadraticMap = sigPos B₀.toQuadraticMap ∧
      sigNeg (B t).toQuadraticMap = sigNeg B₀.toQuadraticMap :=
  eventually_nondegenerate_and_sig_eq_of_tendsto h
    (eventually_nhdsWithin_of_forall fun t ht => hB t ht) hB₀ h₀

end Semicontinuity

end LinearMap.BilinForm
