/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.ChowStar
public import MathlibExt.Combinatorics.Matroid.ChowDeletion
public import MathlibExt.Combinatorics.Matroid.SubmodularClass
public import MathlibExt.RingTheory.PoincareDuality.Basic
public import MathlibExt.RingTheory.PoincareDuality.TensorProduct
import Mathlib.Tactic.LinearCombination

/-!
# The summands of the semi-small decomposition of the Chow ring of a matroid

Following T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small
decomposition of the Chow ring of a matroid*, Adv. Math. 409 (2022) (arXiv:2002.03341),
cited as BHMPW below, Section 3 (BHMPW write the Chow ring of `M` as `CH(M)` with an underline,
and the cited statements are those about it): for an element `i` of the ground set of a matroid
`M`, let `θ_i` be the deletion pullback `A*(M ＼ i)_ℝ → A*(M)_ℝ` and `S_i` the set of nonempty
proper flats `F` of `M ＼ i` such that `F` and `F ∪ i` are flats of `M`. This file defines the
subspaces

* `deletionSummand M i q = θ_i(A^q(M ＼ i)_ℝ)`,
* `flatSummand F (q + 1) = x_{F ∪ i} θ_i(A^q(M ＼ i)_ℝ)` for `F ∈ S_i`,
* `coloopSummand M i (q + 1) = x_{E \ i} θ_i(A^q(M ＼ i)_ℝ)`,

of the Chow ring of `M`, and the linear map
`Φ_F = ψ^{F ∪ i} ∘ (id ⊗ θ_i^{F ∪ i}) : A*(M ／ (F ∪ i))_ℝ ⊗ A*(M ↾ F)_ℝ → A*(M)_ℝ`
(`flatSummandEmbedding`), where `θ_i^{F ∪ i}` is the deletion pullback of `M ↾ (F ∪ i)` at `i`
composed with the identification `(M ↾ (F ∪ i)) ＼ i = M ↾ F`. It proves, without any Poincaré
duality hypothesis:

* `Φ_F` maps the degree `q` part of the tensor product onto `flatSummand F (q + 1)`
  (`map_flatSummandEmbedding_tensorGrading`; BHMPW, Proposition 3.5 (2));
* the degree formula `deg_M (Φ_F u · Φ_F v) = -(deg ⊗ deg)(u v)`
  (`chowDegree_flatSummandEmbedding_mul`; BHMPW, Proposition 3.7 (2));
* the vanishing of `flatSummand F` in degree `rk M - 1` (`flatSummand_eq_bot`; BHMPW,
  Remark 3.6);
* that the summands span the Chow ring (`gradedPiece_le_sup_summands`), the products of
  distinct summands that vanish in the top degree, and the intertwining of `θ_i(ℓ(c))` with
  `Φ_F` (`deletionPullback_ellClass_mul_flatSummandEmbedding`).

The Poincaré duality of the Chow ring and the resulting direct sum decompositions are proved in
`MathlibExt.Combinatorics.Matroid.ChowPoincareDuality`.
-/

@[expose] public section

open TensorProduct

namespace MathlibExt.RingTheory.PoincareDuality

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- In a Poincaré duality algebra `R` (a commutative real algebra with
`IsPoincareDualityAlgebra A r deg`, for a grading `A`, top degree `r` and degree map `deg`), an
element $a$ with $\deg(a b) = 0$ for every $b$ is zero. -/
theorem IsPoincareDualityAlgebra.eq_zero_of_forall_deg_mul {A : ℕ → Submodule ℝ R} {r : ℕ}
    {deg : R →ₗ[ℝ] ℝ} (hA : IsPoincareDualityAlgebra A r deg) {a : R}
    (h : ∀ b, deg (a * b) = 0) : a = 0 := by
  have key : ∀ q ∈ Finset.range (r + 1), hA.proj q a = 0 := by
    intro q hq
    have hq' : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    refine hA.eq_zero_of_deg_mul q hq' _ (hA.proj_mem q a) fun b hb => ?_
    have hsum : deg (a * b) = ∑ p ∈ Finset.range (r + 1), deg (hA.proj p a * b) := by
      conv_lhs => rw [← hA.sum_proj a]
      rw [Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single q (fun p _ hpq => hA.deg_mul_eq_zero (hA.proj_mem p a) hb
      (by omega)) (fun h => absurd hq h)] at hsum
    rw [← hsum, h b]
  rw [← hA.sum_proj a]
  exact Finset.sum_eq_zero key

/-- An element of the supremum of a finite family of submodules is a sum of elements of the
members. -/
theorem exists_sum_eq_of_mem_iSup {ι N : Type*} [Fintype ι] [AddCommMonoid N] [Module ℝ N]
    {X : ι → Submodule ℝ N} {a : N} (ha : a ∈ ⨆ k, X k) :
    ∃ f : ι → N, (∀ k, f k ∈ X k) ∧ ∑ k, f k = a := by
  classical
  refine Submodule.iSup_induction X
    (motive := fun a => ∃ f : ι → N, (∀ k, f k ∈ X k) ∧ ∑ k, f k = a) ha ?_ ?_ ?_
  · intro k x hx
    refine ⟨Pi.single k x, fun l => ?_, by simp⟩
    rcases eq_or_ne l k with rfl | h
    · simpa using hx
    · simp [h]
  · exact ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
  · rintro x y ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, fun k => Submodule.add_mem _ (hf k) (hg k), by
      simp [Finset.sum_add_distrib]⟩

/-- **Orthogonal families of nondegenerate subspaces.** Let `R` be a commutative real algebra,
`deg : R →ₗ[ℝ] ℝ` a linear map and $X_k$, $Y_k$ (`X k`, `Y k`; `k` in a finite type) subspaces of
`R` such that $\deg(x y) = 0$ for $x \in X_k$, $y \in Y_l$ with $k \ne l$, and such that the pairing
of $X_k$ with $Y_k$ given by $\deg(x y)$ has trivial left kernel. An element of $\sum_k X_k$
($\bigvee_k X_k$) that pairs to zero with every $Y_k$ is zero. -/
theorem eq_zero_of_orthogonal {ι : Type*} [Finite ι] (deg : R →ₗ[ℝ] ℝ)
    (X Y : ι → Submodule ℝ R)
    (horth : ∀ k l, k ≠ l → ∀ x ∈ X k, ∀ y ∈ Y l, deg (x * y) = 0)
    (hnd : ∀ k, ∀ x ∈ X k, (∀ y ∈ Y k, deg (x * y) = 0) → x = 0)
    {a : R} (ha : a ∈ ⨆ k, X k) (h : ∀ k, ∀ y ∈ Y k, deg (a * y) = 0) : a = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨f, hf, rfl⟩ := exists_sum_eq_of_mem_iSup ha
  have hk : ∀ k, f k = 0 := fun k => hnd k _ (hf k) fun y hy => by
    have := h k y hy
    rwa [Finset.sum_mul, map_sum, Finset.sum_eq_single k
      (fun l _ hl => horth l k hl _ (hf l) y hy) (by simp)] at this
  simp [hk]

/-- **Orthogonal families of nondegenerate subspaces are independent.** For a commutative real
algebra `R`, a linear map `deg : R →ₗ[ℝ] ℝ` and families `X`, `Y` of subspaces $X_k$, $Y_k$ of `R`
indexed by any type, under the hypotheses `horth` and `hnd` of `eq_zero_of_orthogonal`
($\deg(x y) = 0$ for $x \in X_k$, $y \in Y_l$ with $k \ne l$, and trivial left kernel of the pairing
of $X_k$ with $Y_k$ given by $\deg(x y)$), the family `X` is independent. -/
theorem iSupIndep_of_orthogonal {ι : Type*} (deg : R →ₗ[ℝ] ℝ) (X Y : ι → Submodule ℝ R)
    (horth : ∀ k l, k ≠ l → ∀ x ∈ X k, ∀ y ∈ Y l, deg (x * y) = 0)
    (hnd : ∀ k, ∀ x ∈ X k, (∀ y ∈ Y k, deg (x * y) = 0) → x = 0) : iSupIndep X := by
  rw [iSupIndep_def]
  intro k
  rw [Submodule.disjoint_def]
  intro x hx hx'
  refine hnd k x hx fun y hy => ?_
  have hadd : ∀ a b : R, deg (a * y) = 0 → deg (b * y) = 0 → deg ((a + b) * y) = 0 :=
    fun a b ha hb => by rw [add_mul, map_add, ha, hb, add_zero]
  refine Submodule.iSup_induction _ (motive := fun z => deg (z * y) = 0) hx' (fun l z hz => ?_)
    (by simp) hadd
  exact Submodule.iSup_induction _ (motive := fun z => deg (z * y) = 0) hz
    (fun hl w hw => horth l k hl w hw y hy) (by simp) hadd

section Tensor

variable {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℝ R₁] [CommRing R₂] [Algebra ℝ R₂]
  {A₁ : ℕ → Submodule ℝ R₁} {A₂ : ℕ → Submodule ℝ R₂}

/-- The tensor product grading vanishes above the sum of the top degrees of the factors. -/
theorem tensorGrading_eq_bot_of_lt {r₁ r₂ k : ℕ} (h₁ : ∀ p, r₁ < p → A₁ p = ⊥)
    (h₂ : ∀ q, r₂ < q → A₂ q = ⊥) (hk : r₁ + r₂ < k) : tensorGrading A₁ A₂ k = ⊥ := by
  refine le_bot_iff.mp (tensorGrading_le_iff.mpr fun p q a b hpq ha hb => ?_)
  rcases lt_or_ge r₁ p with hp | hp
  · rw [h₁ p hp, Submodule.mem_bot] at ha
    simp [ha]
  · rw [h₂ q (by omega), Submodule.mem_bot] at hb
    simp [hb]

/-- The tensor product of two multiplicative gradings is multiplicative. -/
theorem mul_mem_tensorGrading
    (hA₁ : ∀ {p q : ℕ} {a b : R₁}, a ∈ A₁ p → b ∈ A₁ q → a * b ∈ A₁ (p + q))
    (hA₂ : ∀ {p q : ℕ} {a b : R₂}, a ∈ A₂ p → b ∈ A₂ q → a * b ∈ A₂ (p + q))
    {a b : ℕ} {u v : R₁ ⊗[ℝ] R₂} (hu : u ∈ tensorGrading A₁ A₂ a)
    (hv : v ∈ tensorGrading A₁ A₂ b) : u * v ∈ tensorGrading A₁ A₂ (a + b) := by
  refine tensorGrading_induction (P := fun u => u * v ∈ tensorGrading A₁ A₂ (a + b))
    ?_ ?_ ?_ ?_ hu
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro u₁ u₂ h₁ h₂
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  · intro c u h
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c h
  · intro p q a₁ b₁ hpq ha₁ hb₁
    refine tensorGrading_induction
      (P := fun v => a₁ ⊗ₜ b₁ * v ∈ tensorGrading A₁ A₂ (a + b)) ?_ ?_ ?_ ?_ hv
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro v₁ v₂ h₁ h₂
      rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂
    · intro c v h
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c h
    · intro p' q' a₂ b₂ hpq' ha₂ hb₂
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      have h := tmul_mem_tensorGrading (A₁ := A₁) (A₂ := A₂) (hA₁ ha₁ ha₂) (hA₂ hb₁ hb₂)
      rwa [show p + p' + (q + q') = a + b by omega] at h

end Tensor

end MathlibExt.RingTheory.PoincareDuality

namespace MathlibExt.Combinatorics.Matroid.Chow

open MvPolynomial MathlibExt.RingTheory.PoincareDuality
open scoped _root_.Matroid

variable {α : Type*}

/-! ### Transport along equalities of matroids -/

section Congr

variable {N N' : _root_.Matroid α}

/-- The identification of the Chow rings of two equal matroids. -/
noncomputable def chowRingCongr (h : N = N') : ChowRing N ≃ₐ[ℝ] ChowRing N' := by
  subst h
  exact AlgEquiv.refl

/-- For equal matroids `N` and `N'` (`h : N = N'`) and a nonempty proper flat `K` of `N`,
`chowRingCongr h` sends the generator $x_K$ (`x N K`) to the generator of the same flat in
`ChowRing N'`. -/
theorem chowRingCongr_x (h : N = N') (K : ProperFlat N) :
    chowRingCongr h (x N K) = x N' ⟨K.1, h ▸ K.2⟩ := by
  subst h
  rfl

/-- For equal matroids `N` and `N'` (`h : N = N'`) and a set `S`, `chowRingCongr h` sends $x_S$
(`xOf N S`) to $x_S$ (`xOf N' S`), where `xOf N S` is the generator attached to `S` when `S` is a
nonempty proper flat of `N`, and $0$ otherwise. -/
theorem chowRingCongr_xOf (h : N = N') (S : Set α) :
    chowRingCongr h (xOf N S) = xOf N' S := by
  subst h
  rfl

/-- For equal matroids `N` and `N'` (`h : N = N'`) and any `j`, `chowRingCongr h` sends the class
$\alpha_{N,j} = \sum_{j \in F} x_F$ (`alphaClass N j`; the sum over the nonempty proper flats $F$ of
$N$, with $x_F$ the generator `x N F`) to $\alpha_{N',j}$ (`alphaClass N' j`). -/
theorem chowRingCongr_alphaClass (h : N = N') (j : α) :
    chowRingCongr h (alphaClass N j) = alphaClass N' j := by
  subst h
  rfl

/-- For equal matroids `N` and `N'` (`h : N = N'`) and `c : Set α → ℝ`, `chowRingCongr h` sends the
class $\ell_N(c) = \sum_F c(F)\,x_F$ (`ellClass N c`; the sum over the nonempty proper flats $F$ of
$N$, with $x_F$ the generator `x N F`) to $\ell_{N'}(c)$ (`ellClass N' c`). -/
theorem chowRingCongr_ellClass (h : N = N') (c : Set α → ℝ) :
    chowRingCongr h (ellClass N c) = ellClass N' c := by
  subst h
  rfl

/-- `chowRingCongr` preserves the graded pieces. -/
theorem chowRingCongr_mem_gradedPiece (h : N = N') {q : ℕ} {a : ChowRing N}
    (ha : a ∈ gradedPiece N q) : chowRingCongr h a ∈ gradedPiece N' q := by
  subst h
  exact ha

/-- For equal finite loopless matroids `N` and `N'` (`h : N = N'`) of rank $r + 1$,
$r \in \mathbb{N}$ (`hr : N.eRank = r + 1` and `hr' : N'.eRank = r + 1`), `chowRingCongr h`
preserves the degree maps: `chowDegree N' hr'` sends `chowRingCongr h a` to the value of
`chowDegree N hr` at `a`, for every `a : ChowRing N`. -/
theorem chowDegree_chowRingCongr [N.Finite] [N.Loopless] [N'.Finite] [N'.Loopless] (h : N = N')
    {r : ℕ} (hr : N.eRank = r + 1) (hr' : N'.eRank = r + 1) (a : ChowRing N) :
    chowDegree N' hr' (chowRingCongr h a) = chowDegree N hr a := by
  subst h
  rfl

end Congr

/-! ### Ranks -/

/-- A finite loopless matroid with nonempty ground set has rank `r + 1` for some `r : ℕ`. -/
theorem exists_eRank_eq_add_one (N : _root_.Matroid α) [N.Finite] [N.Loopless]
    (h : N.E.Nonempty) : ∃ r : ℕ, N.eRank = r + 1 := by
  have h1 : 1 ≤ N.eRank := by
    rw [← N.eRk_ground]
    exact _root_.Matroid.one_le_eRk_of_nonempty h subset_rfl
  have htop : N.eRank ≠ ⊤ := by
    rw [← N.eRk_ground]
    exact (N.isRkFinite_set _).eRk_lt_top.ne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  refine ⟨n - 1, ?_⟩
  rw [← hn] at h1 ⊢
  have : 1 ≤ n := by exact_mod_cast h1
  rw [show ((n - 1 : ℕ) : ℕ∞) + 1 = ((n - 1 + 1 : ℕ) : ℕ∞) by push_cast; ring,
    Nat.sub_add_cancel this]

/-- If `i` is a coloop of a matroid `M`, then
$\operatorname{rk}(M \setminus \{i\}) + 1 = \operatorname{rk}(M)$, where $\operatorname{rk}$ is the
rank `eRank`. -/
theorem eRank_deleteElem_add_one_of_isColoop {M : _root_.Matroid α} {i : α}
    (hic : M.IsColoop i) : (M ＼ {i}).eRank + 1 = M.eRank := by
  have hi := hic.mem_ground
  rw [_root_.Matroid.eRank_deleteElem, ← M.eRk_ground]
  have hcl : i ∉ M.closure (M.E \ {i}) := fun h =>
    ((_root_.Matroid.not_isColoop_iff_mem_closure hi).mpr h) hic
  rw [← _root_.Matroid.eRk_insert_eq_add_one ⟨hi, hcl⟩, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem hi]


/-! ### Comparison of `xOf` with the pullback to the star of a flat -/

section StarXOf

variable {M : _root_.Matroid α} [M.Finite] (G : ProperFlat M)

/-- For a nonempty proper flat $G$ of a finite matroid $M$ and a set $T$ with $T \subsetneq G$,
the pullback $\varphi^G$ (`starPullback M G`) from $A^*(M)_{\mathbb{R}}$ to
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ satisfies
$\varphi^G(x_T) = 1 \otimes x_T$ (both sides vanish unless $T$ is a nonempty flat). Here
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$; $x_T$ is `xOf M T` on the
left and `xOf (M ↾ G.1) T` on the right, the generator attached to $T$ when $T$ is a nonempty
proper flat of $M$, respectively of $M \restriction G$, and $0$ otherwise. -/
theorem starPullback_xOf_of_ssubset {T : Set α} (h : T ⊂ G.1) :
    starPullback M G (xOf M T) = 1 ⊗ₜ xOf (M ↾ G.1) T := by
  by_cases hT : M.IsFlat T ∧ T.Nonempty ∧ T ≠ M.E
  · rw [show xOf M T = x M ⟨T, hT⟩ from xOf_val (⟨T, hT⟩ : ProperFlat M),
      starPullback_x_of_ssubset (K := ⟨T, hT⟩) h,
      ← xOf_val, properFlatRestrictEquiv_symm_apply_val]
  · rw [xOf_eq_zero hT, map_zero, xOf_eq_zero, TensorProduct.tmul_zero]
    rintro ⟨hfl, hne, -⟩
    refine hT ⟨(G.2.1.isFlat_restrict_iff.mp hfl).1, hne, fun hE => ?_⟩
    exact h.not_subset (hE ▸ G.2.1.subset_ground)

/-- For a nonempty proper flat $G$ of a finite matroid $M$ and a set $T$ with $G \subsetneq T$,
the pullback $\varphi^G$ (`starPullback M G`) satisfies
$\varphi^G(x_T) = x_{T \setminus G} \otimes 1$ in
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$. Here $A^*(N)_{\mathbb{R}}$
is the Chow ring `ChowRing N` of a matroid $N$; $x_T$ is `xOf M T`, the generator attached to $T$
when $T$ is a nonempty proper flat of $M$ and $0$ otherwise; and $x_{T \setminus G}$ is
`xOf (M ／ G.1) (T \ G.1)`, defined in the same way for $M / G$. -/
theorem starPullback_xOf_of_ssuperset {T : Set α} (h : G.1 ⊂ T) :
    starPullback M G (xOf M T) = xOf (M ／ G.1) (T \ G.1) ⊗ₜ 1 := by
  by_cases hT : M.IsFlat T ∧ T.Nonempty ∧ T ≠ M.E
  · rw [show xOf M T = x M ⟨T, hT⟩ from xOf_val (⟨T, hT⟩ : ProperFlat M),
      starPullback_x_of_ssuperset (K := ⟨T, hT⟩) h,
      ← xOf_val, properFlatContractEquiv_symm_apply_val]
  · rw [xOf_eq_zero hT, map_zero, xOf_eq_zero, TensorProduct.zero_tmul]
    rintro ⟨hfl, hne, hE⟩
    rw [_root_.Matroid.isFlat_contract_iff G.2.1.subset_ground,
      Set.sdiff_union_of_subset h.subset] at hfl
    have hTE : T ⊆ M.E := by
      intro e he
      by_cases heG : e ∈ G.1
      · exact G.2.1.subset_ground heG
      · exact (hfl.2 ⟨he, heG⟩).1
    refine hT ⟨hfl.1, G.2.2.1.mono h.subset, fun hTE' => hE ?_⟩
    rw [_root_.Matroid.contract_ground, hTE']

/-- For a nonempty proper flat $G$ of a finite matroid $M$ and a set $T$ incomparable with $G$, the
pullback $\varphi^G$ (`starPullback M G`) from $A^*(M)_{\mathbb{R}}$ to
$A^*(M / G)_{\mathbb{R}} \otimes A^*(M \restriction G)_{\mathbb{R}}$ satisfies $\varphi^G(x_T) = 0$.
Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$, and $x_T$ is `xOf M T`,
the generator attached to $T$ when $T$ is a nonempty proper flat of $M$ and $0$ otherwise. -/
theorem starPullback_xOf_of_incomparable {T : Set α} (h₁ : ¬ T ⊆ G.1) (h₂ : ¬ G.1 ⊆ T) :
    starPullback M G (xOf M T) = 0 := by
  by_cases hT : M.IsFlat T ∧ T.Nonempty ∧ T ≠ M.E
  · rw [show xOf M T = x M ⟨T, hT⟩ from xOf_val (⟨T, hT⟩ : ProperFlat M)]
    exact starPullback_x_of_incomparable h₁ h₂
  · rw [xOf_eq_zero hT, map_zero]

end StarXOf

/-! ### The flats `F ∪ i` and the maps `Φ_F` -/

section FlatSummand

variable {M : _root_.Matroid α} {i : α}

/-- For a matroid $M$ and any element $i$, a member `F` of `deletionFlats M i` is a flat of `M`. -/
theorem isFlat_of_mem_deletionFlats (F : deletionFlats M i) : M.IsFlat F.1.1 := F.2.1

/-- For a matroid $M$, any element $i$ and a member `F` of `deletionFlats M i`, the set
$F \cup \{i\}$ is a flat of `M`. -/
theorem isFlat_insert_of_mem_deletionFlats (F : deletionFlats M i) :
    M.IsFlat (insert i F.1.1) := F.2.2

/-- **The flat $F \cup \{i\}$** for a matroid $M$, any element $i$ and `F : deletionFlats M i`, as a
nonempty proper flat of `M`. -/
def insertFlat (F : deletionFlats M i) : ProperFlat M :=
  ⟨insert i F.1.1, isFlat_insert_of_mem_deletionFlats F, Set.insert_nonempty _ _,
    ProperFlat.insert_ne_ground_of_deleteElem F.1⟩

/-- For a matroid $M$, any element $i$ and `F : deletionFlats M i`, the underlying set of
`insertFlat F` is $F \cup \{i\}$. -/
@[simp] theorem insertFlat_val (F : deletionFlats M i) : (insertFlat F).1 = insert i F.1.1 := rfl

/-- For a matroid $M$, any element $i$ and `F : deletionFlats M i`, the element `i` lies in
$F \cup \{i\}$ (`insertFlat F`). -/
theorem mem_insertFlat (F : deletionFlats M i) : i ∈ (insertFlat F).1 := Set.mem_insert _ _

/-- For a matroid $M$ and any element $i$, a nonempty proper flat of $M \setminus \{i\}$ contained
in a member of `deletionFlats M i` is a flat of `M`. -/
theorem isFlat_of_subset_deletionFlats {K : ProperFlat (M ＼ {i})} (F : deletionFlats M i)
    (h : K.1 ⊆ F.1.1) : M.IsFlat K.1 := by
  rcases K.isFlat_or_isFlat_insert_of_deleteElem with hK | hK
  · exact hK
  · have hi : i ∉ F.1.1 := notMem_of_properFlat_deleteElem i F.1
    have heq : insert i K.1 ∩ F.1.1 = K.1 := by
      ext e
      constructor
      · rintro ⟨he | he, heF⟩
        · exact absurd (he ▸ heF) hi
        · exact he
      · intro he
        exact ⟨Set.mem_insert_of_mem _ he, h he⟩
    rw [← heq, Set.inter_eq_iInter]
    exact _root_.Matroid.IsFlat.iInter fun b => by
      cases b
      · exact isFlat_of_mem_deletionFlats F
      · exact hK

/-- The restriction of a finite matroid $M$ to a nonempty proper flat of $M \setminus \{i\}$, for an
element $i$ of `α`, is finite. -/
instance restrict_finite_deleteElem [M.Finite] (F : ProperFlat (M ＼ {i})) :
    (M ↾ F.1).Finite :=
  ⟨M.ground_finite.subset (F.2.1.subset_ground.trans Set.sdiff_subset)⟩

/-- The restriction of a loopless matroid $M$ to a nonempty proper flat of $M \setminus \{i\}$, for
an element $i$ of `α`, is loopless. -/
instance restrict_loopless_deleteElem [M.Loopless] (F : ProperFlat (M ＼ {i})) :
    (M ↾ F.1).Loopless :=
  _root_.Matroid.restrict_loopless (F.2.1.subset_ground.trans Set.sdiff_subset)

/-- $(M \restriction (F \cup \{i\})) \setminus \{i\} = M \restriction F$ for a matroid $M$ on `α`,
an element $i$ of `α` and a nonempty proper flat $F$ of $M \setminus \{i\}$. -/
theorem restrict_eq_restrict_insert_delete (F : ProperFlat (M ＼ {i})) :
    M ↾ F.1 = (M ↾ insert i F.1) ＼ {i} := by
  rw [_root_.Matroid.delete_eq_restrict (M ↾ insert i F.1) {i}, _root_.Matroid.restrict_ground_eq,
    _root_.Matroid.restrict_restrict_eq _ Set.sdiff_subset,
    Set.insert_sdiff_self_of_notMem (notMem_of_properFlat_deleteElem i F)]

/-- $(M \restriction (F \cup \{i\})) \setminus \{i\} = M \restriction F$ for
a matroid $M$, any element $i$ and `F : deletionFlats M i`. -/
theorem restrict_eq_insertFlat_delete (F : deletionFlats M i) :
    M ↾ F.1.1 = (M ↾ (insertFlat F).1) ＼ {i} :=
  restrict_eq_restrict_insert_delete F.1

variable [M.Finite]

/-- **The deletion pullback $\theta_i^{F \cup \{i\}}$.** For a finite matroid $M$, any element $i$
and `F : deletionFlats M i`, the algebra map $\theta_i^{F \cup \{i\}}$ from
$A^*(M \restriction F)_{\mathbb{R}}$ to $A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$ given by
the deletion pullback `deletionPullback (M ↾ (insertFlat F).1) i` of
$M \restriction (F \cup \{i\})$ at $i$, composed with the isomorphism of Chow rings `chowRingCongr`
induced by the equality $M \restriction F = (M \restriction (F \cup \{i\})) \setminus \{i\}$
(`restrict_eq_insertFlat_delete`). Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a
matroid $N$.

Source: BHMPW, Section 3, before Proposition 3.5. -/
noncomputable def thetaRestrict (F : deletionFlats M i) :
    ChowRing (M ↾ F.1.1) →ₐ[ℝ] ChowRing (M ↾ (insertFlat F).1) :=
  (deletionPullback (M ↾ (insertFlat F).1) i).comp
    (chowRingCongr (restrict_eq_insertFlat_delete F)).toAlgHom

/-- For a finite matroid $M$, any element $i$ and `F : deletionFlats M i`, the map
$\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ on
$A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction F)_{\mathbb{R}}$, where
$\theta_i^{F \cup \{i\}}$ is the deletion pullback `thetaRestrict F` from
$A^*(M \restriction F)_{\mathbb{R}}$ to $A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$. Here
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$. -/
noncomputable def liftTheta (F : deletionFlats M i) :
    ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ F.1.1) →ₐ[ℝ]
      ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ (insertFlat F).1) :=
  Algebra.TensorProduct.map (AlgHom.id ℝ _) (thetaRestrict F)

/-- **The map $\Phi_F$**: for a finite matroid $M$, any element $i$ and `F : deletionFlats M i`, the
linear map $\Phi_F = \psi^{F \cup \{i\}} \circ (\mathrm{id} \otimes \theta_i^{F \cup \{i\}})$ from
$A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction F)_{\mathbb{R}}$ to
$A^*(M)_{\mathbb{R}}$. Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$;
$\theta_i^{F \cup \{i\}}$ is the deletion pullback `thetaRestrict F` from
$A^*(M \restriction F)_{\mathbb{R}}$ to $A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$, and
$\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ is `liftTheta F`; and $\psi^{F \cup \{i\}}$ is the
pushforward `starPushforward M (insertFlat F)` from
$A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$ to
$A^*(M)_{\mathbb{R}}$.

Source: BHMPW, Proposition 3.5 (2). -/
noncomputable def flatSummandEmbedding (F : deletionFlats M i) :
    ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ F.1.1) →ₗ[ℝ] ChowRing M :=
  starPushforward M (insertFlat F) ∘ₗ (liftTheta F).toLinearMap

/-- For a finite matroid $M$, any element $i$ and `F : deletionFlats M i`, the deletion pullback
$\theta_i^{F \cup \{i\}}$ (`thetaRestrict F`) satisfies $\theta_i^{F \cup \{i\}}(1) = 1$. -/
theorem thetaRestrict_one (F : deletionFlats M i) : thetaRestrict F 1 = 1 :=
  (thetaRestrict F).toRingHom.map_one

/-- For a finite matroid $M$, any element $i$ and `F : deletionFlats M i`,
$(\mathrm{id} \otimes \theta_i^{F \cup \{i\}})(1) = 1$, where
$\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ is `liftTheta F` and $\theta_i^{F \cup \{i\}}$ is the
deletion pullback `thetaRestrict F` from $A^*(M \restriction F)_{\mathbb{R}}$ to
$A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$. Here $A^*(N)_{\mathbb{R}}$ is the Chow ring
`ChowRing N` of a matroid $N$. -/
theorem liftTheta_one (F : deletionFlats M i) : liftTheta F 1 = 1 :=
  (liftTheta F).toRingHom.map_one

/-- For a finite matroid $M$, any element $i$ and `F : deletionFlats M i`, the map `liftTheta F` is
multiplicative: it sends the product $uv$ to the product of the images of $u$ and $v$, for all $u$
and $v$ in `ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ F.1.1)`. -/
theorem liftTheta_mul (F : deletionFlats M i)
    (u v : ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ F.1.1)) :
    liftTheta F (u * v) = liftTheta F u * liftTheta F v :=
  (liftTheta F).toRingHom.map_mul u v

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i`, $a$ in
$A^*(M / (F \cup \{i\}))_{\mathbb{R}}$ and $b$ in $A^*(M \restriction F)_{\mathbb{R}}$,
$(\mathrm{id} \otimes \theta_i^{F \cup \{i\}})(a \otimes b) = a \otimes \theta_i^{F \cup \{i\}}(b)$,
where $\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ is `liftTheta F` and $\theta_i^{F \cup \{i\}}$
is the deletion pullback `thetaRestrict F` from $A^*(M \restriction F)_{\mathbb{R}}$ to
$A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$. Here $A^*(N)_{\mathbb{R}}$ is the Chow ring
`ChowRing N` of a matroid $N$. -/
theorem liftTheta_tmul (F : deletionFlats M i) (a : ChowRing (M ／ (insertFlat F).1))
    (b : ChowRing (M ↾ F.1.1)) : liftTheta F (a ⊗ₜ b) = a ⊗ₜ thetaRestrict F b :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and $u$ in
$A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction F)_{\mathbb{R}}$,
$\Phi_F(u) = \psi^{F \cup \{i\}}((\mathrm{id} \otimes \theta_i^{F \cup \{i\}})(u))$, where $\Phi_F$
is the map `flatSummandEmbedding F` of `F`, $\psi^{F \cup \{i\}}$ is the pushforward
`starPushforward M (insertFlat F)`, $\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ is `liftTheta F`
and $\theta_i^{F \cup \{i\}}$ is the deletion pullback `thetaRestrict F` from
$A^*(M \restriction F)_{\mathbb{R}}$ to $A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$. Here
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$. -/
theorem flatSummandEmbedding_apply (F : deletionFlats M i)
    (u : ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ F.1.1)) :
    flatSummandEmbedding F u = starPushforward M (insertFlat F) (liftTheta F u) := rfl

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and a nonempty proper flat
$K$ of $M \restriction F$, $\theta_i^{F \cup \{i\}}(x_K) = x_K + x_{K \cup \{i\}}$, where on the
left $x_K$ is the generator `x (M ↾ F.1.1) K` and on the right $x_K$ and $x_{K \cup \{i\}}$ are
`xOf (M ↾ (insertFlat F).1) K.1` and `xOf (M ↾ (insertFlat F).1) (insert i K.1)`, each term read
as zero when its label is not a nonempty proper flat of $M \restriction (F \cup \{i\})$; and
$\theta_i^{F \cup \{i\}}$ is the deletion pullback `thetaRestrict F` from
$A^*(M \restriction F)_{\mathbb{R}}$ to $A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$. Here
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$. -/
theorem thetaRestrict_x (F : deletionFlats M i) (K : ProperFlat (M ↾ F.1.1)) :
    thetaRestrict F (x _ K) = xOf (M ↾ (insertFlat F).1) K.1 +
      xOf (M ↾ (insertFlat F).1) (insert i K.1) := by
  rw [thetaRestrict, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    chowRingCongr_x, deletionPullback_x]

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and $j \in F$, the deletion
pullback $\theta_i^{F \cup \{i\}}$ (`thetaRestrict F`) and the classes $\alpha_{M \restriction F}$
(`alphaClass (M ↾ F.1.1) j`) and $\alpha_{M \restriction (F \cup \{i\})}$
(`alphaClass (M ↾ (insertFlat F).1) j`) of $M \restriction F$ and of $M \restriction (F \cup \{i\})$
(represented by $j$) satisfy
$\theta_i^{F \cup \{i\}}(\alpha_{M \restriction F}) = \alpha_{M \restriction (F \cup \{i\})} - x_F$
(here $x_F$, the generator of $F$ in the Chow ring of $M \restriction (F \cup \{i\})$, is written
`xOf (M ↾ (insertFlat F).1) ((M ↾ (insertFlat F).1).E \ {i})`, with label
$(F \cup \{i\}) \setminus \{i\}$). -/
theorem thetaRestrict_alphaClass (F : deletionFlats M i) {j : α} (hj : j ∈ F.1.1) :
    thetaRestrict F (alphaClass _ j) = alphaClass (M ↾ (insertFlat F).1) j -
      xOf (M ↾ (insertFlat F).1) ((M ↾ (insertFlat F).1).E \ {i}) := by
  rw [thetaRestrict, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    chowRingCongr_alphaClass, deletionPullback_alphaClass]
  refine ⟨Set.mem_insert_of_mem _ hj, fun h => ?_⟩
  exact notMem_of_properFlat_deleteElem i F.1 ((Set.mem_singleton_iff.mp h) ▸ hj)

/-- For a finite matroid $M$, any element $i$ and `F : deletionFlats M i`, $\theta_i^{F \cup \{i\}}$
preserves the gradings: it maps $A^q(M \restriction F)_{\mathbb{R}}$ into
$A^q(M \restriction (F \cup \{i\}))_{\mathbb{R}}$ for every $q$. Here $\theta_i^{F \cup \{i\}}$ is
the deletion pullback `thetaRestrict F` from $A^*(M \restriction F)_{\mathbb{R}}$ to
$A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$, $A^*(N)_{\mathbb{R}}$ is the Chow ring
`ChowRing N` of a matroid $N$, and $A^q(N)_{\mathbb{R}}$ its degree-$q$ piece `gradedPiece N q`. -/
theorem thetaRestrict_mem_gradedPiece (F : deletionFlats M i) {q : ℕ} {b : ChowRing (M ↾ F.1.1)}
    (hb : b ∈ gradedPiece _ q) : thetaRestrict F b ∈ gradedPiece (M ↾ (insertFlat F).1) q :=
  deletionPullback_mem_gradedPiece _ (chowRingCongr_mem_gradedPiece _ hb)

variable (M i) in
/-- **The image of $A^q(M \setminus \{i\})_{\mathbb{R}}$ under the deletion pullback $\theta_i$**,
as a real submodule of the Chow ring `ChowRing M` of a finite matroid $M$, for any element $i$ and
every $q$. Here $A^q(N)_{\mathbb{R}}$ is the degree-$q$ piece `gradedPiece N q` of the Chow ring
of a matroid $N$, and $\theta_i$ is `deletionPullback M i`.

Source: BHMPW, Theorem 1.1 (the summand $\mathrm{CH}_{(i)}$). -/
noncomputable def deletionSummand (q : ℕ) : Submodule ℝ (ChowRing M) :=
  (gradedPiece (M ＼ {i}) q).map (deletionPullback M i).toLinearMap

/-- **The submodule $x_{F \cup \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$**: for a
finite matroid $M$, any element $i$, `F : deletionFlats M i` and $q \ge 1$, this real submodule of
the Chow ring `ChowRing M`; for $q = 0$ it is $0$. Here $x_{F \cup \{i\}}$ is
`xOf M (insert i F.1.1)`, $\theta_i$ is the deletion pullback `deletionPullback M i`, and
$A^k(N)_{\mathbb{R}}$ is the degree-$k$ piece `gradedPiece N k` of the Chow ring of a matroid $N$.

Source: BHMPW, Theorem 1.1. -/
noncomputable def flatSummand (F : deletionFlats M i) : ℕ → Submodule ℝ (ChowRing M)
  | 0 => ⊥
  | q + 1 => (deletionSummand M i q).map (LinearMap.mulLeft ℝ (xOf M (insert i F.1.1)))

variable (M i) in
/-- **The coloop submodule in degree $q$**: for a finite matroid $M$ with ground set $E$ and any
element $i$, the real submodule
$x_{E \setminus \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\})_{\mathbb{R}})$ of the
Chow ring `ChowRing M` for $q \ge 1$, and $0$ in degree $0$; used when `i` is a coloop. Here
$x_{E \setminus \{i\}}$ is `xOf M (M.E \ {i})`, $\theta_i$ is the deletion pullback
`deletionPullback M i`, and $A^k(N)_{\mathbb{R}}$ is the degree-$k$ piece `gradedPiece N k` of the
Chow ring of a matroid $N$.

Source: BHMPW, Theorem 1.1. -/
noncomputable def coloopSummand : ℕ → Submodule ℝ (ChowRing M)
  | 0 => ⊥
  | q + 1 => (deletionSummand M i q).map (LinearMap.mulLeft ℝ (xOf M (M.E \ {i})))

/-- For a finite matroid $M$, any element $i$ and every $q$, an element of `ChowRing M` lies in
$\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}})$ (`deletionSummand M i q`) if and only if it is
$\theta_i(a)$ for some $a \in A^q(M \setminus \{i\})_{\mathbb{R}}$, where $\theta_i$ is the
deletion pullback `deletionPullback M i` and $A^q(N)_{\mathbb{R}}$ is the degree-$q$ piece
`gradedPiece N q` of the Chow ring of a matroid $N$. -/
theorem mem_deletionSummand {q : ℕ} {u : ChowRing M} :
    u ∈ deletionSummand M i q ↔ ∃ a ∈ gradedPiece (M ＼ {i}) q, deletionPullback M i a = u :=
  Iff.rfl

/-- For a finite matroid $M$, any element $i$ and `F : deletionFlats M i`, the summand
`flatSummand F` of `F` vanishes in degree $0$. -/
@[simp] theorem flatSummand_zero (F : deletionFlats M i) : flatSummand F 0 = ⊥ := rfl

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and every $q$, an element of
`ChowRing M` lies in the summand of `F` in degree $q + 1$ (`flatSummand F (q + 1)`) if and only if
it is $x_{F \cup \{i\}}\,\theta_i(a)$ for some $a \in A^q(M \setminus \{i\})_{\mathbb{R}}$, where
$x_{F \cup \{i\}}$ is `xOf M (insert i F.1.1)`, $\theta_i$ is the deletion pullback
`deletionPullback M i`, and $A^q(N)_{\mathbb{R}}$ is the degree-$q$ piece `gradedPiece N q` of the
Chow ring of a matroid $N$. -/
theorem mem_flatSummand_succ (F : deletionFlats M i) {q : ℕ} {u : ChowRing M} :
    u ∈ flatSummand F (q + 1) ↔
      ∃ a ∈ gradedPiece (M ＼ {i}) q, xOf M (insert i F.1.1) * deletionPullback M i a = u := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

/-- For a finite matroid $M$ and any element $i$, the coloop summand `coloopSummand M i` vanishes in
degree $0$. -/
@[simp] theorem coloopSummand_zero : coloopSummand M i 0 = ⊥ := rfl

/-- For a finite matroid $M$ with ground set $E$, any element $i$ and every $q$, an element of
`ChowRing M` lies in the coloop summand in degree $q + 1$ (`coloopSummand M i (q + 1)`) if and only
if it is $x_{E \setminus \{i\}}\,\theta_i(a)$ for some $a \in A^q(M \setminus \{i\})_{\mathbb{R}}$,
where $x_{E \setminus \{i\}}$ is `xOf M (M.E \ {i})` (the generator attached to $E \setminus \{i\}$
when it is a nonempty proper flat of $M$, and $0$ otherwise), $\theta_i$ is the deletion pullback
`deletionPullback M i`, and $A^q(N)_{\mathbb{R}}$ is the degree-$q$ piece `gradedPiece N q` of the
Chow ring of a matroid $N$. -/
theorem mem_coloopSummand_succ {q : ℕ} {u : ChowRing M} :
    u ∈ coloopSummand M i (q + 1) ↔
      ∃ a ∈ gradedPiece (M ＼ {i}) q, xOf M (M.E \ {i}) * deletionPullback M i a = u := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

/-! ### The image of `θ_i` under the pullback to the star of `F ∪ i` -/

/-- For a finite matroid $M$, any element $i$ and `F : deletionFlats M i`, the composite
$\varphi^{F \cup \{i\}} \circ \theta_i$ from $A^*(M \setminus \{i\})_{\mathbb{R}}$ to
$A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$,
where $\theta_i$ is the deletion pullback `deletionPullback M i` and $\varphi^{F \cup \{i\}}$ the
pullback `starPullback M (insertFlat F)`. Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N`
of a matroid $N$. -/
noncomputable def starDeletionPullback (F : deletionFlats M i) :
    ChowRing (M ＼ {i}) →ₐ[ℝ]
      ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ (insertFlat F).1) :=
  (starPullback M (insertFlat F)).comp (deletionPullback M i)

/-- For a finite matroid $M$, any element $i$ and `F : deletionFlats M i`,
$\varphi^{F \cup \{i\}}\,\theta_i(1) = 1$, where $\theta_i$ is the deletion pullback
`deletionPullback M i` and $\varphi^{F \cup \{i\}}$ the pullback
`starPullback M (insertFlat F)`. -/
theorem starDeletionPullback_one (F : deletionFlats M i) : starDeletionPullback F 1 = 1 :=
  (starDeletionPullback F).toRingHom.map_one

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and `c : ChowRing (M ＼ {i})`,
`starDeletionPullback F c` is $\varphi^{F \cup \{i\}}(\theta_i(c))$, where $\theta_i$ is the
deletion pullback `deletionPullback M i` and $\varphi^{F \cup \{i\}}$ the pullback
`starPullback M (insertFlat F)`. -/
theorem starDeletionPullback_apply (F : deletionFlats M i) (c : ChowRing (M ＼ {i})) :
    starDeletionPullback F c = starPullback M (insertFlat F) (deletionPullback M i c) := rfl

private theorem subset_of_insert_subset_insert {A B : Set α} (hA : i ∉ A)
    (h : insert i A ⊆ insert i B) : A ⊆ B :=
  (Set.subset_insert_iff_of_notMem hA).mp ((Set.subset_insert i A).trans h)

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and a nonempty proper flat
$K$ of $M \setminus \{i\}$ with $K \subsetneq F$,
$\varphi^{F \cup \{i\}}\,\theta_i(x_K) = 1 \otimes \theta_i^{F \cup \{i\}}(x_K)$, where on the left
$x_K$ is the generator `x (M ＼ {i}) K` and on the right it is the generator `x (M ↾ F.1.1) K'` of
the same set, viewed as a nonempty proper flat `K'` of $M \restriction F$; here
$\theta_i$ and $\theta_i^{F \cup \{i\}}$ are the deletion pullbacks `deletionPullback M i` and
`thetaRestrict F`, and $\varphi^{F \cup \{i\}}$ is the pullback
`starPullback M (insertFlat F)`. -/
theorem starDeletionPullback_x_of_ssubset (F : deletionFlats M i) {K : ProperFlat (M ＼ {i})}
    (K' : ProperFlat (M ↾ F.1.1)) (hK : K.1 = K'.1) (h : K.1 ⊂ F.1.1) :
    starDeletionPullback F (x _ K) = 1 ⊗ₜ thetaRestrict F (x _ K') := by
  have hi : i ∉ F.1.1 := notMem_of_properFlat_deleteElem i F.1
  have hiK : i ∉ K.1 := notMem_of_properFlat_deleteElem i K
  have h₁ : K.1 ⊂ (insertFlat F).1 :=
    (h.subset.trans (Set.subset_insert _ _)).ssubset_of_not_subset
      fun hsub => hiK (hsub (Set.mem_insert _ _))
  have h₂ : insert i K.1 ⊂ (insertFlat F).1 :=
    (Set.insert_subset_insert h.subset).ssubset_of_not_subset
      fun hsub => h.not_subset (subset_of_insert_subset_insert hi hsub)
  rw [starDeletionPullback_apply, deletionPullback_x, map_add, starPullback_xOf_of_ssubset _ h₁,
    starPullback_xOf_of_ssubset _ h₂, thetaRestrict_x, ← hK, TensorProduct.tmul_add]

/-- For a finite matroid $M$ with ground set $E$, any element $i$, `F : deletionFlats M i`,
$j \in F$ and $k \in E \setminus (F \cup \{i\})$, the generator $x_F$ (`x (M ＼ {i}) F.1`) satisfies
$\varphi^{F \cup \{i\}}\,\theta_i(x_F) =$
$-(1 \otimes \theta_i^{F \cup \{i\}}(\alpha)) - \beta \otimes 1$, where $\theta_i$ and
$\theta_i^{F \cup \{i\}}$ are the deletion pullbacks `deletionPullback M i` and `thetaRestrict F`,
$\varphi^{F \cup \{i\}}$ is the pullback `starPullback M (insertFlat F)`, $\alpha$ is the class
$\alpha_{M \restriction F}$ of $M \restriction F$ represented by $j$ (`alphaClass (M ↾ F.1.1) j`)
and $\beta$ is the class $\beta_{M / (F \cup \{i\})}$ of $M / (F \cup \{i\})$ represented by $k$
(`betaClass (M ／ (insertFlat F).1) k`). -/
theorem starDeletionPullback_x_self (F : deletionFlats M i) {j k : α} (hj : j ∈ F.1.1)
    (hk : k ∈ M.E \ (insertFlat F).1) :
    starDeletionPullback F (x _ F.1) = -(1 ⊗ₜ thetaRestrict F (alphaClass _ j)) -
      betaClass (M ／ (insertFlat F).1) k ⊗ₜ 1 := by
  have hi : i ∉ F.1.1 := notMem_of_properFlat_deleteElem i F.1
  have hFG : F.1.1 ⊂ (insertFlat F).1 :=
    (Set.subset_insert _ _).ssubset_of_not_subset fun hsub => hi (hsub (Set.mem_insert _ _))
  have hE : (M ↾ (insertFlat F).1).E \ {i} = F.1.1 := Set.insert_sdiff_self_of_notMem hi
  rw [starDeletionPullback_apply, deletionPullback_x, map_add, starPullback_xOf_of_ssubset _ hFG,
    show xOf M (insert i F.1.1) = x M (insertFlat F) from xOf_val (insertFlat F),
    starPullback_x_self (Set.mem_insert_of_mem _ hj) hk, thetaRestrict_alphaClass F hj, hE,
    TensorProduct.tmul_sub]
  abel

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and a nonempty proper flat
$K$ of $M \setminus \{i\}$ with $F \subsetneq K$,
$\varphi^{F \cup \{i\}}\,\theta_i(x_K) = x_{(K \cup \{i\}) \setminus (F \cup \{i\})} \otimes 1$,
where $x_K$ is the generator `x (M ＼ {i}) K`, $\theta_i$ is the deletion pullback
`deletionPullback M i`, $\varphi^{F \cup \{i\}}$ the pullback `starPullback M (insertFlat F)`, and
$x_{(K \cup \{i\}) \setminus (F \cup \{i\})}$ is
`xOf (M ／ (insertFlat F).1) (insert i K.1 \ (insertFlat F).1)`, the generator attached to that set
when it is a nonempty proper flat of $M / (F \cup \{i\})$, and $0$ otherwise. -/
theorem starDeletionPullback_x_of_ssuperset (F : deletionFlats M i) {K : ProperFlat (M ＼ {i})}
    (h : F.1.1 ⊂ K.1) : starDeletionPullback F (x _ K) =
      xOf (M ／ (insertFlat F).1) (insert i K.1 \ (insertFlat F).1) ⊗ₜ 1 := by
  have hiK : i ∉ K.1 := notMem_of_properFlat_deleteElem i K
  have h₁ : ¬ K.1 ⊆ (insertFlat F).1 := fun hsub =>
    h.not_subset ((Set.subset_insert_iff_of_notMem hiK).mp hsub)
  have h₂ : ¬ (insertFlat F).1 ⊆ K.1 := fun hsub => hiK (hsub (Set.mem_insert _ _))
  have h₃ : (insertFlat F).1 ⊂ insert i K.1 :=
    (Set.insert_subset_insert h.subset).ssubset_of_not_subset
      fun hsub => h.not_subset (subset_of_insert_subset_insert hiK hsub)
  rw [starDeletionPullback_apply, deletionPullback_x, map_add,
    starPullback_xOf_of_incomparable _ h₁ h₂, starPullback_xOf_of_ssuperset _ h₃, zero_add]

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and a nonempty proper flat
$K$ of $M \setminus \{i\}$ incomparable with $F$, $\varphi^{F \cup \{i\}}\,\theta_i(x_K) = 0$, where
$x_K$ is the generator `x (M ＼ {i}) K`, $\theta_i$ is the deletion pullback `deletionPullback M i`
and $\varphi^{F \cup \{i\}}$ the pullback `starPullback M (insertFlat F)`. -/
theorem starDeletionPullback_x_of_incomparable (F : deletionFlats M i)
    {K : ProperFlat (M ＼ {i})} (h₁ : ¬ K.1 ⊆ F.1.1) (h₂ : ¬ F.1.1 ⊆ K.1) :
    starDeletionPullback F (x _ K) = 0 := by
  have hi : i ∉ F.1.1 := notMem_of_properFlat_deleteElem i F.1
  have hiK : i ∉ K.1 := notMem_of_properFlat_deleteElem i K
  have g₁ : ¬ K.1 ⊆ (insertFlat F).1 := fun hsub =>
    h₁ ((Set.subset_insert_iff_of_notMem hiK).mp hsub)
  have g₂ : ¬ (insertFlat F).1 ⊆ K.1 := fun hsub => hiK (hsub (Set.mem_insert _ _))
  have g₃ : ¬ insert i K.1 ⊆ (insertFlat F).1 := fun hsub =>
    h₁ (subset_of_insert_subset_insert hiK hsub)
  have g₄ : ¬ (insertFlat F).1 ⊆ insert i K.1 := fun hsub =>
    h₂ (subset_of_insert_subset_insert hi hsub)
  rw [starDeletionPullback_apply, deletionPullback_x, map_add,
    starPullback_xOf_of_incomparable _ g₁ g₂, starPullback_xOf_of_incomparable _ g₃ g₄,
    add_zero]

/-- For a matroid $M$, any element $i$, `F : deletionFlats M i` and a nonempty proper flat $K$ of
$M \setminus \{i\}$ with $K \subsetneq F$, the set $K$ as a nonempty proper flat of
$M \restriction F$ (an element of `ProperFlat (M ↾ F.1.1)`). -/
def restrictFlatOfSSubset (F : deletionFlats M i) (K : ProperFlat (M ＼ {i}))
    (h : K.1 ⊂ F.1.1) : ProperFlat (M ↾ F.1.1) :=
  ⟨K.1, (isFlat_of_mem_deletionFlats F).isFlat_restrict_iff.mpr
    ⟨isFlat_of_subset_deletionFlats F h.subset, h.subset⟩, K.2.2.1, h.ne⟩

/-- For a matroid $M$, any element $i$, `F : deletionFlats M i` and a nonempty proper flat $K$ of
$M \restriction F$, the set $K$ as a nonempty proper flat of $M \setminus \{i\}$ (an element of
`ProperFlat (M ＼ {i})`). -/
def deleteFlatOfRestrict (F : deletionFlats M i) (K : ProperFlat (M ↾ F.1.1)) :
    ProperFlat (M ＼ {i}) :=
  ⟨K.1, _root_.Matroid.isFlat_deleteElem_iff.mpr
    ⟨K.2.1.subset_ground.trans F.1.2.1.subset_ground,
      Or.inl ((isFlat_of_mem_deletionFlats F).isFlat_restrict_iff.mp K.2.1).1⟩, K.2.2.1,
    fun hK => F.1.2.2.2 (subset_antisymm F.1.2.1.subset_ground
      fun e he => K.2.1.subset_ground (show e ∈ K.1 by rw [hK]; exact he))⟩

omit [M.Finite] in
/-- For a matroid $M$, any element $i$ and `F : deletionFlats M i`, a nonempty proper flat of
$M \restriction F$ is strictly contained in $F$. -/
theorem deleteFlatOfRestrict_ssubset (F : deletionFlats M i) (K : ProperFlat (M ↾ F.1.1)) :
    (deleteFlatOfRestrict F K).1 ⊂ F.1.1 :=
  Set.ssubset_iff_subset_ne.mpr ⟨K.2.1.subset_ground, K.2.2.2⟩

variable (F : deletionFlats M i)


/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and a nonempty proper flat
$K$ of $M \setminus \{i\}$, $\varphi^{F \cup \{i\}}\,\theta_i(x_K)$
(`starDeletionPullback F (x _ K)`) lies in the image under
$\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ of the degree one part
`tensorGrading (gradedPiece (M ／ (insertFlat F).1)) (gradedPiece (M ↾ F.1.1)) 1` of
$A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction F)_{\mathbb{R}}$. Here $x_K$ is the
generator `x (M ＼ {i}) K`; $\theta_i$ and $\theta_i^{F \cup \{i\}}$ are the deletion pullbacks
`deletionPullback M i` and `thetaRestrict F`; $\varphi^{F \cup \{i\}}$ is the pullback
`starPullback M (insertFlat F)`; $\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ is `liftTheta F`; and
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$. -/
theorem starDeletionPullback_x_mem (K : ProperFlat (M ＼ {i})) :
    starDeletionPullback F (x _ K) ∈
      (tensorGrading (gradedPiece (M ／ (insertFlat F).1)) (gradedPiece (M ↾ F.1.1)) 1).map
        (liftTheta F).toLinearMap := by
  by_cases h1 : K.1 ⊆ F.1.1
  · by_cases h2 : K.1 = F.1.1
    · obtain rfl : K = F.1 := Subtype.ext h2
      obtain ⟨j, hj⟩ := F.1.2.2.1
      obtain ⟨k, hk⟩ := (insertFlat F).sdiff_nonempty
      rw [starDeletionPullback_x_self F hj hk]
      refine ⟨-((1 : ChowRing (M ／ (insertFlat F).1)) ⊗ₜ alphaClass (M ↾ F.1.1) j) -
        betaClass (M ／ (insertFlat F).1) k ⊗ₜ (1 : ChowRing (M ↾ F.1.1)), ?_, ?_⟩
      · refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_
        · exact tmul_mem_tensorGrading (p := 0) (q := 1) (one_mem_gradedPiece_zero _)
            ⟨_, isHomogeneous_finsum_X _ _, rfl⟩
        · exact tmul_mem_tensorGrading (p := 1) (q := 0) ⟨_, isHomogeneous_finsum_X _ _, rfl⟩
            (one_mem_gradedPiece_zero _)
      · simp only [AlgHom.toLinearMap_apply, map_sub, map_neg, liftTheta_tmul, thetaRestrict_one]
    · have h : K.1 ⊂ F.1.1 := Set.ssubset_iff_subset_ne.mpr ⟨h1, h2⟩
      rw [starDeletionPullback_x_of_ssubset F (restrictFlatOfSSubset F K h) rfl h]
      refine ⟨1 ⊗ₜ x _ (restrictFlatOfSSubset F K h), ?_, ?_⟩
      · exact tmul_mem_tensorGrading (p := 0) (q := 1) (one_mem_gradedPiece_zero _)
          (x_mem_gradedPiece_one _ _)
      · rw [AlgHom.toLinearMap_apply, liftTheta_tmul]
  · by_cases h3 : F.1.1 ⊆ K.1
    · rw [starDeletionPullback_x_of_ssuperset F (h3.ssubset_of_not_subset h1)]
      refine ⟨xOf (M ／ (insertFlat F).1) (insert i K.1 \ (insertFlat F).1) ⊗ₜ 1, ?_, ?_⟩
      · exact tmul_mem_tensorGrading (p := 1) (q := 0) (xOf_mem_gradedPiece_one _)
          (one_mem_gradedPiece_zero _)
      · rw [AlgHom.toLinearMap_apply, liftTheta_tmul, thetaRestrict_one]
    · rw [starDeletionPullback_x_of_incomparable F h1 h3]
      exact Submodule.zero_mem _

/-- **The image of $\theta_i$ under $\varphi^{F \cup \{i\}}$, one inclusion**: for a finite matroid
$M$, any element $i$, `F : deletionFlats M i` and every $q$,
$\varphi^{F \cup \{i\}}\,\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}}) \subseteq$
$(\mathrm{id} \otimes \theta_i^{F \cup \{i\}})(T^q)$, where $T^q$ is the degree-$q$ piece of
$A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction F)_{\mathbb{R}}$
(`tensorGrading (gradedPiece (M ／ (insertFlat F).1)) (gradedPiece (M ↾ F.1.1)) q`). Here
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$ and $A^q(N)_{\mathbb{R}}$ its
degree-$q$ piece `gradedPiece N q`; $\theta_i$ is the deletion pullback `deletionPullback M i`;
$\varphi^{F \cup \{i\}}$ is the pullback `starPullback M (insertFlat F)`; and
$\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ is `liftTheta F`, with $\theta_i^{F \cup \{i\}}$ the
deletion pullback `thetaRestrict F`.

Source: BHMPW, proof of Proposition 3.5 (2). -/
theorem starDeletionPullback_mem {q : ℕ} {c : ChowRing (M ＼ {i})}
    (hc : c ∈ gradedPiece (M ＼ {i}) q) :
    starDeletionPullback F c ∈
      (tensorGrading (gradedPiece (M ／ (insertFlat F).1)) (gradedPiece (M ↾ F.1.1)) q).map
        (liftTheta F).toLinearMap := by
  induction q generalizing c with
  | zero =>
    rw [gradedPiece_zero, Submodule.mem_span_singleton] at hc
    obtain ⟨t, rfl⟩ := hc
    rw [map_smul, starDeletionPullback_one]
    refine Submodule.smul_mem _ _ ⟨1, ?_, by rw [AlgHom.toLinearMap_apply, liftTheta_one]⟩
    rw [Algebra.TensorProduct.one_def]
    exact tmul_mem_tensorGrading (p := 0) (q := 0) (one_mem_gradedPiece_zero _)
      (one_mem_gradedPiece_zero _)
  | succ q ih =>
    rw [gradedPiece_succ_eq_span] at hc
    induction hc using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨K, a, ha, rfl⟩ := hy
      obtain ⟨g, hg, hg'⟩ := starDeletionPullback_x_mem F K
      obtain ⟨u, hu, hu'⟩ := ih ha
      refine ⟨g * u, ?_, ?_⟩
      · have := mul_mem_tensorGrading (fun ha hb => mul_mem_gradedPiece _ ha hb)
          (fun ha hb => mul_mem_gradedPiece _ ha hb) hg hu
        rwa [add_comm] at this
      · rw [AlgHom.toLinearMap_apply, map_mul, map_mul]
        rw [AlgHom.toLinearMap_apply] at hg' hu'
        rw [hg', hu']
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul t a _ ha => rw [map_smul]; exact Submodule.smul_mem _ t ha

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and a nonempty proper flat
$L$ of $M / (F \cup \{i\})$, $x_L \otimes 1$ is $\varphi^{F \cup \{i\}}\,\theta_i(x_K)$ for a
nonempty proper flat $K$ of $M \setminus \{i\}$, where $\theta_i$ is the deletion pullback
`deletionPullback M i`, $\varphi^{F \cup \{i\}}$ is the pullback `starPullback M (insertFlat F)`,
and $x_L$ and $x_K$ are the generators `x (M ／ (insertFlat F).1) L` and `x (M ＼ {i}) K`. -/
theorem exists_starDeletionPullback_x_eq_tmul_one (L : ProperFlat (M ／ (insertFlat F).1)) :
    ∃ K : ProperFlat (M ＼ {i}), starDeletionPullback F (x _ K) = x _ L ⊗ₜ 1 := by
  have hi : i ∉ F.1.1 := notMem_of_properFlat_deleteElem i F.1
  have hiG : i ∈ (insertFlat F).1 := mem_insertFlat F
  have hLfl := (_root_.Matroid.isFlat_contract_iff (insertFlat F).2.1.subset_ground).mp L.2.1
  have hLE : L.1 ⊆ M.E \ (insertFlat F).1 := hLfl.2
  have hdisj : Disjoint L.1 (insertFlat F).1 :=
    Set.disjoint_of_subset_left hLE Set.disjoint_sdiff_left
  set T := L.1 ∪ (insertFlat F).1 with hT
  have hTfl : M.IsFlat T := hLfl.1
  have hiT : i ∈ T := Or.inr hiG
  have hFT : F.1.1 ⊆ T \ {i} := fun e he =>
    ⟨Or.inr (Set.mem_insert_of_mem _ he), fun h => hi ((Set.mem_singleton_iff.mp h) ▸ he)⟩
  have hins : insert i (T \ {i}) = T := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hiT]
  have hTG : T \ (insertFlat F).1 = L.1 := by
    rw [hT, Set.union_sdiff_right, hdisj.sdiff_eq_left]
  have hK : (M ＼ {i}).IsFlat (T \ {i}) ∧ (T \ {i}).Nonempty ∧ T \ {i} ≠ (M ＼ {i}).E := by
    refine ⟨_root_.Matroid.isFlat_deleteElem_iff.mpr
      ⟨Set.sdiff_subset_sdiff_left hTfl.subset_ground, Or.inr (by rw [hins]; exact hTfl)⟩,
      F.1.2.2.1.mono hFT, fun hE => L.2.2.2 ?_⟩
    have hTE : T = M.E := by
      rw [← hins, hE, _root_.Matroid.delete_ground, Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem ((insertFlat F).2.1.subset_ground hiG)]
    have h1 : L.1 = M.E \ (insertFlat F).1 := by rw [← hTG, hTE]
    exact h1.trans (_root_.Matroid.contract_ground _ _).symm
  refine ⟨⟨T \ {i}, hK⟩, ?_⟩
  have hssub : F.1.1 ⊂ T \ {i} := by
    refine hFT.ssubset_of_not_subset fun hsub => ?_
    obtain ⟨e, he⟩ := L.2.2.1
    have heG : e ∉ (insertFlat F).1 := (hLE he).2
    have heT : e ∈ T \ {i} := ⟨Or.inl he, fun h => heG ((Set.mem_singleton_iff.mp h) ▸ hiG)⟩
    exact heG (Set.mem_insert_of_mem _ (hsub heT))
  rw [starDeletionPullback_x_of_ssuperset F (K := ⟨T \ {i}, hK⟩) hssub]
  congr 1
  rw [show insert i (T \ {i}) \ (insertFlat F).1 = L.1 by rw [hins, hTG]]
  exact xOf_val L

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and every $p$, $a \otimes 1$
for $a \in A^p(M / (F \cup \{i\}))_{\mathbb{R}}$ lies in
$\varphi^{F \cup \{i\}}\,\theta_i(A^p(M \setminus \{i\})_{\mathbb{R}})$, where $\theta_i$ is the
deletion pullback `deletionPullback M i`, $\varphi^{F \cup \{i\}}$ is the pullback
`starPullback M (insertFlat F)`, and $A^p(N)_{\mathbb{R}}$ is the degree-$p$ piece `gradedPiece N p`
of the Chow ring of a matroid $N$. -/
theorem tmul_one_mem_map_starDeletionPullback {p : ℕ} {a : ChowRing (M ／ (insertFlat F).1)}
    (ha : a ∈ (gradedPiece (M ／ (insertFlat F).1)) p) : a ⊗ₜ (1 : ChowRing (M ↾ (insertFlat F).1)) ∈
      (gradedPiece (M ＼ {i}) p).map (starDeletionPullback F).toLinearMap := by
  induction p generalizing a with
  | zero =>
    rw [gradedPiece_zero, Submodule.mem_span_singleton] at ha
    obtain ⟨t, rfl⟩ := ha
    refine ⟨t • 1, Submodule.smul_mem _ _ (one_mem_gradedPiece_zero _), ?_⟩
    rw [AlgHom.toLinearMap_apply, map_smul, starDeletionPullback_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul']
  | succ p ih =>
    rw [gradedPiece_succ_eq_span] at ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, a, ha, rfl⟩ := hy
      obtain ⟨K, hK⟩ := exists_starDeletionPullback_x_eq_tmul_one F L
      obtain ⟨c, hc, hc'⟩ := ih ha
      refine ⟨x _ K * c, ?_, ?_⟩
      · have := mul_mem_gradedPiece _ (x_mem_gradedPiece_one _ K) hc
        rwa [add_comm] at this
      · rw [AlgHom.toLinearMap_apply] at hc' ⊢
        rw [map_mul, hK, hc', Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
    | smul t a _ ha => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ t ha

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and every $p$,
$1 \otimes \theta_i^{F \cup \{i\}}(b)$ for $b \in A^p(M \restriction F)_{\mathbb{R}}$ lies in
$\varphi^{F \cup \{i\}}\,\theta_i(A^p(M \setminus \{i\})_{\mathbb{R}})$, where $\theta_i$ and
$\theta_i^{F \cup \{i\}}$ are the deletion pullbacks `deletionPullback M i` and `thetaRestrict F`,
$\varphi^{F \cup \{i\}}$ is the pullback `starPullback M (insertFlat F)`, and $A^p(N)_{\mathbb{R}}$
is the degree-$p$ piece `gradedPiece N p` of the Chow ring of a matroid $N$. -/
theorem one_tmul_mem_map_starDeletionPullback {p : ℕ} {b : ChowRing (M ↾ F.1.1)}
    (hb : b ∈ (gradedPiece (M ↾ F.1.1)) p) :
    (1 : ChowRing (M ／ (insertFlat F).1)) ⊗ₜ thetaRestrict F b ∈
      (gradedPiece (M ＼ {i}) p).map (starDeletionPullback F).toLinearMap := by
  induction p generalizing b with
  | zero =>
    rw [gradedPiece_zero, Submodule.mem_span_singleton] at hb
    obtain ⟨t, rfl⟩ := hb
    refine ⟨t • 1, Submodule.smul_mem _ _ (one_mem_gradedPiece_zero _), ?_⟩
    rw [AlgHom.toLinearMap_apply, map_smul, starDeletionPullback_one, map_smul, thetaRestrict_one,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
  | succ p ih =>
    rw [gradedPiece_succ_eq_span] at hb
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨K', b, hb, rfl⟩ := hy
      obtain ⟨c, hc, hc'⟩ := ih hb
      refine ⟨x _ (deleteFlatOfRestrict F K') * c, ?_, ?_⟩
      · have := mul_mem_gradedPiece _ (x_mem_gradedPiece_one _ (deleteFlatOfRestrict F K')) hc
        rwa [add_comm] at this
      · rw [AlgHom.toLinearMap_apply] at hc' ⊢
        rw [map_mul, starDeletionPullback_x_of_ssubset F K' rfl
          (deleteFlatOfRestrict_ssubset F K'), hc', Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, map_mul]
    | zero => rw [map_zero, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add, TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
    | smul t a _ ha => rw [map_smul, TensorProduct.tmul_smul]; exact Submodule.smul_mem _ t ha

/-- **The image of $\theta_i$ under $\varphi^{F \cup \{i\}}$, the other inclusion**: for a finite
matroid $M$, any element $i$, `F : deletionFlats M i` and every $q$,
$(\mathrm{id} \otimes \theta_i^{F \cup \{i\}})(T^q) \subseteq$
$\varphi^{F \cup \{i\}}\,\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}})$, where $T^q$ is the
degree-$q$ piece of the tensor product
$A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction F)_{\mathbb{R}}$
(`tensorGrading (gradedPiece (M ／ (insertFlat F).1)) (gradedPiece (M ↾ F.1.1)) q`). Here
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$ and $A^q(N)_{\mathbb{R}}$ its
degree-$q$ piece `gradedPiece N q`; $\theta_i$ is the deletion pullback `deletionPullback M i`;
$\varphi^{F \cup \{i\}}$ is the pullback `starPullback M (insertFlat F)`; and
$\mathrm{id} \otimes \theta_i^{F \cup \{i\}}$ is `liftTheta F`, with $\theta_i^{F \cup \{i\}}$ the
deletion pullback `thetaRestrict F`.

Source: BHMPW, proof of Proposition 3.5 (2). -/
theorem map_liftTheta_tensorGrading_le (q : ℕ) :
    (tensorGrading (gradedPiece (M ／ (insertFlat F).1)) (gradedPiece (M ↾ F.1.1)) q).map
        (liftTheta F).toLinearMap ≤
      (gradedPiece (M ＼ {i}) q).map (starDeletionPullback F).toLinearMap := by
  rw [Submodule.map_le_iff_le_comap, tensorGrading_le_iff]
  intro p p' a b hpp' ha hb
  obtain ⟨c₁, hc₁, hc₁'⟩ := tmul_one_mem_map_starDeletionPullback F ha
  obtain ⟨c₂, hc₂, hc₂'⟩ := one_tmul_mem_map_starDeletionPullback F hb
  refine ⟨c₁ * c₂, hpp' ▸ mul_mem_gradedPiece _ hc₁ hc₂, ?_⟩
  rw [AlgHom.toLinearMap_apply] at hc₁' hc₂' ⊢
  rw [AlgHom.toLinearMap_apply, map_mul, hc₁', hc₂', Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, liftTheta_tmul]

/-- **The summand of `F` is the image of $\Phi_F$**: for a finite matroid $M$, any element $i$,
`F : deletionFlats M i` and every $q$, the map $\Phi_F$ (`flatSummandEmbedding F`) maps the
degree-$q$ part `tensorGrading (gradedPiece (M ／ (insertFlat F).1)) (gradedPiece (M ↾ F.1.1)) q` of
$A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction F)_{\mathbb{R}}$ onto
`flatSummand F (q + 1)`, the summand
$x_{F \cup \{i\}}\,\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}})$ of `F`. Here $x_{F \cup \{i\}}$ is
`xOf M (insert i F.1.1)`, $\theta_i$ is the deletion pullback `deletionPullback M i`,
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$ and $A^q(N)_{\mathbb{R}}$ its
degree-$q$ piece `gradedPiece N q`.

Source: BHMPW, Proposition 3.5 (2). -/
theorem map_flatSummandEmbedding_tensorGrading (q : ℕ) :
    (tensorGrading (gradedPiece (M ／ (insertFlat F).1)) (gradedPiece (M ↾ F.1.1)) q).map
        (flatSummandEmbedding F) = flatSummand F (q + 1) := by
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨c, hc, hc'⟩ := map_liftTheta_tensorGrading_le F q ⟨u, hu, rfl⟩
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply] at hc'
    rw [mem_flatSummand_succ]
    refine ⟨c, hc, ?_⟩
    rw [flatSummandEmbedding_apply, ← hc', starDeletionPullback_apply,
      starPushforward_starPullback]
    exact congrArg (· * deletionPullback M i c) (xOf_val (insertFlat F))
  · intro u hu
    rw [mem_flatSummand_succ] at hu
    obtain ⟨c, hc, rfl⟩ := hu
    obtain ⟨w, hw, hw'⟩ := starDeletionPullback_mem F hc
    refine ⟨w, hw, ?_⟩
    rw [AlgHom.toLinearMap_apply] at hw'
    rw [flatSummandEmbedding_apply, hw', starDeletionPullback_apply,
      starPushforward_starPullback, show xOf M (insert i F.1.1) = x M (insertFlat F) from
        xOf_val (insertFlat F)]

/-! ### Ranks and degrees -/

omit [M.Finite] in
/-- For a matroid $M$, any element $i$ and `F : deletionFlats M i`, the rank of
$M \restriction (F \cup \{i\})$ is one more than the rank of $M \restriction F$ (`eRank`). -/
theorem eRank_restrict_insertFlat :
    (M ↾ (insertFlat F).1).eRank = (M ↾ F.1.1).eRank + 1 := by
  have hi : i ∉ F.1.1 := notMem_of_properFlat_deleteElem i F.1
  have hiE : i ∈ M.E := (insertFlat F).2.1.subset_ground (mem_insertFlat F)
  rw [_root_.Matroid.eRank_restrict, _root_.Matroid.eRank_restrict, insertFlat_val,
    _root_.Matroid.eRk_insert_eq_add_one ⟨hiE, by
      rw [(isFlat_of_mem_deletionFlats F).closure]; exact hi⟩]

/-- For a finite matroid $M$ and `F : deletionFlats M i`, the element `i` is a coloop of the
restriction $M \restriction (F \cup \{i\})$ (`M ↾ (insertFlat F).1`). -/
theorem isColoop_restrict_insertFlat : (M ↾ (insertFlat F).1).IsColoop i := by
  rw [_root_.Matroid.isColoop_iff_eRank_deleteElem_lt, ← restrict_eq_insertFlat_delete,
    eRank_restrict_insertFlat]
  refine (ENat.lt_add_one_iff ?_).mpr le_rfl
  rw [_root_.Matroid.eRank_restrict]
  exact (M.isRkFinite_set _).eRk_lt_top.ne

omit [M.Finite] in
/-- **Ranks for the summand of `F`**: for a matroid $M$, any element $i$, `F : deletionFlats M i`
and natural numbers $r$, $r_1$, $r_F$, if $M$, $M / (F \cup \{i\})$ and $M \restriction F$ have
ranks $r + 1$, $r_1 + 1$ and $r_F + 1$ (`eRank`), then $r = r_1 + r_F + 2$. -/
theorem rank_eq_of_insertFlat {r r₁ rF : ℕ} (hr : M.eRank = r + 1)
    (hr₁ : (M ／ (insertFlat F).1).eRank = r₁ + 1) (hrF : (M ↾ F.1.1).eRank = rF + 1) :
    r = r₁ + rF + 2 := by
  have h := _root_.Matroid.eRank_contract_add_eRk (insertFlat F).2.1.subset_ground
  rw [← _root_.Matroid.eRank_restrict, eRank_restrict_insertFlat, hr₁, hrF, hr] at h
  have h' : ((r₁ + 1 + (rF + 1 + 1) : ℕ) : ℕ∞) = ((r + 1 : ℕ) : ℕ∞) := by
    push_cast
    exact h
  have := Nat.cast_injective h'
  omega

variable [M.Loopless]

private theorem T_sub_mul {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (a b c : A ⊗[ℝ] B) : (a - b) * c = a * c - b * c :=
  sub_mul a b c

private theorem T_neg_mul {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (a b : A ⊗[ℝ] B) : -a * b = -(a * b) :=
  neg_mul a b

private theorem T_mul_add {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (a b c : A ⊗[ℝ] B) : a * (b + c) = a * b + a * c :=
  mul_add a b c

/-- For a finite loopless matroid $M$, any element $i$, `F : deletionFlats M i` and a natural number
$r_F$, if $M \restriction F$ and $M \restriction (F \cup \{i\})$ have ranks $r_F + 1$ and $r_F + 2$,
the degree map `chowDegree (M ↾ (insertFlat F).1) hr₂` of $M \restriction (F \cup \{i\})$ vanishes
on the image of the deletion pullback $\theta_i^{F \cup \{i\}}$ (`thetaRestrict F`), which lies in
degrees below the top. -/
theorem chowDegree_thetaRestrict {rF : ℕ} (hrF : (M ↾ F.1.1).eRank = rF + 1)
    (hr₂ : (M ↾ (insertFlat F).1).eRank = ((rF + 1 : ℕ) : ℕ∞) + 1) (b : ChowRing (M ↾ F.1.1)) :
    chowDegree (M ↾ (insertFlat F).1) hr₂ (thetaRestrict F b) = 0 := by
  classical
  have hb : b ∈ ⨆ q, gradedPiece (M ↾ F.1.1) q := by
    rw [(DirectSum.Decomposition.isInternal (gradedPiece (M ↾ F.1.1))).submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _
    (motive := fun b => chowDegree (M ↾ (insertFlat F).1) hr₂ (thetaRestrict F b) = 0) hb
    (fun q b hb => ?_) (by rw [map_zero, map_zero]) (fun a b ha hb => by
      rw [map_add, map_add, ha, hb, add_zero])
  rcases eq_or_ne q (rF + 1) with rfl | hq
  · rw [gradedPiece_eq_bot _ hrF (Nat.lt_succ_self rF), Submodule.mem_bot] at hb
    rw [hb, map_zero, map_zero]
  · exact chowDegree_eq_zero_of_ne _ hr₂ hq (thetaRestrict_mem_gradedPiece F hb)

/-- **Degree compatibility of $\theta_i^{F \cup \{i\}}$.** For a finite loopless matroid $M$,
any element $i$, `F : deletionFlats M i` and a natural number $r_F$, if $M \restriction F$ and
$M \restriction (F \cup \{i\})$ have ranks $r_F + 1$ and $r_F + 2$ and $j \in F$, then the deletion
pullback $\theta_i^{F \cup \{i\}}$ (`thetaRestrict F`), the class $\alpha$ of
$M \restriction (F \cup \{i\})$ represented by $j$ (`alphaClass (M ↾ (insertFlat F).1) j`) and the
degree maps $\deg_{M \restriction (F \cup \{i\})}$ and $\deg_{M \restriction F}$
(`chowDegree (M ↾ (insertFlat F).1) hr₂` and `chowDegree (M ↾ F.1.1) hrF`) satisfy
$\deg_{M \restriction (F \cup \{i\})}(\alpha\,\theta_i^{F \cup \{i\}}(b)) =$
$\deg_{M \restriction F}(b)$ for every $b \in A^*(M \restriction F)_{\mathbb{R}}$
(`ChowRing (M ↾ F.1.1)`).

Source: BHMPW, Lemma 3.3 (4), for $M \restriction (F \cup \{i\})$. -/
theorem chowDegree_alphaClass_mul_thetaRestrict {rF : ℕ} (hrF : (M ↾ F.1.1).eRank = rF + 1)
    (hr₂ : (M ↾ (insertFlat F).1).eRank = ((rF + 1 : ℕ) : ℕ∞) + 1) {j : α} (hj : j ∈ F.1.1)
    (b : ChowRing (M ↾ F.1.1)) :
    chowDegree (M ↾ (insertFlat F).1) hr₂ (alphaClass (M ↾ (insertFlat F).1) j *
      thetaRestrict F b) = chowDegree (M ↾ F.1.1) hrF b := by
  have hα := thetaRestrict_alphaClass F hj
  rw [eq_sub_iff_add_eq] at hα
  have hr' : ((M ↾ (insertFlat F).1) ＼ {i}).eRank = rF + 1 := by
    rw [← restrict_eq_insertFlat_delete]
    exact hrF
  rw [← hα, add_mul, ← map_mul, map_add, chowDegree_thetaRestrict F hrF hr₂, zero_add]
  have := deg_mul_deletionPullback_of_isColoop i (isColoop_restrict_insertFlat F) hr'
    (chowDegree_isDegreeMap _ hr₂) (chowDegree_isDegreeMap _ hr')
    (chowRingCongr (restrict_eq_insertFlat_delete F) b)
  rw [chowDegree_chowRingCongr _ hrF hr'] at this
  exact this

/-- **The degree formula on the summand of `F`**: for a finite loopless matroid $M$,
any element $i$, `F : deletionFlats M i` and natural numbers $r$, $r_1$, $r_F$, if $M$,
$M / (F \cup \{i\})$ and $M \restriction F$ have ranks $r + 1$, $r_1 + 1$ and $r_F + 1$, then for
all $u, v$ in $A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction F)_{\mathbb{R}}$, the
map $\Phi_F$ (`flatSummandEmbedding F`) and the degree maps satisfy
$\deg_M(\Phi_F(u)\,\Phi_F(v)) = -(\deg_{M / (F \cup \{i\})} \otimes \deg_{M \restriction F})(u v)$.
Here $\deg_M$, $\deg_{M / (F \cup \{i\})}$ and $\deg_{M \restriction F}$ are `chowDegree M hr`,
`chowDegree (M ／ (insertFlat F).1) hr₁` and `chowDegree (M ↾ F.1.1) hrF`;
$\deg_{M / (F \cup \{i\})} \otimes \deg_{M \restriction F}$ is
`tensorDeg (chowDegree (M ／ (insertFlat F).1) hr₁) (chowDegree (M ↾ F.1.1) hrF)`, the linear map
sending $a \otimes b$ to $\deg_{M / (F \cup \{i\})}(a)\,\deg_{M \restriction F}(b)$; and
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$.

Source: BHMPW, Proposition 3.7 (2). -/
theorem chowDegree_flatSummandEmbedding_mul {r r₁ rF : ℕ} (hr : M.eRank = r + 1)
    (hr₁ : (M ／ (insertFlat F).1).eRank = r₁ + 1) (hrF : (M ↾ F.1.1).eRank = rF + 1)
    (u v : ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ F.1.1)) :
    chowDegree M hr (flatSummandEmbedding F u * flatSummandEmbedding F v) =
      -tensorDeg (chowDegree (M ／ (insertFlat F).1) hr₁) (chowDegree (M ↾ F.1.1) hrF)
        (u * v) := by
  have hr₂ : (M ↾ (insertFlat F).1).eRank = ((rF + 1 : ℕ) : ℕ∞) + 1 := by
    rw [eRank_restrict_insertFlat, hrF]
    push_cast
    rfl
  obtain ⟨j, hj⟩ := F.1.2.2.1
  obtain ⟨k, hk⟩ := (insertFlat F).sdiff_nonempty
  rw [flatSummandEmbedding_apply, flatSummandEmbedding_apply,
    ← starPushforward_starPullback_mul, starPullback_starPushforward,
    mul_assoc (starPullback M (insertFlat F) (x M (insertFlat F))), ← liftTheta_mul,
    chowDegree_starPushforward hr hr₁ hr₂, starPullback_x_self (Set.mem_insert_of_mem _ hj) hk]
  generalize u * v = w
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    rw [liftTheta_tmul, T_sub_mul, T_neg_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, map_sub, map_neg, tensorDeg_tmul,
      tensorDeg_tmul, tensorDeg_tmul, chowDegree_thetaRestrict F hrF hr₂,
      chowDegree_alphaClass_mul_thetaRestrict F hrF hr₂ hj]
    ring
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, T_mul_add, map_add, h₁, h₂, map_add, neg_add]

/-- **Top degree vanishing**: for a finite loopless matroid $M$ of rank $r + 1$, $r \in \mathbb{N}$,
any element $i$ and `F : deletionFlats M i`, the summand `flatSummand F q` of `F` vanishes in
degrees $q \ge r$.

Source: BHMPW, Remark 3.6. -/
theorem flatSummand_eq_bot {r : ℕ} (hr : M.eRank = r + 1) {q : ℕ} (hq : r ≤ q) :
    flatSummand F q = ⊥ := by
  obtain ⟨r₁, hr₁⟩ := exists_eRank_eq_add_one (M ／ (insertFlat F).1)
    (by rw [_root_.Matroid.contract_ground]; exact (insertFlat F).sdiff_nonempty)
  obtain ⟨rF, hrF⟩ := exists_eRank_eq_add_one (M ↾ F.1.1) F.1.2.2.1
  have hrr := rank_eq_of_insertFlat F hr hr₁ hrF
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [← map_flatSummandEmbedding_tensorGrading,
    tensorGrading_eq_bot_of_lt (r₁ := r₁) (r₂ := rF)
      (fun p hp => gradedPiece_eq_bot _ hr₁ hp) (fun p hp => gradedPiece_eq_bot _ hrF hp)
      (by omega), Submodule.map_bot]

/-- **Nondegeneracy on the summand of `F`**: let $M$ be a finite loopless matroid, $i$ any element
and `F : deletionFlats M i`, let $M$, $M / (F \cup \{i\})$ and $M \restriction F$ have ranks
$r + 1$, $r_1 + 1$ and $r_F + 1$ for natural numbers $r$, $r_1$, $r_F$, and let the Chow rings of
$M / (F \cup \{i\})$ and $M \restriction F$ satisfy Poincaré duality (`IsPoincareDualityAlgebra` in
dimensions $r_1$ and $r_F$ for their graded pieces `gradedPiece` and degree maps `chowDegree`). Then
for $q \le r$, an element $d$ of `flatSummand F q` with $\deg_M(d e) = 0$ for all $e$ in the summand
`flatSummand F (r - q)` of `F` in degree $r - q$ is zero, where $\deg_M$ is the degree map
`chowDegree M hr` of $M$.

Source: BHMPW, after Proposition 3.7. -/
theorem eq_zero_of_mem_flatSummand {r r₁ rF : ℕ} (hr : M.eRank = r + 1)
    (hr₁ : (M ／ (insertFlat F).1).eRank = r₁ + 1) (hrF : (M ↾ F.1.1).eRank = rF + 1)
    (h₁ : IsPoincareDualityAlgebra (gradedPiece (M ／ (insertFlat F).1)) r₁
      (chowDegree _ hr₁))
    (h₂ : IsPoincareDualityAlgebra (gradedPiece (M ↾ F.1.1)) rF (chowDegree _ hrF))
    {q : ℕ} (hq : q ≤ r) {d : ChowRing M} (hd : d ∈ flatSummand F q)
    (h : ∀ e ∈ flatSummand F (r - q), chowDegree M hr (d * e) = 0) : d = 0 := by
  have hrr := rank_eq_of_insertFlat F hr hr₁ hrF
  have hT := h₁.tensorProduct h₂
  rcases q with _ | q
  · rw [flatSummand_zero] at hd
    exact (Submodule.mem_bot ℝ).mp hd
  rw [← map_flatSummandEmbedding_tensorGrading] at hd
  obtain ⟨u, hu, rfl⟩ := hd
  replace hu : u ∈ tensorGrading (gradedPiece (M ／ (insertFlat F).1))
    (gradedPiece (M ↾ F.1.1)) q := hu
  rcases lt_or_ge (r₁ + rF) q with hq' | hq'
  · rw [hT.eq_bot_of_lt q hq', Submodule.mem_bot] at hu
    rw [hu, map_zero]
  · suffices u = 0 by rw [this, map_zero]
    refine hT.eq_zero_of_deg_mul q hq' u hu fun v hv => ?_
    have hv' : flatSummandEmbedding F v ∈ flatSummand F (r - (q + 1)) := by
      rw [show r - (q + 1) = r₁ + rF - q + 1 by omega, ← map_flatSummandEmbedding_tensorGrading]
      exact ⟨v, hv, rfl⟩
    have := h _ hv'
    rw [chowDegree_flatSummandEmbedding_mul F hr hr₁ hrF, neg_eq_zero] at this
    exact this

end FlatSummand

/-! ### Products of summands and spanning -/

section Summands

variable {M : _root_.Matroid α} [M.Finite] {i : α}

/-- For a finite matroid $M$, any element $i$ and every $q$,
$\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}}) \subseteq A^q(M)_{\mathbb{R}}$, where the left side
is the submodule `deletionSummand M i q`, $\theta_i$ is the deletion pullback `deletionPullback M i`
and $A^q(N)_{\mathbb{R}}$ is the degree-$q$ piece `gradedPiece N q` of the Chow ring of a matroid
$N$. -/
theorem deletionSummand_le_gradedPiece (q : ℕ) : deletionSummand M i q ≤ gradedPiece M q := by
  rintro _ ⟨a, ha, rfl⟩
  exact deletionPullback_mem_gradedPiece i ha

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and every $q$, the summand
`flatSummand F q` of `F` in degree $q$ lies in $A^q(M)_{\mathbb{R}}$, the degree-$q$ piece
`gradedPiece M q` of the Chow ring of $M$. -/
theorem flatSummand_le_gradedPiece (F : deletionFlats M i) (q : ℕ) :
    flatSummand F q ≤ gradedPiece M q := by
  rcases q with _ | q
  · exact bot_le
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := (mem_flatSummand_succ F).mp hu
    rw [add_comm]
    exact mul_mem_gradedPiece _ (xOf_mem_gradedPiece_one _) (deletionPullback_mem_gradedPiece i ha)

/-- For a finite matroid $M$, any element $i$ and every $q$, the coloop summand
`coloopSummand M i q` in degree $q$ lies in
$A^q(M)_{\mathbb{R}}$, the degree-$q$ piece `gradedPiece M q` of the Chow ring of $M$. -/
theorem coloopSummand_le_gradedPiece (q : ℕ) : coloopSummand M i q ≤ gradedPiece M q := by
  rcases q with _ | q
  · exact bot_le
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_coloopSummand_succ.mp hu
    rw [add_comm]
    exact mul_mem_gradedPiece _ (xOf_mem_gradedPiece_one _) (deletionPullback_mem_gradedPiece i ha)

/-- For a finite matroid $M$, any element $i$ and $p, q \in \mathbb{N}$,
$\theta_i(A^p(M \setminus \{i\})_{\mathbb{R}}) \cdot$
$\theta_i(A^q(M \setminus \{i\})_{\mathbb{R}}) \subseteq$
$\theta_i(A^{p + q}(M \setminus \{i\})_{\mathbb{R}})$, where $\theta_i$ is the deletion pullback
`deletionPullback M i` and $A^k(N)_{\mathbb{R}}$ is the degree-$k$ piece `gradedPiece N k` of the
Chow ring of a matroid $N$. -/
theorem mul_mem_deletionSummand {p q : ℕ} {u v : ChowRing M} (hu : u ∈ deletionSummand M i p)
    (hv : v ∈ deletionSummand M i q) : u * v ∈ deletionSummand M i (p + q) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨a * b, mul_mem_gradedPiece _ ha hb, by
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul]⟩

/-- **Stability of the summand of `F` under $\theta_i$**: for a finite matroid $M$, any element $i$,
`F : deletionFlats M i` and $p, q \in \mathbb{N}$, the product $u v$ of
$u \in \theta_i(A^p(M \setminus \{i\})_{\mathbb{R}})$ and $v$ in `flatSummand F q` lies in the
summand `flatSummand F (p + q)` of `F` in degree $p + q$, where $\theta_i$ is the deletion pullback
`deletionPullback M i` and $A^p(N)_{\mathbb{R}}$ is the degree-$p$ piece `gradedPiece N p` of the
Chow ring of a matroid $N$. -/
theorem mul_mem_flatSummand (F : deletionFlats M i) {p q : ℕ} {u v : ChowRing M}
    (hu : u ∈ deletionSummand M i p) (hv : v ∈ flatSummand F q) :
    u * v ∈ flatSummand F (p + q) := by
  rcases q with _ | q
  · rw [flatSummand_zero, Submodule.mem_bot] at hv
    rw [hv, mul_zero]
    exact Submodule.zero_mem _
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := (mem_flatSummand_succ F).mp hv
  rw [← add_assoc, mem_flatSummand_succ]
  refine ⟨a * b, mul_mem_gradedPiece _ ha hb, ?_⟩
  rw [map_mul]
  change _ = deletionPullback M i a * _
  ring

/-- **Stability of the coloop summand under the deletion pullback $\theta_i$**: for a finite matroid
$M$, any element $i$ and $p, q \in \mathbb{N}$, the product $u v$ of
$u \in \theta_i(A^p(M \setminus \{i\})_{\mathbb{R}})$ and $v$ in `coloopSummand M i q` lies in the
coloop summand `coloopSummand M i (p + q)` in degree $p + q$, where $\theta_i$ is the deletion
pullback `deletionPullback M i` and $A^p(N)_{\mathbb{R}}$ is the degree-$p$ piece `gradedPiece N p`
of the Chow ring of a matroid $N$. -/
theorem mul_mem_coloopSummand {p q : ℕ} {u v : ChowRing M} (hu : u ∈ deletionSummand M i p)
    (hv : v ∈ coloopSummand M i q) : u * v ∈ coloopSummand M i (p + q) := by
  rcases q with _ | q
  · rw [coloopSummand_zero, Submodule.mem_bot] at hv
    rw [hv, mul_zero]
    exact Submodule.zero_mem _
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := mem_coloopSummand_succ.mp hv
  rw [← add_assoc, mem_coloopSummand_succ]
  refine ⟨a * b, mul_mem_gradedPiece _ ha hb, ?_⟩
  rw [map_mul]
  change _ = deletionPullback M i a * _
  ring

/-- If $i \in E$ is not a coloop of a finite matroid $M$ with ground set $E$, then the coloop
summand `coloopSummand M i q` vanishes in every degree $q$. -/
theorem coloopSummand_eq_bot_of_not_isColoop (hi : i ∈ M.E) (hic : ¬ M.IsColoop i) (q : ℕ) :
    coloopSummand M i q = ⊥ := by
  rcases q with _ | q
  · rfl
  · refine le_bot_iff.mp fun u hu => ?_
    obtain ⟨a, -, rfl⟩ := mem_coloopSummand_succ.mp hu
    rw [xOf_ground_diff_eq_zero i hi hic, zero_mul]
    exact Submodule.zero_mem _

/-- **The Chow ring is contained in the span of the summands**: for a finite matroid $M$ with ground
set $E$, $i \in E$ and every degree $q$,
$A^q(M)_{\mathbb{R}} \subseteq \theta_i(A^q(M \setminus \{i\})_{\mathbb{R}}) +$
$x_{E \setminus \{i\}}\,\theta_i(A^{q - 1}(M \setminus \{i\})_{\mathbb{R}}) +$
$\sum_{F \in S_i} x_{F \cup \{i\}}\,\theta_i(A^{q - 1}(M \setminus \{i\})_{\mathbb{R}})$, where
$\theta_i$ is the deletion pullback `deletionPullback M i`, the sum runs over $S_i$ =
`deletionFlats M i`, the three terms are `deletionSummand M i q`, `coloopSummand M i q` and the
supremum of the `flatSummand F q`, and the terms with $q - 1$ are zero for $q = 0$. Here
$A^k(N)_{\mathbb{R}}$ is the degree-$k$ piece `gradedPiece N k` of the Chow ring of a matroid $N$;
and $x_S$ is `xOf M S`, the generator attached to $S$ when $S$ is a nonempty proper flat of $M$ and
$0$ otherwise, so that $x_{E \setminus \{i\}} = 0$ when $i$ is not a coloop
(`xOf_ground_diff_eq_zero`).

Source: BHMPW, proof of Theorems 1.1 and 1.3 (1), Section 3. -/
theorem gradedPiece_le_sup_summands (hi : i ∈ M.E) (q : ℕ) :
    gradedPiece M q ≤ deletionSummand M i q ⊔ coloopSummand M i q ⊔
      ⨆ F : deletionFlats M i, flatSummand F q := by
  have one_mem : (1 : ChowRing (M ＼ {i})) ∈ gradedPiece (M ＼ {i}) 0 :=
    one_mem_gradedPiece_zero _
  rcases q with _ | q
  · rw [gradedPiece_zero, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      ⟨1, one_mem, by rw [AlgHom.toLinearMap_apply, map_one]⟩)
  induction q with
  | zero =>
    rw [gradedPiece_one, Submodule.span_le]
    rintro _ ⟨G, rfl⟩
    refine (show degreeOneSpan M i ≤ _ from sup_le (sup_le ?_ ?_) ?_)
      (x_mem_degreeOneSpan i hi G)
    · exact le_sup_left.trans le_sup_left
    · rw [Submodule.span_le]
      rintro _ ⟨F, hF, rfl⟩
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨F, hF⟩ ?_)
      rw [mem_flatSummand_succ]
      exact ⟨1, one_mem, by rw [map_one, mul_one]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
      rw [mem_coloopSummand_succ]
      exact ⟨1, one_mem, by rw [map_one, mul_one]⟩
  | succ q ih =>
    rw [gradedPiece_succ_eq_map_mul i hi (Nat.succ_pos q)]
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [Submodule.mul_sup, Submodule.mul_sup, Submodule.mul_iSup]
    refine sup_le_sup (sup_le_sup ?_ ?_) (iSup_mono fun F => ?_)
    · refine Submodule.mul_le.mpr fun u hu v hv => ?_
      have := mul_mem_deletionSummand (p := 1) hu hv
      rwa [add_comm] at this
    · refine Submodule.mul_le.mpr fun u hu v hv => ?_
      have := mul_mem_coloopSummand (p := 1) hu hv
      rwa [add_comm] at this
    · refine Submodule.mul_le.mpr fun u hu v hv => ?_
      have := mul_mem_flatSummand F (p := 1) hu hv
      rwa [add_comm] at this

/-! ### Orthogonality of the summands -/

variable [M.Loopless] {r : ℕ}

/-- For a finite loopless matroid $M$ of rank $r + 1$, $r \in \mathbb{N}$ (`hr : M.eRank = r + 1`),
any element $i$ and `F : deletionFlats M i`, every element of the summand `flatSummand F q` of `F`
(in any degree $q$) has degree zero for the degree map `chowDegree M hr`. -/
theorem chowDegree_eq_zero_of_mem_flatSummand (hr : M.eRank = r + 1) (F : deletionFlats M i)
    {q : ℕ} {v : ChowRing M} (hv : v ∈ flatSummand F q) : chowDegree M hr v = 0 := by
  rcases eq_or_ne q r with rfl | hq
  · rw [flatSummand_eq_bot F hr le_rfl, Submodule.mem_bot] at hv
    rw [hv, map_zero]
  · exact chowDegree_eq_zero_of_ne M hr hq (flatSummand_le_gradedPiece F q hv)

/-- **$\theta_i(A^*(M \setminus \{i\})_{\mathbb{R}})$ is orthogonal to the summand of `F`**: for a
finite loopless matroid $M$ of rank $r + 1$, $r \in \mathbb{N}$, any element $i$,
`F : deletionFlats M i` and the deletion pullback $\theta_i$ (`deletionPullback M i`),
$\deg_M(u v) = 0$ for all $p, q \in \mathbb{N}$,
$u \in \theta_i(A^p(M \setminus \{i\})_{\mathbb{R}})$ and $v$ in the summand `flatSummand F q` of
`F` in degree $q$, where $\deg_M$ is the degree map `chowDegree M hr` of $M$, $A^*(N)_{\mathbb{R}}$
is the Chow ring `ChowRing N` of a matroid $N$ and $A^p(N)_{\mathbb{R}}$ its degree-$p$ piece
`gradedPiece N p`.

Source: BHMPW, proof of Theorem 1.1. -/
theorem chowDegree_deletionSummand_mul_flatSummand (hr : M.eRank = r + 1)
    (F : deletionFlats M i) {p q : ℕ} {u v : ChowRing M} (hu : u ∈ deletionSummand M i p)
    (hv : v ∈ flatSummand F q) : chowDegree M hr (u * v) = 0 :=
  chowDegree_eq_zero_of_mem_flatSummand hr F (mul_mem_flatSummand F hu hv)

/-- **The summands of distinct `F` and `F'` are orthogonal**: for a finite loopless matroid $M$ of
rank $r + 1$, $r \in \mathbb{N}$, any element $i$ and `F F' : deletionFlats M i` with $F \ne F'$,
$\deg_M(u v) = 0$ for all $p, q \in \mathbb{N}$, $u$ in the summand `flatSummand F p` of `F`
and $v$ in the summand `flatSummand F' q` of `F'`, where $\deg_M$ is the degree map
`chowDegree M hr` of $M$.

Source: BHMPW, proof of Theorem 1.1, using Lemma 3.8. -/
theorem chowDegree_flatSummand_mul_flatSummand (hr : M.eRank = r + 1)
    {F F' : deletionFlats M i} (hFF' : F ≠ F') {p q : ℕ} {u v : ChowRing M}
    (hu : u ∈ flatSummand F p) (hv : v ∈ flatSummand F' q) : chowDegree M hr (u * v) = 0 := by
  rcases p with _ | p
  · rw [flatSummand_zero, Submodule.mem_bot] at hu
    rw [hu, zero_mul, map_zero]
  rcases q with _ | q
  · rw [flatSummand_zero, Submodule.mem_bot] at hv
    rw [hv, mul_zero, map_zero]
  obtain ⟨a, ha, rfl⟩ := (mem_flatSummand_succ F).mp hu
  obtain ⟨b, hb, rfl⟩ := (mem_flatSummand_succ F').mp hv
  have hne : F.1.1 ≠ F'.1.1 := fun h => hFF' (Subtype.ext (Subtype.ext h))
  by_cases h₁ : F.1.1 ⊆ F'.1.1
  · have h := xOf_insert_mul_xOf_insert_of_ssubset (M := M) (i := i)
      (Set.ssubset_iff_subset_ne.mpr ⟨h₁, hne⟩)
    have hmem : xOf M (insert i F.1.1) * deletionPullback M i (x _ F'.1 * (a * b)) ∈
        flatSummand F (1 + (p + q) + 1) := by
      rw [mem_flatSummand_succ]
      exact ⟨_, mul_mem_gradedPiece _ (x_mem_gradedPiece_one _ _)
        (mul_mem_gradedPiece _ ha hb), rfl⟩
    have heq : xOf M (insert i F.1.1) * deletionPullback M i a *
        (xOf M (insert i F'.1.1) * deletionPullback M i b) =
        xOf M (insert i F.1.1) * deletionPullback M i (x _ F'.1 * (a * b)) := by
      rw [map_mul, map_mul]
      linear_combination (deletionPullback M i a * deletionPullback M i b) * h
    rw [heq]
    exact chowDegree_eq_zero_of_mem_flatSummand hr F hmem
  by_cases h₂ : F'.1.1 ⊆ F.1.1
  · have h := xOf_insert_mul_xOf_insert_of_ssubset (M := M) (i := i)
      (Set.ssubset_iff_subset_ne.mpr ⟨h₂, hne.symm⟩)
    have hmem : xOf M (insert i F'.1.1) * deletionPullback M i (x _ F.1 * (a * b)) ∈
        flatSummand F' (1 + (p + q) + 1) := by
      rw [mem_flatSummand_succ]
      exact ⟨_, mul_mem_gradedPiece _ (x_mem_gradedPiece_one _ _)
        (mul_mem_gradedPiece _ ha hb), rfl⟩
    have heq : xOf M (insert i F.1.1) * deletionPullback M i a *
        (xOf M (insert i F'.1.1) * deletionPullback M i b) =
        xOf M (insert i F'.1.1) * deletionPullback M i (x _ F.1 * (a * b)) := by
      rw [map_mul, map_mul]
      linear_combination (deletionPullback M i a * deletionPullback M i b) * h
    rw [heq]
    exact chowDegree_eq_zero_of_mem_flatSummand hr F' hmem
  · have h := xOf_insert_mul_xOf_insert_of_not_subset (M := M) (i := i) h₁ h₂
    have heq : xOf M (insert i F.1.1) * deletionPullback M i a *
        (xOf M (insert i F'.1.1) * deletionPullback M i b) = 0 := by
      linear_combination (deletionPullback M i a * deletionPullback M i b) * h
    rw [heq, map_zero]

omit [M.Loopless] in
/-- **The coloop summand annihilates the summand of `F`**: for a finite matroid $M$ with ground set
$E$, any element $i$, `F : deletionFlats M i` and $p, q \in \mathbb{N}$, the product of an
element of
$x_{E \setminus \{i\}}\,\theta_i(A^{p - 1}(M \setminus \{i\})_{\mathbb{R}})$ (`coloopSummand M i p`,
which is $0$ for $p = 0$) and an element of the summand `flatSummand F q` of `F` is zero, where
$\theta_i$ is the deletion pullback `deletionPullback M i`, $A^k(N)_{\mathbb{R}}$ is the degree-$k$
piece `gradedPiece N k` of the Chow ring of a matroid $N$, and $x_{E \setminus \{i\}}$ and
$x_{F \cup \{i\}}$ are `xOf M (M.E \ {i})` and `xOf M (insert i F.1.1)`.

Source: BHMPW, proof of Theorem 1.1, coloop case ($x_{E \setminus \{i\}}\,x_{F \cup \{i\}} = 0$). -/
theorem coloopSummand_mul_flatSummand (F : deletionFlats M i) {p q : ℕ} {u v : ChowRing M}
    (hu : u ∈ coloopSummand M i p) (hv : v ∈ flatSummand F q) : u * v = 0 := by
  rcases p with _ | p
  · rw [coloopSummand_zero, Submodule.mem_bot] at hu
    rw [hu, zero_mul]
  rcases q with _ | q
  · rw [flatSummand_zero, Submodule.mem_bot] at hv
    rw [hv, mul_zero]
  obtain ⟨a, ha, rfl⟩ := mem_coloopSummand_succ.mp hu
  obtain ⟨b, hb, rfl⟩ := (mem_flatSummand_succ F).mp hv
  have h := xOf_ground_diff_mul_xOf_insert (M := M) (i := i) F.1
  linear_combination (deletionPullback M i a * deletionPullback M i b) * h

/-- **$\theta_i(A^*(M \setminus \{i\})_{\mathbb{R}})$ is isotropic when `i` is a coloop**: if `i` is
a coloop of a finite loopless matroid $M$, $M$ has rank $r' + 2$ and $M \setminus \{i\}$ has rank
$r' + 1$ for a natural number $r'$, then for all $p, q \in \mathbb{N}$, $\deg_M(u v) = 0$ for
$u \in \theta_i(A^p(M \setminus \{i\})_{\mathbb{R}})$ and
$v \in \theta_i(A^q(M \setminus \{i\})_{\mathbb{R}})$, where $\theta_i$ is the deletion pullback
`deletionPullback M i`, $\deg_M$ is the degree map `chowDegree M hr` of $M$, $A^*(N)_{\mathbb{R}}$
is the Chow ring `ChowRing N` of a matroid $N$ and $A^p(N)_{\mathbb{R}}$ its degree-$p$ piece
`gradedPiece N p`.

Source: BHMPW, proof of Theorem 1.1, coloop case. -/
theorem chowDegree_deletionSummand_mul_deletionSummand_of_isColoop (_hic : M.IsColoop i)
    {r' : ℕ} (hr : M.eRank = ((r' + 1 : ℕ) : ℕ∞) + 1) (hr' : (M ＼ {i}).eRank = r' + 1)
    {p q : ℕ} {u v : ChowRing M} (hu : u ∈ deletionSummand M i p)
    (hv : v ∈ deletionSummand M i q) : chowDegree M hr (u * v) = 0 := by
  have huv := mul_mem_deletionSummand hu hv
  rcases eq_or_ne (p + q) (r' + 1) with h | h
  · rw [h, deletionSummand, gradedPiece_eq_bot _ hr' (Nat.lt_succ_self r'),
      Submodule.map_bot, Submodule.mem_bot] at huv
    rw [huv, map_zero]
  · exact chowDegree_eq_zero_of_ne M hr h (deletionSummand_le_gradedPiece _ huv)

/-! ### Nondegeneracy of `θ_i(A*(M ＼ i)_ℝ)` -/

/-- **Nondegeneracy on $\theta_i(A^*(M \setminus \{i\})_{\mathbb{R}})$, `i` not a coloop**: if `i`
is not a coloop of a finite loopless matroid $M$, $M$ and $M \setminus \{i\}$ have rank $r + 1$,
$r \in \mathbb{N}$, and $A^*(M \setminus \{i\})_{\mathbb{R}}$ satisfies Poincaré duality in
dimension $r$ (`IsPoincareDualityAlgebra (gradedPiece (M ＼ {i})) r (chowDegree _ hr')`), then for
$q \le r$ an element $c \in \theta_i(A^q(M \setminus \{i\})_{\mathbb{R}})$ with $\deg_M(c e) = 0$
for all $e \in \theta_i(A^{r - q}(M \setminus \{i\})_{\mathbb{R}})$ is zero, where $\theta_i$ is the
deletion pullback `deletionPullback M i`, $\deg_M$ is the degree map `chowDegree M hr` of $M$,
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$ and $A^k(N)_{\mathbb{R}}$ its
degree-$k$ piece `gradedPiece N k`.

Source: BHMPW, proof of Theorem 1.1. -/
theorem eq_zero_of_mem_deletionSummand (hic : ¬ M.IsColoop i) (hr : M.eRank = r + 1)
    (hr' : (M ＼ {i}).eRank = r + 1)
    (hPD : IsPoincareDualityAlgebra (gradedPiece (M ＼ {i})) r (chowDegree _ hr'))
    {q : ℕ} (hq : q ≤ r) {c : ChowRing M} (hc : c ∈ deletionSummand M i q)
    (h : ∀ e ∈ deletionSummand M i (r - q), chowDegree M hr (c * e) = 0) : c = 0 := by
  obtain ⟨a, ha, rfl⟩ := hc
  suffices a = 0 by rw [this, map_zero]
  refine hPD.eq_zero_of_deg_mul q hq a ha fun b hb => ?_
  have := h _ ⟨b, hb, rfl⟩
  simp only [AlgHom.toLinearMap_apply] at this
  rwa [← map_mul, deg_deletionPullback_of_not_isColoop i hic hr
    (chowDegree_isDegreeMap M hr) (chowDegree_isDegreeMap _ hr')] at this

/-- **Nondegeneracy on the deletion and coloop summands, `i` a coloop**: if `i` is a coloop of a
finite loopless matroid $M$ with ground set $E$, $M$ has rank $r' + 2$, $M \setminus \{i\}$ has rank
$r' + 1$ for a natural number $r'$ and $A^*(M \setminus \{i\})_{\mathbb{R}}$ satisfies Poincaré
duality in dimension $r'$
(`IsPoincareDualityAlgebra (gradedPiece (M ＼ {i})) r' (chowDegree _ hr')`), then for $q \le r' + 1$
the pairing $(y, z) \mapsto \deg_M(y z)$ between the degree-$q$ and degree-$(r' + 1 - q)$ parts of
the sum $\theta_i(A^*(M \setminus \{i\})_{\mathbb{R}}) +$
$x_{E \setminus \{i\}}\,\theta_i(A^*(M \setminus \{i\})_{\mathbb{R}})$, whose degree-$k$ part is
the supremum of `deletionSummand M i k` and `coloopSummand M i k`, has trivial left kernel, where
$\theta_i$ is the deletion pullback `deletionPullback M i`, $x_{E \setminus \{i\}}$ is
`xOf M (M.E \ {i})`, $\deg_M$ is the degree map `chowDegree M hr` of $M$ and $A^*(N)_{\mathbb{R}}$
is the Chow ring `ChowRing N` of a matroid $N$.

Source: BHMPW, proof of Theorem 1.1, coloop case. -/
theorem eq_zero_of_mem_deletionSummand_sup_coloopSummand (hic : M.IsColoop i) {r' : ℕ}
    (hr : M.eRank = ((r' + 1 : ℕ) : ℕ∞) + 1) (hr' : (M ＼ {i}).eRank = r' + 1)
    (hPD : IsPoincareDualityAlgebra (gradedPiece (M ＼ {i})) r' (chowDegree _ hr'))
    {q : ℕ} (hq : q ≤ r' + 1) {y : ChowRing M}
    (hy : y ∈ deletionSummand M i q ⊔ coloopSummand M i q)
    (h : ∀ z ∈ deletionSummand M i (r' + 1 - q) ⊔ coloopSummand M i (r' + 1 - q),
      chowDegree M hr (y * z) = 0) : y = 0 := by
  have hdeg := deg_mul_deletionPullback_of_isColoop i hic hr' (chowDegree_isDegreeMap M hr)
    (chowDegree_isDegreeMap _ hr')
  obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a, ha, rfl⟩ := hc
  replace ha : a ∈ gradedPiece (M ＼ {i}) q := ha
  simp only [AlgHom.toLinearMap_apply] at h ⊢
  -- First the `x_{E \ i}` component vanishes.
  have he0 : e = 0 := by
    rcases q with _ | q
    · rwa [coloopSummand_zero, Submodule.mem_bot] at he
    obtain ⟨b, hb, rfl⟩ := mem_coloopSummand_succ.mp he
    suffices b = 0 by rw [this, map_zero, mul_zero]
    refine hPD.eq_zero_of_deg_mul q (by omega) b hb fun b' hb' => ?_
    have hz : deletionPullback M i b' ∈
        deletionSummand M i (r' + 1 - (q + 1)) ⊔ coloopSummand M i (r' + 1 - (q + 1)) :=
      Submodule.mem_sup_left ⟨b', by rwa [show r' + 1 - (q + 1) = r' - q by omega], rfl⟩
    have h1 := h _ hz
    have h2 := chowDegree_deletionSummand_mul_deletionSummand_of_isColoop hic hr hr'
      (⟨a, ha, rfl⟩ : deletionPullback M i a ∈ deletionSummand M i (q + 1))
      (⟨b', hb', rfl⟩ : deletionPullback M i b' ∈ deletionSummand M i (r' - q))
    rw [add_mul, map_add, h2, zero_add, mul_assoc, ← map_mul, hdeg] at h1
    exact h1
  subst he0
  simp only [add_zero] at h ⊢
  rcases eq_or_lt_of_le hq with rfl | hq'
  · rw [gradedPiece_eq_bot _ hr' (Nat.lt_succ_self r'), Submodule.mem_bot] at ha
    rw [ha, map_zero]
  suffices a = 0 by rw [this, map_zero]
  refine hPD.eq_zero_of_deg_mul q (by omega) a ha fun b' hb' => ?_
  have hz : xOf M (M.E \ {i}) * deletionPullback M i b' ∈
      deletionSummand M i (r' + 1 - q) ⊔ coloopSummand M i (r' + 1 - q) := by
    refine Submodule.mem_sup_right ?_
    rw [show r' + 1 - q = r' - q + 1 by omega, mem_coloopSummand_succ]
    exact ⟨b', hb', rfl⟩
  have h1 := h _ hz
  rw [mul_left_comm, ← map_mul, hdeg] at h1
  exact h1

end Summands

/-! ### Lefschetz classes on the summands -/

section Intertwining

/-- For a matroid $N$ and a real function $c$ on sets, the class $\ell(c) = \sum_F c(F)\,x_F$
(`ellClass N c`; the sum over the
nonempty proper flats $F$ of $N$, with $x_F$ the generator of the Chow ring of $N$ attached to $F$)
depends only on the values of $c$ on nonempty proper flats. -/
theorem ellClass_congr (N : _root_.Matroid α) {c d : Set α → ℝ}
    (h : ∀ K : ProperFlat N, c K.1 = d K.1) : ellClass N c = ellClass N d := by
  unfold ellClass
  congr 1
  exact finsum_congr fun K => by rw [h K]

/-- For a matroid $N$ and an element $j$, $\alpha_{N,j} = \ell(c)$ for the indicator $c$ of the sets
containing $j$, where $\alpha_{N,j} = \sum_{j \in F} x_F$ (`alphaClass N j`) and
$\ell(c) = \sum_F c(F)\,x_F$ (`ellClass N c`) are the classes of $j$ and of $c$ (sums over the
nonempty proper flats $F$ of $N$, with $x_F$ the generator of the Chow ring of $N$ attached to $F$).
-/
theorem alphaClass_eq_ellClass_indicator (N : _root_.Matroid α) (j : α)
    [∀ K : Set α, Decidable (j ∈ K)] :
    alphaClass N j = ellClass N (fun K => if j ∈ K then 1 else 0) := by
  unfold alphaClass ellClass
  congr 1
  refine finsum_congr fun K => ?_
  by_cases h : j ∈ K.1 <;> simp [finsum_eq_if, h]

/-- For a finite matroid $N$, every function `c : Set α → ℝ`, $t \in \mathbb{R}$ and element $j$,
$\ell(c - t\,\mathbf{1}_{j \in \cdot}) = \ell(c) - t\,\alpha_{N,j}$, where
$\mathbf{1}_{j \in \cdot}$ is the indicator of the sets containing $j$, and
$\ell(c) = \sum_F c(F)\,x_F$ (`ellClass N c`) and $\alpha_{N,j} = \sum_{j \in F} x_F$
(`alphaClass N j`) are the classes of $c$ and of $j$ (sums over the nonempty proper flats $F$ of
$N$, with $x_F$ the generator of the Chow ring of $N$ attached to $F$). -/
theorem ellClass_sub_mul_indicator (N : _root_.Matroid α) [N.Finite] (c : Set α → ℝ) (t : ℝ)
    (j : α) [∀ K : Set α, Decidable (j ∈ K)] :
    ellClass N (fun K => c K - t * if j ∈ K then 1 else 0) =
      ellClass N c - t • alphaClass N j := by
  rw [show (fun K => c K - t * if j ∈ K then 1 else 0) =
      c + (-t) • fun K => if j ∈ K then (1 : ℝ) else 0 by
    funext K
    simp [sub_eq_add_neg], ellClass_add, ellClass_smul, alphaClass_eq_ellClass_indicator,
    neg_smul, sub_eq_add_neg]

/-- **Strict submodularity depends only on the ground set.** -/
theorem IsStrictlySubmodular.of_ground_eq {N N' : _root_.Matroid α} (h : N.E = N'.E)
    {c : Set α → ℝ} (hc : IsStrictlySubmodular N c) : IsStrictlySubmodular N' c := by
  refine ⟨hc.1, by rw [← h]; exact hc.2.1, fun I₁ I₂ h₁ h₂ => ?_⟩
  rw [← h] at h₁ h₂
  exact hc.2.2 I₁ I₂ h₁ h₂

variable {M : _root_.Matroid α} {i : α}

/-- **The contraction part of a strictly submodular function on $M \setminus \{i\}$**: for a matroid
$M$ with ground set $E$, any element $i$, a function `c' : Set α → ℝ` strictly submodular on
$M \setminus \{i\}$ (`IsStrictlySubmodular (M ＼ {i}) c'`; only its values on subsets of
$E \setminus \{i\}$ matter), `F : deletionFlats M i` and $j \in E \setminus (F \cup \{i\})$, the
function $K \mapsto c'(K \cup F) - c'(F)\,\mathbf{1}_{j \notin K}$ is strictly submodular on
$M / (F \cup \{i\})$ (the ground set of $M / (F \cup \{i\})$ is that of $(M \setminus \{i\}) / F$),
where $\mathbf{1}_{j \notin K}$ is $1$ when $j \notin K$ and $0$ otherwise. -/
theorem isStrictlySubmodular_contract_insertFlat (F : deletionFlats M i) {c' : Set α → ℝ}
    (hc : IsStrictlySubmodular (M ＼ {i}) c') {j : α} (hj : j ∈ M.E \ (insertFlat F).1)
    [∀ K : Set α, Decidable (j ∈ K)] :
    IsStrictlySubmodular (M ／ (insertFlat F).1)
      (fun K => c' (K ∪ F.1.1) - c' F.1.1 * if j ∈ K then 0 else 1) := by
  have hF : F.1.1 ⊆ (M ＼ {i}).E := F.1.2.1.subset_ground
  have hj' : j ∈ (M.E \ {i}) \ F.1.1 :=
    ⟨⟨hj.1, fun h => hj.2 (Or.inl (Set.mem_singleton_iff.mp h))⟩, fun h => hj.2 (Or.inr h)⟩
  refine (hc.contract hF (hj' : j ∈ (M ＼ {i}).E \ F.1.1)).of_ground_eq ?_
  rw [_root_.Matroid.contract_ground, _root_.Matroid.contract_ground]
  exact (Set.sdiff_sdiff (s := M.E) (t := {i}) (u := F.1.1)).trans
    (by rw [insertFlat_val, Set.insert_eq])

/-- **The restriction part of a strictly submodular function on $M \setminus \{i\}$**: for a matroid
$M$ with ground set $E$, any element $i$, a function `c' : Set α → ℝ` strictly submodular on
$M \setminus \{i\}$ (`IsStrictlySubmodular (M ＼ {i}) c'`; only its values on subsets of
$E \setminus \{i\}$ matter), `F : deletionFlats M i` and $i' \in F$, the function
$K \mapsto c'(K) - c'(F)\,\mathbf{1}_{i' \in K}$ is strictly submodular on $M \restriction F$, where
$\mathbf{1}_{i' \in K}$ is $1$ when $i' \in K$ and $0$ otherwise. -/
theorem isStrictlySubmodular_restrict_deletionFlat (F : deletionFlats M i) {c' : Set α → ℝ}
    (hc : IsStrictlySubmodular (M ＼ {i}) c') {i' : α} (hi' : i' ∈ F.1.1)
    [∀ K : Set α, Decidable (i' ∈ K)] :
    IsStrictlySubmodular (M ↾ F.1.1) (fun K => c' K - c' F.1.1 * if i' ∈ K then 1 else 0) :=
  (hc.restrict F.1.2.1.subset_ground hi').of_ground_eq rfl

variable [M.Finite]

/-- For a finite matroid $M$, any element $i$, `F : deletionFlats M i` and every function
`c : Set α → ℝ`, $\theta_i^{F \cup \{i\}}(\ell_{M \restriction F}(c)) =$
$\ell_{M \restriction (F \cup \{i\})}(c(\cdot \setminus \{i\})) -$
$c(\emptyset)\,x_{\{i\}} - c(F)\,x_F$ (written with $x_{(F \cup \{i\}) \setminus \{i\}}$), where
$\theta_i^{F \cup \{i\}}$ is the deletion pullback `thetaRestrict F` from
$A^*(M \restriction F)_{\mathbb{R}}$ to $A^*(M \restriction (F \cup \{i\}))_{\mathbb{R}}$;
$A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$, and $\ell_N(c)$ is
`ellClass N c`, the class of $\sum_K c(K)\,x_K$ over the nonempty proper flats $K$ of $N$, with
$x_K$ the generator of the Chow ring of $N$ attached to $K$; and $x_S$ is
`xOf (M ↾ (insertFlat F).1) S`, the generator of the Chow ring of $M \restriction (F \cup \{i\})$
attached to $S$ when $S$ is a nonempty proper flat of it and $0$ otherwise. -/
theorem thetaRestrict_ellClass (F : deletionFlats M i) (c : Set α → ℝ) :
    thetaRestrict F (ellClass _ c) =
      ellClass (M ↾ (insertFlat F).1) (fun S => c (S \ {i})) -
        c ∅ • xOf (M ↾ (insertFlat F).1) {i} -
          c ((M ↾ (insertFlat F).1).E \ {i}) •
            xOf (M ↾ (insertFlat F).1) ((M ↾ (insertFlat F).1).E \ {i}) := by
  rw [thetaRestrict, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, chowRingCongr_ellClass,
    deletionPullback_ellClass']

/-- **Intertwining of the Lefschetz classes with $\Phi_F$**: for a finite matroid $M$ with ground
set $E$, any element $i$, `F : deletionFlats M i`, a function `c' : Set α → ℝ` with
$c'(\emptyset) = c'(E \setminus \{i\}) = 0$, $j \in E \setminus (F \cup \{i\})$, $i' \in F$ and
every $u$ in $A^*(M / (F \cup \{i\}))_{\mathbb{R}} \otimes A^*(M \restriction F)_{\mathbb{R}}$,
$\theta_i(\ell_{M \setminus \{i\}}(c'))\,\Phi_F(u) =$
$\Phi_F((\ell_{M / (F \cup \{i\})}(c_1) \otimes 1 + 1 \otimes \ell_{M \restriction F}(c_2))\,u)$,
where $c_1(K) = c'(K \cup F) - c'(F)\,\mathbf{1}_{j \notin K}$ and
$c_2(K) = c'(K) - c'(F)\,\mathbf{1}_{i' \in K}$ (with $\mathbf{1}_P$ equal to $1$ when $P$ holds and
$0$ otherwise), $\theta_i$ is the deletion pullback `deletionPullback M i`, $\Phi_F$ is the map
`flatSummandEmbedding F`, $\varphi^{F \cup \{i\}}$ is the pullback `starPullback M (insertFlat F)`;
$\ell_N(c)$ is `ellClass N c`, the class of $\sum_K c(K)\,x_K$ over the nonempty proper flats $K$ of
$N$, with $x_K$ the generator of the Chow ring of $N$ attached to $K$; and $A^*(N)_{\mathbb{R}}$ is
the Chow ring `ChowRing N` of a matroid $N$.

Source: BHMPW, Section 4 (where it is used); it follows from BHMPW, Proposition 2.20 for
$\varphi^{F \cup \{i\}}$. -/
theorem deletionPullback_ellClass_mul_flatSummandEmbedding (F : deletionFlats M i)
    {c' : Set α → ℝ} (h₀ : c' ∅ = 0) (h₁ : c' (M.E \ {i}) = 0) {j : α}
    (hj : j ∈ M.E \ (insertFlat F).1) {i' : α} (hi' : i' ∈ F.1.1)
    [∀ K : Set α, Decidable (j ∈ K)] [∀ K : Set α, Decidable (i' ∈ K)]
    (u : ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ F.1.1)) :
    deletionPullback M i (ellClass (M ＼ {i}) c') * flatSummandEmbedding F u =
      flatSummandEmbedding F
        ((ellClass (M ／ (insertFlat F).1)
            (fun K => c' (K ∪ F.1.1) - c' F.1.1 * if j ∈ K then 0 else 1) ⊗ₜ 1 +
          1 ⊗ₜ ellClass (M ↾ F.1.1) (fun K => c' K - c' F.1.1 * if i' ∈ K then 1 else 0)) *
          u) := by
  classical
  have hi : i ∉ F.1.1 := notMem_of_properFlat_deleteElem i F.1
  have hGi : (insertFlat F).1 \ {i} = F.1.1 := Set.insert_sdiff_self_of_notMem hi
  -- The first factor.
  have e₁ : ellClass (M ／ (insertFlat F).1)
      (fun K => (fun S => c' (S \ {i})) (K ∪ (insertFlat F).1) -
      (fun S => c' (S \ {i})) (insertFlat F).1 * if j ∈ K then 0 else 1) =
      ellClass (M ／ (insertFlat F).1)
        (fun K => c' (K ∪ F.1.1) - c' F.1.1 * if j ∈ K then 0 else 1) := by
    refine ellClass_congr _ fun K => ?_
    have hK : i ∉ K.1 := fun h => by
      have := K.2.1.subset_ground h
      rw [_root_.Matroid.contract_ground] at this
      exact this.2 (mem_insertFlat F)
    simp only [hGi]
    congr 2
    ext e
    simp only [Set.mem_sdiff, Set.mem_union, insertFlat_val, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨he | he | he, hei⟩
      · exact Or.inl he
      · exact absurd he hei
      · exact Or.inr he
    · rintro (he | he)
      · exact ⟨Or.inl he, fun h => hK (h ▸ he)⟩
      · exact ⟨Or.inr (Or.inr he), fun h => hi (h ▸ he)⟩
  -- The second factor.
  have e₂ : ellClass (M ↾ (insertFlat F).1) (fun K => (fun S => c' (S \ {i})) K -
      (fun S => c' (S \ {i})) (insertFlat F).1 * if i ∈ K then 1 else 0) =
      thetaRestrict F
        (ellClass (M ↾ F.1.1) (fun K => c' K - c' F.1.1 * if i' ∈ K then 1 else 0)) := by
    have hE : (M ↾ (insertFlat F).1).E \ {i} = F.1.1 := hGi
    simp only [hGi]
    rw [ellClass_sub_mul_indicator, ellClass_sub_mul_indicator, map_sub, map_smul,
      thetaRestrict_ellClass, thetaRestrict_alphaClass F hi', hE, h₀, zero_smul, sub_zero,
      alphaClass_eq (M ↾ (insertFlat F).1) (mem_insertFlat F) (Set.mem_insert_of_mem _ hi'),
      smul_sub]
    abel
  rw [deletionPullback_ellClass i c' h₀ h₁, flatSummandEmbedding_apply,
    flatSummandEmbedding_apply, ← starPushforward_starPullback_mul,
    starPullback_ellClass (fun S => c' (S \ {i})) (mem_insertFlat F) hj, e₁, e₂, liftTheta_mul,
    map_add, liftTheta_tmul, liftTheta_tmul, thetaRestrict_one]

/-- **Stability of the summand of `F` under $\theta_i(\ell(c'))$**: for a finite matroid $M$, any
element $i$, `F : deletionFlats M i`, every function `c' : Set α → ℝ`, the deletion pullback
$\theta_i$ (`deletionPullback M i`) and the class $\ell(c') = \sum_K c'(K)\,x_K$
(`ellClass (M ＼ {i}) c'`) of $M \setminus \{i\}$ (the sum over the nonempty proper flats $K$ of
$M \setminus \{i\}$, with $x_K$ the generator attached to $K$), multiplication by
$\theta_i(\ell(c'))$ maps, for every $q$, the summand `flatSummand F q` of `F` in degree $q$ into
the summand `flatSummand F (q + 1)` of `F` in degree $q + 1$. -/
theorem deletionPullback_ellClass_mul_mem_flatSummand (F : deletionFlats M i) (c' : Set α → ℝ)
    {q : ℕ} {v : ChowRing M} (hv : v ∈ flatSummand F q) :
    deletionPullback M i (ellClass (M ＼ {i}) c') * v ∈ flatSummand F (q + 1) := by
  rw [add_comm]
  exact mul_mem_flatSummand F ⟨_, ellClass_mem_gradedPiece_one _ c', rfl⟩ hv

end Intertwining

end MathlibExt.Combinatorics.Matroid.Chow
