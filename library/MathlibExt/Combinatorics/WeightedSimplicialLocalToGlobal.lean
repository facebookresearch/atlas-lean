/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedSimplicialWalks
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# From the links of a weighted complex to its down-up walks

`downUpWalk_spectralGap_ge` bounds the spectral gap of the down-up walk on the `k`-faces of a pure
weighted complex below by the product of the worst spectral gaps of the walks on its links.

One up step on functions of `(n + 1)`-vertex faces splits into the walks on the links of the
`n`-vertex faces (`up_le`). Bounding each of these by its second eigenvalue on the mean-zero
functions leaves a down step one rank lower, and the up and down steps are adjoint, so the bound
follows by induction on the rank (`down_le`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics

/-- **Second largest eigenvalue.** For an endomorphism $T$ of a finite-dimensional real vector
space, list the real roots of its characteristic polynomial in decreasing order, each repeated
according to its multiplicity as a root. The second entry of the list is $\lambda_2(T)$; it equals
the first when the largest root is repeated. If the list has fewer than two entries, $\lambda_2(T)$
is $0$ by convention. -/
def secondEigenvalue {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (T : Module.End ℝ V) : ℝ :=
  (T.charpoly.roots.sort (· ≥ ·)).getD 1 0

section Variational

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E}

private theorem sort_roots_eq (hT : T.IsSymmetric) :
    T.charpoly.roots.sort (· ≥ ·) = List.ofFn (hT.eigenvalues rfl) := by
  simpa using hT.sort_roots_charpoly_eq_eigenvalues rfl

private theorem secondEigenvalue_eq (hT : T.IsSymmetric) (h : 1 < Module.finrank ℝ E) :
    secondEigenvalue T = hT.eigenvalues rfl ⟨1, h⟩ := by
  simp [secondEigenvalue, sort_roots_eq hT, h]

-- Some combination of the first two eigenvectors is orthogonal to `o`.
private theorem secondEigenvalue_le (hT : T.IsSymmetric) {o : E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ⟪o, x⟫_ℝ = 0 → ⟪T x, x⟫_ℝ ≤ c * ⟪x, x⟫_ℝ) : secondEigenvalue T ≤ c := by
  by_cases hn : 1 < Module.finrank ℝ E
  · rw [secondEigenvalue_eq hT hn]
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, zero_lt_one.trans hn⟩
    let i₁ : Fin (Module.finrank ℝ E) := ⟨1, hn⟩
    let e := hT.eigenvectorBasis rfl
    let μ := hT.eigenvalues rfl
    have hμ : μ i₁ ≤ μ i₀ := hT.eigenvalues_antitone rfl (Fin.mk_le_mk.mpr zero_le_one)
    have he (i) : T (e i) = μ i • e i := hT.apply_eigenvectorBasis rfl i
    have h₀₁ : ⟪e i₀, e i₁⟫_ℝ = 0 := e.inner_eq_zero (by simp [i₀, i₁])
    have h₁₀ : ⟪e i₁, e i₀⟫_ℝ = 0 := e.inner_eq_zero (by simp [i₀, i₁])
    have hone (i) : ⟪e i, e i⟫_ℝ = 1 := e.inner_eq_one i
    by_cases ho : ⟪o, e i₁⟫_ℝ = 0
    · have h' := h _ ho
      rwa [he, inner_smul_left, hone, mul_one, mul_one] at h'
    · have h' := h (⟪o, e i₁⟫_ℝ • e i₀ - ⟪o, e i₀⟫_ℝ • e i₁) (by
        rw [inner_sub_right, inner_smul_right, inner_smul_right]
        ring)
      simp only [map_sub, map_smul, he, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, h₀₁, h₁₀, hone, RCLike.conj_to_real] at h'
      have hsq : 0 < ⟪o, e i₁⟫_ℝ ^ 2 := sq_pos_of_ne_zero ho
      refine le_of_mul_le_mul_right ?_ (add_pos_of_pos_of_nonneg hsq (sq_nonneg ⟪o, e i₀⟫_ℝ))
      linear_combination h' + mul_le_mul_of_nonneg_left hμ hsq.le
  · simpa [secondEigenvalue, sort_roots_eq hT, hn] using hc

private theorem inner_le_of_inner_eigenvector_eq_zero (hT : T.IsSymmetric)
    (hn : 1 < Module.finrank ℝ E) {x : E}
    (hx : ⟪hT.eigenvectorBasis rfl ⟨0, zero_lt_one.trans hn⟩, x⟫_ℝ = 0) :
    ⟪T x, x⟫_ℝ ≤ secondEigenvalue T * ⟪x, x⟫_ℝ := by
  let e := hT.eigenvectorBasis rfl
  rw [secondEigenvalue_eq hT hn, ← e.sum_inner_mul_inner, ← e.sum_inner_mul_inner,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hT, hT.apply_eigenvectorBasis, inner_smul_right, mul_assoc, real_inner_comm (e i) x]
  rcases Nat.eq_zero_or_pos i with hi | hi
  · rw [show e i = e ⟨0, zero_lt_one.trans hn⟩ from congrArg e (Fin.ext hi), hx]
    simp
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone rfl (Fin.mk_le_of_le_val hi))
      (mul_self_nonneg _)

-- Some combination of `o` and `x` is orthogonal to the first eigenvector.
private theorem inner_le_secondEigenvalue (hT : T.IsSymmetric) {o : E} (ho : o ≠ 0)
    (hTo : T o = o) (h₁ : ∀ x, ⟪T x, x⟫_ℝ ≤ ⟪x, x⟫_ℝ) {x : E} (hx : ⟪o, x⟫_ℝ = 0) :
    ⟪T x, x⟫_ℝ ≤ secondEigenvalue T * ⟪x, x⟫_ℝ := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp
  have hxo : ⟪x, o⟫_ℝ = 0 := by rw [real_inner_comm, hx]
  have hn : 1 < Module.finrank ℝ E := by
    have hli : LinearIndependent ℝ ![o, x] :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ)
        (by simp [Fin.forall_fin_two, ho, hx₀])
        (by simp [Pairwise, Fin.forall_fin_two, hx, hxo])
    have h := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin] at h
  set e := hT.eigenvectorBasis rfl ⟨0, zero_lt_one.trans hn⟩
  by_cases hs : ⟪e, x⟫_ℝ ^ 2 * ⟪o, o⟫_ℝ + ⟪e, o⟫_ℝ ^ 2 * ⟪x, x⟫_ℝ = 0
  · refine inner_le_of_inner_eigenvector_eq_zero hT hn ?_
    have h := (add_eq_zero_iff_of_nonneg (mul_nonneg (sq_nonneg _) real_inner_self_nonneg)
      (mul_nonneg (sq_nonneg _) real_inner_self_nonneg)).mp hs
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h.1).resolve_right (inner_self_ne_zero.mpr ho))
  · have h := inner_le_of_inner_eigenvector_eq_zero hT hn
      (x := ⟪e, x⟫_ℝ • o - ⟪e, o⟫_ℝ • x) (by
        rw [inner_sub_right, inner_smul_right, inner_smul_right]
        ring)
    have hox : ⟪T x, o⟫_ℝ = 0 := by rw [hT, hTo, hxo]
    simp only [map_sub, map_smul, hTo, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hx, hxo, hox, RCLike.conj_to_real] at h
    have hpos : 0 < ⟪e, x⟫_ℝ ^ 2 * ⟪o, o⟫_ℝ + ⟪e, o⟫_ℝ ^ 2 * ⟪x, x⟫_ℝ :=
      lt_of_le_of_ne (add_nonneg (mul_nonneg (sq_nonneg _) real_inner_self_nonneg)
        (mul_nonneg (sq_nonneg _) real_inner_self_nonneg)) (Ne.symm hs)
    refine le_of_mul_le_mul_right ?_ hpos
    linear_combination mul_le_mul_of_nonneg_right h (real_inner_self_nonneg (x := x)) +
      mul_le_mul_of_nonneg_left (h₁ x) (mul_nonneg (sq_nonneg ⟪e, x⟫_ℝ)
        (real_inner_self_nonneg (x := o)))

end Variational

section Weighted

variable {ι : Type*} [Fintype ι] {π : ι → ℝ}

-- The inner product of real functions on a finite set with weights `π`.
private def pairing (π f g : ι → ℝ) : ℝ := ∑ x, π x * f x * g x

private theorem pairing_comm (f g : ι → ℝ) : pairing π f g = pairing π g f :=
  Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem pairing_self_nonneg (hπ : ∀ x, 0 < π x) (f : ι → ℝ) : 0 ≤ pairing π f f :=
  Finset.sum_nonneg fun x _ => by
    rw [mul_assoc]
    exact mul_nonneg (hπ x).le (mul_self_nonneg _)

private abbrev weightedCore (hπ : ∀ x, 0 < π x) : InnerProductSpace.Core ℝ (ι → ℝ) where
  inner := pairing π
  conj_inner_symm f g := pairing_comm g f
  re_inner_nonneg := pairing_self_nonneg hπ
  add_left f g h := by
    simp only [pairing, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  smul_left f g r := by
    simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun _ _ => by ring
  definite f hf := by
    ext x
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by
      rw [mul_assoc]
      exact mul_nonneg (hπ x).le (mul_self_nonneg (f x))).mp hf x (Finset.mem_univ x)
    simpa [(hπ x).ne'] using this

-- For a map that is self-adjoint for positive weights, `λ₂` is governed by the mean-zero functions.
private theorem weighted_secondEigenvalue [Nonempty ι] (hπ : ∀ x, 0 < π x)
    {T : Module.End ℝ (ι → ℝ)} (hT : ∀ f g, pairing π (T f) g = pairing π f (T g)) :
    (∀ c, 0 ≤ c → (∀ f, pairing π f 1 = 0 → pairing π (T f) f ≤ c * pairing π f f) →
      secondEigenvalue T ≤ c) ∧
    (T 1 = 1 → (∀ f, pairing π (T f) f ≤ pairing π f f) → ∀ f, pairing π f 1 = 0 →
      pairing π (T f) f ≤ secondEigenvalue T * pairing π f f) := by
  let core := weightedCore hπ
  have hs : @LinearMap.IsSymmetric ℝ (ι → ℝ) _ core.toNormedAddCommGroup.toSeminormedAddCommGroup
    (InnerProductSpace.ofCore core.toCore) T := hT
  exact ⟨fun c hc h => @secondEigenvalue_le _ core.toNormedAddCommGroup
      (InnerProductSpace.ofCore core.toCore) _ T hs 1 c hc
      fun f hf => h f ((pairing_comm f 1).trans hf),
    fun h₁ hle f hf => @inner_le_secondEigenvalue _ core.toNormedAddCommGroup
      (InnerProductSpace.ofCore core.toCore) _ T hs 1 one_ne_zero h₁ hle f
      ((pairing_comm 1 f).trans hf)⟩

end Weighted

namespace PureWeightedComplex

open RationalSimplicialHomologyShared (facesOfCard)
open PureWeightedComplexOfRank (subfaces)

local notation "Lk" => RationalSimplicialHomologyShared.link

variable {K : Finset (Finset ℕ)} {d k m n r : ℕ} (X : PureWeightedComplex K d)

/-- **Worst second eigenvalue among the links of one rank.** Let $X$ be a pure weighted complex of
dimension $d$ and let $0 \le n < d$. This is the largest value of $\lambda_2(M_\tau)$ over the
faces $\tau$ of $X$ with $n$ vertices, a finite nonempty set. Here $M_\tau$ is the random-walk
operator of the link of $\tau$, which moves from a vertex of the link to a neighbour with
probability proportional to the weight of the edge between them, and $\lambda_2$ is the second
largest eigenvalue counted with multiplicity. With $n = j + 1$ this is $\gamma_j$ for
$-1 \le j \le d - 2$; at $n = 0$ the only face is the empty one, whose link is $X$ itself.

Source: [V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and
applications* (arXiv:2001.02827v3, §2.3, p. 12)][alev2020higherorder]. -/
def maxLinkSecondEigenvalue (hn : n < d) : ℝ :=
  ⨆ τ : facesOfCard K n, secondEigenvalue (Matrix.toLin' (X.link τ hn).operator)

-- The induced law on faces with `m` vertices, as a real weight.
private abbrev mass (hm : m ≤ d + 1) : facesOfCard K m → ℝ :=
  fun τ => (X.faceLaw hm τ).toReal

private theorem mass_pos (hm : m ≤ d + 1) (τ : facesOfCard K m) : 0 < X.mass hm τ :=
  X.faceLaw_toReal_pos hm τ

section Conditioning

-- Adjoining `ρ` to the faces of its link gives the faces that contain `ρ`.
private def join (ρ : facesOfCard K n) (h : n + m = r) (s : facesOfCard (Lk K ρ.val) m) :
    facesOfCard K r :=
  ⟨s.val ∪ ρ.val, by
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp s.property
    obtain ⟨_, hdis, hu⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    rw [Finset.card_union_of_disjoint hdis, hc, (Finset.mem_filter.mp ρ.property).2, add_comm, h]⟩

private theorem disjoint_link (ρ : facesOfCard K n) (s : facesOfCard (Lk K ρ.val) m) :
    Disjoint s.val ρ.val :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp s.property).1).2.1

include X in
private theorem sum_join (ρ : facesOfCard K n) (h : n + m = r) (g : facesOfCard K r → ℝ) :
    ∑ s, g (join ρ h s) = ∑ σ : facesOfCard K r with ρ.val ⊆ σ.val, g σ := by
  refine Finset.sum_bij (fun s _ => join ρ h s) ?_ ?_ ?_ fun _ _ => rfl
  · exact fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩
  · intro s _ t _ hst
    have hd (s : facesOfCard (Lk K ρ.val) m) : (join ρ h s).val \ ρ.val = s.val :=
      Finset.union_sdiff_cancel_right (disjoint_link ρ s)
    exact Subtype.ext ((hd s).symm.trans ((congrArg (fun σ => σ.val \ ρ.val) hst).trans (hd t)))
  · intro σ hσ
    have hsub := (Finset.mem_filter.mp hσ).2
    obtain ⟨hK, hc⟩ := Finset.mem_filter.mp σ.property
    refine ⟨⟨σ.val \ ρ.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨X.simplicial _ hK _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩, ?_⟩⟩,
      Finset.mem_univ _, Subtype.ext (Finset.sdiff_union_of_subset hsub)⟩
    · rw [Finset.sdiff_union_of_subset hsub]
      exact hK
    · rw [Finset.card_sdiff_of_subset hsub, hc, (Finset.mem_filter.mp ρ.property).2, ← h,
        Nat.add_sub_cancel_left]

variable (hn : n < d) (ρ : facesOfCard K n)

-- The induced laws of the link are the induced laws of the complex conditioned on `ρ`.
private theorem link_faceLaw (hm : m ≤ d - n + 1) (h : n + m = r) (hr : r ≤ d + 1)
    (s : facesOfCard (Lk K ρ.val) m) :
    ((X.linkComplex ρ hn).faceLaw hm s).toReal = (X.faceLaw hr (join ρ h s)).toReal /
      (r.choose n * (X.faceLaw (Nat.le_succ_of_le hn.le) ρ).toReal) := by
  have ht : n + (d - n + 1) = d + 1 := by omega
  set B := ∑ σ : facesOfCard K (d + 1) with ρ.val ⊆ σ.val, (X.topLaw σ).toReal with hB
  have htop (t : facesOfCard (Lk K ρ.val) (d - n + 1)) :
      ((X.linkComplex ρ hn).topLaw t).toReal = (X.topLaw (join ρ ht t)).toReal / B := by
    rw [hB, ← X.sum_join ρ ht fun σ => (X.topLaw σ).toReal]
    change (X.topLaw (join ρ ht t) * (∑' s, X.topLaw (join ρ ht s))⁻¹).toReal = _
    rw [tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_sum fun _ _ => X.topLaw.apply_ne_top _, div_eq_mul_inv]
  have hsum : (∑ t : facesOfCard (Lk K ρ.val) (d - n + 1) with s.val ⊆ t.val,
      ((X.linkComplex ρ hn).topLaw t).toReal) =
      (∑ σ : facesOfCard K (d + 1) with (join ρ h s).val ⊆ σ.val, (X.topLaw σ).toReal) / B := by
    have hsub (t : facesOfCard (Lk K ρ.val) (d - n + 1)) :
        s.val ⊆ t.val ↔ (join ρ h s).val ⊆ (join ρ ht t).val :=
      ⟨Finset.union_subset_union_left, fun hst x hx =>
        (Finset.mem_union.mp (hst (Finset.mem_union_left _ hx))).resolve_right
          (Finset.disjoint_left.mp (disjoint_link ρ s) hx)⟩
    simp_rw [htop, hsub]
    rw [← Finset.sum_div, Finset.sum_filter, X.sum_join ρ ht fun σ =>
      if (join ρ h s).val ⊆ σ.val then (X.topLaw σ).toReal else 0, ← Finset.sum_filter,
      Finset.filter_filter]
    refine congrArg (· / B) (Finset.sum_congr (Finset.filter_congr fun σ _ => ?_) fun _ _ => rfl)
    exact and_iff_right_of_imp Finset.subset_union_right.trans
  have hBpos : 0 < B := by
    have := X.faceLaw_toReal_pos (Nat.le_succ_of_le hn.le) ρ
    rw [X.faceLaw_toReal] at this
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mp this
  have hc : ((d + 1).choose r : ℝ) * r.choose n = (d + 1).choose n * (d - n + 1).choose m := by
    have := Nat.choose_mul (n := d + 1) (k := r) (s := n) (by omega)
    rw [show d + 1 - n = d - n + 1 by omega, show r - n = m by omega] at this
    exact_mod_cast this
  have h₁ : ((d + 1).choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have h₂ : (r.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h₃ : ((d + 1).choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h₄ : ((d - n + 1).choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  rw [(X.linkComplex ρ hn).faceLaw_toReal, hsum, X.faceLaw_toReal, X.faceLaw_toReal, ← hB]
  field_simp
  linear_combination (∑ σ : facesOfCard K (d + 1) with (join ρ h s).val ⊆ σ.val,
    (X.topLaw σ).toReal) * hc

end Conditioning

-- Normalisation and adjointness of the up and down steps. The coface masses are read off the links,
-- instead of the count over top faces that `WeightedSimplicialWalks` uses.
section Steps

variable (hm : m ≤ d)

private theorem cofaceMass (τ : facesOfCard K m) :
    ∑ σ : facesOfCard K (m + 1) with τ.val ⊆ σ.val, X.mass (Nat.succ_le_succ hm) σ =
      (m + 1 : ℝ) * X.mass (Nat.le_succ_of_le hm) τ := by
  rcases hm.lt_or_eq with h | rfl
  · -- The vertex law of the link of `τ` has total mass one.
    have hs := (X.linkComplex τ h).sum_faceLaw_toReal (Nat.succ_le_succ (Nat.zero_le _))
    have hτ := X.mass_pos (Nat.le_succ_of_le hm) τ
    simp only [X.link_faceLaw h τ (Nat.succ_le_succ (Nat.zero_le _)) rfl (Nat.succ_le_succ hm),
      ← Finset.sum_div, Nat.choose_succ_self_right] at hs
    rw [div_eq_one_iff_eq (by positivity)] at hs
    rw [← X.sum_join τ rfl (X.mass (Nat.succ_le_succ hm))]
    exact_mod_cast hs
  · have ht : X.mass (Nat.succ_le_succ hm) = fun σ => (X.topLaw σ).toReal :=
      funext fun σ => congrArg (fun p => (p σ).toReal) X.faceLaw_top
    have hτ : X.mass (Nat.le_succ_of_le hm) τ = _ := X.faceLaw_toReal _ τ
    rw [ht, hτ, Nat.choose_succ_self_right]
    push_cast
    field_simp

private theorem up_apply (f : facesOfCard K m → ℝ) (σ : facesOfCard K (m + 1)) :
    upOperator K m f σ = (∑ τ : facesOfCard K m with τ.val ⊆ σ.val, f τ) / (m + 1 : ℝ) := by
  refine congrArg (· / (m + 1 : ℝ)) (Finset.sum_congr ?_ fun _ _ => rfl)
  ext τ
  simp [subfaces, Finset.mem_powersetCard, (Finset.mem_filter.mp τ.property).2]

include X in
private theorem up_one : upOperator K m 1 = 1 := by
  ext σ
  obtain ⟨hK, hc⟩ := Finset.mem_filter.mp σ.property
  have hs : (subfaces σ m).card = m + 1 := by
    rw [subfaces, Finset.card_subtype, Finset.filter_true_of_mem (p := (· ∈ facesOfCard K m)),
      Finset.card_powersetCard, hc, Nat.choose_succ_self_right]
    exact fun τ hτ => Finset.mem_filter.mpr ⟨X.simplicial _ hK τ
      (Finset.mem_powersetCard.mp hτ).1, (Finset.mem_powersetCard.mp hτ).2⟩
  have hp : (m + 1 : ℝ) ≠ 0 := by positivity
  simp [upOperator, hs, hp]

private theorem mass_mul_down (g : facesOfCard K (m + 1) → ℝ) (τ : facesOfCard K m) :
    X.mass (Nat.le_succ_of_le hm) τ * X.downOperator hm g τ =
      (∑ σ : facesOfCard K (m + 1) with τ.val ⊆ σ.val,
        X.mass (Nat.succ_le_succ hm) σ * g σ) / (m + 1 : ℝ) := by
  have hτ := X.mass_pos (Nat.le_succ_of_le hm) τ
  have hc := X.cofaceMass hm τ
  simp only [mass] at hc hτ
  simp only [downOperator, LinearMap.coe_mk, AddHom.coe_mk, hc]
  field_simp

private theorem down_one : X.downOperator hm 1 = 1 := by
  ext τ
  refine mul_left_cancel₀ (X.mass_pos (Nat.le_succ_of_le hm) τ).ne' ?_
  have hp : (m + 1 : ℝ) ≠ 0 := by positivity
  simp only [X.mass_mul_down, Pi.one_apply, mul_one, X.cofaceMass hm]
  field_simp

private theorem adjoint (f : facesOfCard K m → ℝ) (g : facesOfCard K (m + 1) → ℝ) :
    pairing (X.mass (Nat.le_succ_of_le hm)) (X.downOperator hm g) f =
      pairing (X.mass (Nat.succ_le_succ hm)) (upOperator K m f) g := by
  simp only [pairing, X.mass_mul_down, up_apply, Finset.sum_filter, Finset.sum_div,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  split <;> ring

end Steps

section Pairs

variable (hm : m ≤ d)

-- The mass of the union of two faces of one rank when it is a face of the next rank.
private def pairMass (τ τ' : facesOfCard K m) : ℝ :=
  if h : τ.val ∪ τ'.val ∈ facesOfCard K (m + 1) then
    (X.faceLaw (Nat.succ_le_succ hm) ⟨_, h⟩).toReal else 0

private theorem pairMass_comm (τ τ' : facesOfCard K m) :
    X.pairMass hm τ τ' = X.pairMass hm τ' τ := by
  have h := Finset.union_comm τ.val τ'.val
  unfold pairMass
  simp only [h]

-- Two distinct faces of one rank have at most one common coface of the next rank, their union.
private theorem commonCofaceMass (τ τ' : facesOfCard K m) :
    (∑ σ : facesOfCard K (m + 1) with τ.val ⊆ σ.val ∧ τ'.val ⊆ σ.val,
      (X.faceLaw (Nat.succ_le_succ hm) σ).toReal) =
    (if τ = τ' then (m + 1 : ℝ) * (X.faceLaw (Nat.le_succ_of_le hm) τ).toReal else 0) +
      X.pairMass hm τ τ' := by
  have hτ := (Finset.mem_filter.mp τ.property).2
  have hτ' := (Finset.mem_filter.mp τ'.property).2
  by_cases he : τ = τ'
  · subst he
    have hu : τ.val ∪ τ.val ∉ facesOfCard K (m + 1) := fun h => by
      have := (Finset.mem_filter.mp h).2
      rw [Finset.union_self, hτ] at this
      omega
    simp only [and_self, X.cofaceMass hm, ↓reduceIte, pairMass, hu, dite_false, add_zero]
  · have hlt : m < (τ.val ∪ τ'.val).card := by
      by_contra hle
      have h₁ := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := τ'.val))
        (by omega : (τ.val ∪ τ'.val).card ≤ τ.val.card)
      have h₂ := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := τ.val))
        (by omega : (τ.val ∪ τ'.val).card ≤ τ'.val.card)
      exact he (Subtype.ext (h₁.trans h₂.symm))
    have hσ (σ : facesOfCard K (m + 1)) :
        τ.val ⊆ σ.val ∧ τ'.val ⊆ σ.val ↔ τ.val ∪ τ'.val = σ.val := by
      rw [← Finset.union_subset_iff]
      exact ⟨fun h => Finset.eq_of_subset_of_card_le h
        ((Finset.mem_filter.mp σ.property).2.le.trans hlt), fun h => h.subset⟩
    simp only [hσ, he, ↓reduceIte, zero_add, pairMass]
    split
    · next h =>
        have hs : (Finset.univ.filter fun σ : facesOfCard K (m + 1) =>
            τ.val ∪ τ'.val = σ.val) = {⟨_, h⟩} := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Subtype.ext_iff, eq_comm]
        rw [hs, Finset.sum_singleton]
    · next h =>
        refine Finset.sum_eq_zero fun σ hσ => absurd ?_ h
        rw [(Finset.mem_filter.mp hσ).2]
        exact σ.property

private theorem pairing_up (f g : facesOfCard K m → ℝ) :
    (m + 1 : ℝ) ^ 2 * pairing (X.mass (Nat.succ_le_succ hm)) (upOperator K m f) (upOperator K m g) =
      (m + 1 : ℝ) * pairing (X.mass (Nat.le_succ_of_le hm)) f g +
        ∑ τ, ∑ τ', X.pairMass hm τ τ' * f τ * g τ' := by
  have hp : (m + 1 : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ σ : facesOfCard K (m + 1), ∑ τ, ∑ τ',
        (if τ.val ⊆ σ.val ∧ τ'.val ⊆ σ.val then
          (X.faceLaw (Nat.succ_le_succ hm) σ).toReal else 0) * f τ * g τ' := by
      rw [pairing, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [up_apply, Finset.sum_filter]
      rw [show ∀ M a b : ℝ, (m + 1 : ℝ) ^ 2 * (M * (a / (m + 1)) * (b / (m + 1))) = M * (a * b)
        from fun M a b => by field_simp, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ' _ => ?_
      by_cases h₁ : τ.val ⊆ σ.val <;> by_cases h₂ : τ'.val ⊆ σ.val <;> simp [h₁, h₂, mul_assoc]
    _ = ∑ τ, ∑ τ', ((if τ = τ' then
          (m + 1 : ℝ) * (X.faceLaw (Nat.le_succ_of_le hm) τ).toReal else 0) +
        X.pairMass hm τ τ') * f τ * g τ' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [← X.commonCofaceMass, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
    _ = _ := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, pairing, Finset.mul_sum, mul_assoc]

private theorem sum_pairMass (τ : facesOfCard K m) :
    ∑ τ', X.pairMass hm τ τ' =
      (m : ℝ) * (m + 1) * (X.faceLaw (Nat.le_succ_of_le hm) τ).toReal := by
  have h := X.pairing_up hm (Pi.single τ 1) 1
  rw [X.up_one, ← X.adjoint hm, X.down_one hm, pairing_comm] at h
  simp only [pairing, Pi.single_apply, Pi.one_apply, mul_one, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  linear_combination -h

private theorem sum_pairMass_mul_le (f : facesOfCard K m → ℝ) :
    ∑ τ, ∑ τ', X.pairMass hm τ τ' * f τ * f τ' ≤
      (m : ℝ) * (m + 1) * pairing (X.mass (Nat.le_succ_of_le hm)) f f := by
  have h₀ : 0 ≤ ∑ τ, ∑ τ', X.pairMass hm τ τ' * (f τ - f τ') ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by
      unfold pairMass
      split
      exacts [ENNReal.toReal_nonneg, le_rfl]) (sq_nonneg _)
  have h₁ : ∑ τ, ∑ τ', X.pairMass hm τ τ' * f τ ^ 2 =
      (m : ℝ) * (m + 1) * pairing (X.mass (Nat.le_succ_of_le hm)) f f := by
    simp only [← Finset.sum_mul, X.sum_pairMass hm, pairing, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : ∑ τ, ∑ τ', X.pairMass hm τ τ' * f τ' ^ 2 =
      (m : ℝ) * (m + 1) * pairing (X.mass (Nat.le_succ_of_le hm)) f f := by
    rw [Finset.sum_comm, ← h₁]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [X.pairMass_comm]
  have h₃ : ∑ τ, ∑ τ', X.pairMass hm τ τ' * (f τ - f τ') ^ 2 =
      (∑ τ, ∑ τ', X.pairMass hm τ τ' * f τ ^ 2) + (∑ τ, ∑ τ', X.pairMass hm τ τ' * f τ' ^ 2) -
        2 * ∑ τ, ∑ τ', X.pairMass hm τ τ' * f τ * f τ' := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  linarith

end Pairs

section Links

variable (hn : n < d) (ρ : facesOfCard K n)

-- The walk on the vertices of the link of `ρ`, and the pairing for its stationary law.
private abbrev linkWalk : Module.End ℝ (facesOfCard (Lk K ρ.val) 1 → ℝ) :=
  Matrix.toLin' (X.link ρ hn).operator

private abbrev linkMass : facesOfCard (Lk K ρ.val) 1 → ℝ :=
  fun u => ((X.linkComplex ρ hn).faceLaw (Nat.succ_le_succ (Nat.zero_le _)) u).toReal

private abbrev linkPairing (f g : facesOfCard (Lk K ρ.val) 1 → ℝ) : ℝ :=
  pairing (X.linkMass hn ρ) f g

private abbrev linkPairMass (u v : facesOfCard (Lk K ρ.val) 1) : ℝ :=
  (X.linkComplex ρ hn).pairMass (Nat.sub_pos_of_lt hn) u v

private theorem linkMass_pos (u : facesOfCard (Lk K ρ.val) 1) : 0 < X.linkMass hn ρ u :=
  (X.linkComplex ρ hn).faceLaw_toReal_pos _ u

private theorem link_operator (u v : facesOfCard (Lk K ρ.val) 1) :
    (X.link ρ hn).operator u v = X.linkPairMass hn ρ u v / (2 * X.linkMass hn ρ u) := by
  let G := (X.link ρ hn).graph
  have hG (w : facesOfCard (Lk K ρ.val) 1) :
      G u w ≠ ⊤ ∧ (G u w).toReal = X.linkPairMass hn ρ u w := by
    change (if he : u.val ∪ w.val ∈ facesOfCard (Lk K ρ.val) 2 then
        (X.linkComplex ρ hn).faceLaw _ ⟨_, he⟩ else 0) ≠ ⊤ ∧
      (if he : u.val ∪ w.val ∈ facesOfCard (Lk K ρ.val) 2 then
        (X.linkComplex ρ hn).faceLaw _ ⟨_, he⟩ else 0).toReal = _
    unfold linkPairMass pairMass
    split
    · exact ⟨PMF.apply_ne_top _ _, rfl⟩
    · exact ⟨ENNReal.zero_ne_top, rfl⟩
  have hsum := (X.linkComplex ρ hn).sum_pairMass (Nat.sub_pos_of_lt hn) u
  rw [Nat.cast_one, one_mul, one_add_one_eq_two] at hsum
  change (G u v * (∑' w, G u w)⁻¹).toReal = _
  rw [tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sum fun w _ => (hG w).1, div_eq_mul_inv]
  simp only [(hG _).2, hsum]

private theorem two_mul_linkPairing (f g : facesOfCard (Lk K ρ.val) 1 → ℝ) :
    2 * X.linkPairing hn ρ (X.linkWalk hn ρ f) g =
      ∑ u, ∑ v, X.linkPairMass hn ρ u v * g u * f v := by
  rw [linkPairing, pairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hπ := X.linkMass_pos hn ρ u
  rw [linkWalk, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [X.link_operator hn ρ u v]
  field_simp

private theorem linkWalk_selfAdjoint (f g : facesOfCard (Lk K ρ.val) 1 → ℝ) :
    X.linkPairing hn ρ (X.linkWalk hn ρ f) g = X.linkPairing hn ρ f (X.linkWalk hn ρ g) := by
  have h := X.two_mul_linkPairing hn ρ f g
  have h' := X.two_mul_linkPairing hn ρ g f
  rw [Finset.sum_comm] at h'
  rw [linkPairing, linkPairing, pairing_comm f]
  have he : ∑ u, ∑ v, X.linkPairMass hn ρ u v * g u * f v =
      ∑ v, ∑ u, X.linkPairMass hn ρ u v * f u * g v :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [linkPairMass, (X.linkComplex ρ hn).pairMass_comm]
      ring
  linarith

private theorem linkWalk_one : X.linkWalk hn ρ 1 = 1 := by
  ext u
  have hsum := (X.linkComplex ρ hn).sum_pairMass (Nat.sub_pos_of_lt hn) u
  rw [Nat.cast_one, one_mul, one_add_one_eq_two] at hsum
  simp only [linkWalk, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
    X.link_operator hn ρ u, ← Finset.sum_div, hsum]
  exact div_self (mul_pos two_pos (X.linkMass_pos hn ρ u)).ne'

private theorem linkWalk_le (f : facesOfCard (Lk K ρ.val) 1 → ℝ) :
    X.linkPairing hn ρ (X.linkWalk hn ρ f) f ≤ X.linkPairing hn ρ f f := by
  have h := (X.linkComplex ρ hn).sum_pairMass_mul_le (Nat.sub_pos_of_lt hn) f
  rw [← X.two_mul_linkPairing hn ρ f f, Nat.cast_one] at h
  linarith

include X hn in
private theorem link_nonempty : Nonempty (facesOfCard (Lk K ρ.val) 1) :=
  ((X.linkComplex ρ hn).faceLaw
    (Nat.succ_le_succ (Nat.zero_le _))).support_nonempty.nonempty

private theorem maxLinkSecondEigenvalue_le_one : X.maxLinkSecondEigenvalue hn ≤ 1 := by
  refine Real.iSup_le (fun ρ => ?_) zero_le_one
  have := X.link_nonempty hn ρ
  refine (weighted_secondEigenvalue (X.linkMass_pos hn ρ)
    (X.linkWalk_selfAdjoint hn ρ)).1 1 zero_le_one fun f _ => ?_
  rw [one_mul]
  exact X.linkWalk_le hn ρ f

-- Split a function on the vertices of the link into its mean and a mean-zero part.
private theorem linkWalk_le_max (g : facesOfCard (Lk K ρ.val) 1 → ℝ) :
    X.linkPairing hn ρ (X.linkWalk hn ρ g) g ≤
      X.maxLinkSecondEigenvalue hn * X.linkPairing hn ρ g g +
        (1 - X.maxLinkSecondEigenvalue hn) * X.linkPairing hn ρ g 1 ^ 2 := by
  have := X.link_nonempty hn ρ
  have hγ : secondEigenvalue (X.linkWalk hn ρ) ≤ X.maxLinkSecondEigenvalue hn :=
    le_ciSup (f := fun ρ => secondEigenvalue (X.linkWalk hn ρ)) (Set.finite_range _).bddAbove ρ
  set c := X.linkPairing hn ρ g 1 with hc
  have hone : X.linkPairing hn ρ 1 1 = 1 := by
    simpa [linkPairing, pairing] using (X.linkComplex ρ hn).sum_faceLaw_toReal
      (Nat.succ_le_succ (Nat.zero_le _))
  have expand (a b : facesOfCard (Lk K ρ.val) 1 → ℝ) :
      X.linkPairing hn ρ (a - c • 1) (b - c • 1) = X.linkPairing hn ρ a b -
        c * X.linkPairing hn ρ a 1 - c * X.linkPairing hn ρ b 1 + c ^ 2 := by
    rw [← mul_one (c ^ 2), ← hone]
    simp only [linkPairing, pairing, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hmean : X.linkPairing hn ρ (g - c • 1) 1 = 0 := by
    have : X.linkPairing hn ρ (g - c • 1) 1 = c - c * X.linkPairing hn ρ 1 1 := by
      simp only [hc, linkPairing, pairing, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hone, mul_one, sub_self]
  have hs : X.linkPairing hn ρ (X.linkWalk hn ρ (g - c • 1)) (g - c • 1) ≤
      secondEigenvalue (X.linkWalk hn ρ) * X.linkPairing hn ρ (g - c • 1) (g - c • 1) :=
    (weighted_secondEigenvalue (X.linkMass_pos hn ρ) (X.linkWalk_selfAdjoint hn ρ)).2
      (X.linkWalk_one hn ρ) (X.linkWalk_le hn ρ) _ hmean
  have hM : X.linkPairing hn ρ (X.linkWalk hn ρ g) 1 = c := by
    rw [X.linkWalk_selfAdjoint hn ρ, X.linkWalk_one hn ρ]
  replace hs := hs.trans (mul_le_mul_of_nonneg_right hγ
    (pairing_self_nonneg (X.linkMass_pos hn ρ) _))
  rw [map_sub, map_smul, X.linkWalk_one hn ρ, expand, expand, hM, ← hc] at hs
  linarith

private theorem pairMass_join (u v : facesOfCard (Lk K ρ.val) 1) :
    X.pairMass hn (join ρ rfl u) (join ρ rfl v) = ((n + 2 : ℝ) * (n + 1) / 2) *
      (X.faceLaw (Nat.le_succ_of_le hn.le) ρ).toReal * X.linkPairMass hn ρ u v := by
  have hρ := X.faceLaw_toReal_pos (Nat.le_succ_of_le hn.le) ρ
  have hch : ((n + 2).choose n : ℝ) = (n + 2 : ℝ) * (n + 1) / 2 := by
    rw [Nat.choose_symm_add, Nat.cast_choose_two]
    push_cast
    ring
  have hj : (join ρ rfl u).val ∪ (join ρ rfl v).val = (u.val ∪ v.val) ∪ ρ.val :=
    (Finset.union_union_distrib_right _ _ _).symm
  by_cases h : u.val ∪ v.val ∈ facesOfCard (Lk K ρ.val) 2
  · have h' : (join ρ rfl u).val ∪ (join ρ rfl v).val = (join ρ rfl ⟨_, h⟩).val := hj
    have hl := X.link_faceLaw hn ρ (Nat.succ_le_succ (Nat.sub_pos_of_lt hn))
      (rfl : n + 2 = n + 2) (Nat.succ_le_succ hn) ⟨_, h⟩
    rw [hch] at hl
    rw [pairMass, dite_eq_left (h' ▸ (join ρ rfl ⟨_, h⟩).property), linkPairMass, pairMass,
      dite_eq_left h, hl]
    simp only [h']
    field_simp
  · have h' : (join ρ rfl u).val ∪ (join ρ rfl v).val ∉ facesOfCard K (n + 1 + 1) := by
      rw [hj]
      intro h'
      obtain ⟨hK, hc⟩ := Finset.mem_filter.mp h'
      have hd := Finset.disjoint_union_left.mpr ⟨disjoint_link ρ u, disjoint_link ρ v⟩
      rw [Finset.card_union_of_disjoint hd, (Finset.mem_filter.mp ρ.property).2] at hc
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨X.simplicial _ hK _ Finset.subset_union_left, hd, hK⟩, by omega⟩)
    rw [pairMass, dite_eq_right h', linkPairMass, pairMass, dite_eq_right h, mul_zero]

end Links

section LocalToGlobal

variable (hn : n < d)

-- Two distinct faces with a common coface meet in exactly one face of the previous rank, so the
-- pair masses are distributed among the links of the faces of that rank.
private theorem sum_pairMass_eq_sum_link (f : facesOfCard K (n + 1) → ℝ) :
    ∑ τ, ∑ τ', X.pairMass hn τ τ' * f τ * f τ' = (n + 2 : ℝ) * (n + 1) *
      ∑ ρ : facesOfCard K n, (X.faceLaw (Nat.le_succ_of_le hn.le) ρ).toReal *
        X.linkPairing hn ρ (X.linkWalk hn ρ fun u => f (join ρ rfl u))
          fun u => f (join ρ rfl u) := by
  have hcount (τ τ' : facesOfCard K (n + 1)) (h : X.pairMass hn τ τ' ≠ 0) :
      (Finset.univ.filter fun ρ : facesOfCard K n => ρ.val ⊆ τ.val ∧ ρ.val ⊆ τ'.val).card = 1 := by
    have hu : τ.val ∪ τ'.val ∈ facesOfCard K (n + 1 + 1) := by
      by_contra hu
      exact h (dite_eq_right hu)
    have hτ := Finset.mem_filter.mp τ.property
    have hc := Finset.card_union_add_card_inter τ.val τ'.val
    rw [(Finset.mem_filter.mp hu).2, hτ.2, (Finset.mem_filter.mp τ'.property).2] at hc
    have hi : (τ.val ∩ τ'.val).card = n := by omega
    refine Finset.card_eq_one.mpr ⟨⟨τ.val ∩ τ'.val, Finset.mem_filter.mpr
      ⟨X.simplicial _ hτ.1 _ Finset.inter_subset_left, hi⟩⟩, ?_⟩
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Subtype.ext_iff, ← Finset.subset_inter_iff]
    exact ⟨fun h => Finset.eq_of_subset_of_card_le h
      (hi.le.trans (Finset.mem_filter.mp ρ.property).2.ge), fun h => h.subset⟩
  have hρ (ρ : facesOfCard K n) : (n + 2 : ℝ) * (n + 1) *
      ((X.faceLaw (Nat.le_succ_of_le hn.le) ρ).toReal * X.linkPairing hn ρ
        (X.linkWalk hn ρ fun u => f (join ρ rfl u)) fun u => f (join ρ rfl u)) =
      ∑ τ, ∑ τ', if ρ.val ⊆ τ.val ∧ ρ.val ⊆ τ'.val then
        X.pairMass hn τ τ' * f τ * f τ' else 0 := by
    calc
      _ = (n + 2 : ℝ) * (n + 1) / 2 * (X.faceLaw (Nat.le_succ_of_le hn.le) ρ).toReal *
          ∑ u, ∑ v, X.linkPairMass hn ρ u v * f (join ρ rfl u) * f (join ρ rfl v) := by
        rw [← X.two_mul_linkPairing hn ρ (fun u => f (join ρ rfl u)) fun u => f (join ρ rfl u)]
        ring
      _ = ∑ u, ∑ v, X.pairMass hn (join ρ rfl u) (join ρ rfl v) * f (join ρ rfl u) *
            f (join ρ rfl v) := by
        simp only [Finset.mul_sum, X.pairMass_join, mul_assoc]
      _ = ∑ u, ∑ τ' : facesOfCard K (n + 1) with ρ.val ⊆ τ'.val,
            X.pairMass hn (join ρ rfl u) τ' * f (join ρ rfl u) * f τ' :=
        Finset.sum_congr rfl fun u _ => X.sum_join ρ rfl fun τ' =>
          X.pairMass hn (join ρ rfl u) τ' * f (join ρ rfl u) * f τ'
      _ = _ := by
        rw [X.sum_join ρ (rfl : n + 1 = n + 1) fun τ => ∑ τ' : facesOfCard K (n + 1) with
          ρ.val ⊆ τ'.val, X.pairMass hn τ τ' * f τ * f τ', Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτ : ρ.val ⊆ τ.val <;> simp [hτ, Finset.sum_filter]
  rw [Finset.mul_sum, eq_comm]
  simp_rw [hρ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases h : X.pairMass hn τ τ' = 0
  · simp [h]
  · rw [hcount τ τ' h, Nat.cast_one, one_mul]

-- Averaging over the cofaces of `ρ` is averaging over the vertices of its link.
private theorem downOperator_eq_link (f : facesOfCard K (n + 1) → ℝ) (ρ : facesOfCard K n) :
    X.downOperator hn.le f ρ = X.linkPairing hn ρ (fun u => f (join ρ rfl u)) 1 := by
  simp only [downOperator, LinearMap.coe_mk, AddHom.coe_mk, X.cofaceMass hn.le, linkPairing,
    pairing, linkMass, mass, Pi.one_apply, mul_one]
  rw [← X.sum_join ρ rfl fun σ => (X.faceLaw (Nat.succ_le_succ hn.le) σ).toReal * f σ,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [X.link_faceLaw hn ρ (Nat.succ_le_succ (Nat.zero_le _)) rfl (Nat.succ_le_succ hn.le) u,
    Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div]

-- The up step from `(n + 1)`-vertex faces, bounded through the links of the `n`-vertex faces.
private theorem up_le (f : facesOfCard K (n + 1) → ℝ) :
    (n + 2 : ℝ) * pairing (X.mass (Nat.succ_le_succ hn)) (upOperator K (n + 1) f)
        (upOperator K (n + 1) f) ≤
      pairing (X.mass (Nat.succ_le_succ hn.le)) f f + (n + 1) *
        (X.maxLinkSecondEigenvalue hn * pairing (X.mass (Nat.succ_le_succ hn.le)) f f +
          (1 - X.maxLinkSecondEigenvalue hn) * pairing (X.mass (Nat.le_succ_of_le hn.le))
            (X.downOperator hn.le f) (X.downOperator hn.le f)) := by
  have hsq : ∑ ρ : facesOfCard K n, (X.faceLaw (Nat.le_succ_of_le hn.le) ρ).toReal *
      X.linkPairing hn ρ (fun u => f (join ρ rfl u)) (fun u => f (join ρ rfl u)) =
        pairing (X.mass (Nat.succ_le_succ hn.le)) f f := by
    have h := X.adjoint hn.le 1 (f * f)
    rw [X.up_one, pairing_comm 1] at h
    simp only [pairing, Pi.one_apply, mul_one, Pi.mul_apply, X.downOperator_eq_link hn,
      linkPairing] at h
    simpa only [linkPairing, pairing, mul_assoc] using h
  have hsum : ∑ ρ : facesOfCard K n, (X.faceLaw (Nat.le_succ_of_le hn.le) ρ).toReal *
      X.linkPairing hn ρ (X.linkWalk hn ρ fun u => f (join ρ rfl u))
        (fun u => f (join ρ rfl u)) ≤
      X.maxLinkSecondEigenvalue hn * pairing (X.mass (Nat.succ_le_succ hn.le)) f f +
        (1 - X.maxLinkSecondEigenvalue hn) * pairing (X.mass (Nat.le_succ_of_le hn.le))
          (X.downOperator hn.le f) (X.downOperator hn.le f) := by
    rw [← hsq, pairing, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ρ _ => ?_
    refine (mul_le_mul_of_nonneg_left (X.linkWalk_le_max hn ρ fun u => f (join ρ rfl u))
      ENNReal.toReal_nonneg).trans_eq ?_
    rw [X.downOperator_eq_link hn]
    ring
  have h := X.pairing_up (m := n + 1) hn f f
  rw [X.sum_pairMass_eq_sum_link hn, Nat.cast_add, Nat.cast_one] at h
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < n + 2)
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (n + 2) * (n + 1))
  linear_combination h + this

private theorem exists_meanZero (hm : 1 ≤ m) (hmd : m ≤ d) :
    ∃ f : facesOfCard K m → ℝ, 0 < pairing (X.mass (Nat.le_succ_of_le hmd)) f f ∧
      pairing (X.mass (Nat.le_succ_of_le hmd)) f 1 = 0 := by
  obtain ⟨σ, _⟩ := X.topLaw.support_nonempty
  have hc : 1 < (subfaces σ m).card := by
    rw [X.card_subfaces]
    have : (m + 1).choose m ≤ (d + 1).choose m := Nat.choose_le_choose m (Nat.succ_le_succ hmd)
    rw [Nat.choose_succ_self_right] at this
    omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hc
  have ha := X.faceLaw_toReal_pos (Nat.le_succ_of_le hmd) a
  have hb := X.faceLaw_toReal_pos (Nat.le_succ_of_le hmd) b
  set p := (X.faceLaw (Nat.le_succ_of_le hmd) a).toReal
  set q := (X.faceLaw (Nat.le_succ_of_le hmd) b).toReal
  refine ⟨Pi.single a q - Pi.single b p, ?_, ?_⟩
  · refine Finset.sum_pos' (fun x _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
    · rw [mul_assoc]
      exact mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _)
    · simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab, sub_zero]
      positivity
  · simp [pairing, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, p, q, mul_comm]

private theorem down_le : ∀ (k : ℕ) (hk : k ≤ d),
    0 ≤ 1 - (∏ i : Fin k, (1 - X.maxLinkSecondEigenvalue (i.isLt.trans_le hk))) / (k + 1 : ℝ) ∧
    ∀ f : facesOfCard K (k + 1) → ℝ, pairing (X.mass (Nat.succ_le_succ hk)) f 1 = 0 →
      pairing (X.mass (Nat.le_succ_of_le hk)) (X.downOperator hk f) (X.downOperator hk f) ≤
        (1 - (∏ i : Fin k, (1 - X.maxLinkSecondEigenvalue (i.isLt.trans_le hk))) / (k + 1 : ℝ)) *
          pairing (X.mass (Nat.succ_le_succ hk)) f f := by
  intro k
  induction k with
  | zero =>
    -- The empty face is the only one below, and there the down step takes the mean.
    intro hk
    refine ⟨by simp, fun f hf => ?_⟩
    have h := X.adjoint hk 1 f
    rw [X.up_one, pairing_comm 1, hf] at h
    have hd : X.downOperator hk f = 0 := by
      ext τ
      have hall (τ' : facesOfCard K 0) : τ' = τ := Subtype.ext
        ((Finset.card_eq_zero.mp (Finset.mem_filter.mp τ'.property).2).trans
          (Finset.card_eq_zero.mp (Finset.mem_filter.mp τ.property).2).symm)
      rw [pairing, Finset.sum_eq_single_of_mem τ (Finset.mem_univ _)
        fun τ' _ hne => absurd (hall τ') hne, Pi.one_apply, mul_one] at h
      exact (mul_eq_zero.mp h).resolve_left (X.faceLaw_toReal_pos _ τ).ne'
    simp [hd, pairing]
  | succ k ih =>
    intro hk
    obtain ⟨-, ih⟩ := ih (Nat.le_of_succ_le hk)
    have hγ₁ := X.maxLinkSecondEigenvalue_le_one hk
    rw [Fin.prod_univ_castSucc]
    set P := ∏ i : Fin k, (1 - X.maxLinkSecondEigenvalue
      (i.isLt.trans_le (Nat.le_of_succ_le hk)))
    set γ := X.maxLinkSecondEigenvalue hk
    change 0 ≤ 1 - P * (1 - γ) / _ ∧ ∀ f, _ → _ ≤ (1 - P * (1 - γ) / _) * _
    set c := 1 - P * (1 - γ) / ((k + 1 : ℕ) + 1 : ℝ) with hc
    have hp : (0 : ℝ) < k + 2 := by positivity
    have hup (g : facesOfCard K (k + 1) → ℝ)
        (hg : pairing (X.mass (Nat.le_succ_of_le hk)) g 1 = 0) :
        pairing (X.mass (Nat.succ_le_succ hk)) (upOperator K (k + 1) g) (upOperator K (k + 1) g) ≤
          c * pairing (X.mass (Nat.le_succ_of_le hk)) g g := by
      have h := X.up_le hk g
      have h' := mul_le_mul_of_nonneg_left (ih g hg)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ k + 1) (sub_nonneg.mpr hγ₁))
      have hc' : (k + 2 : ℝ) * c = 1 + (k + 1) * (γ + (1 - γ) * (1 - P / (k + 1))) := by
        rw [hc]
        push_cast
        field_simp
        ring
      refine le_of_mul_le_mul_left ?_ hp
      rw [← mul_assoc, hc']
      linear_combination h + h'
    have hc₀ : 0 ≤ c := by
      obtain ⟨g, hg, hg₀⟩ := X.exists_meanZero (Nat.succ_pos k) hk
      exact nonneg_of_mul_nonneg_left ((pairing_self_nonneg (X.mass_pos _) _).trans (hup g hg₀)) hg
    refine ⟨hc₀, fun f hf => ?_⟩
    -- The bound passes from the up step to its adjoint by the Cauchy–Schwarz inequality.
    set g := X.downOperator hk f
    have hg : pairing (X.mass (Nat.le_succ_of_le hk)) g 1 = 0 := by
      rw [X.adjoint hk, X.up_one, pairing_comm, hf]
    have hgg : pairing (X.mass (Nat.le_succ_of_le hk)) g g =
        pairing (X.mass (Nat.succ_le_succ hk)) (upOperator K (k + 1) g) f := X.adjoint hk g f
    have hq (t : ℝ) : 0 ≤ pairing (X.mass (Nat.succ_le_succ hk)) f f * (t * t) +
        (-2 * pairing (X.mass (Nat.le_succ_of_le hk)) g g) * t +
          c * pairing (X.mass (Nat.le_succ_of_le hk)) g g := by
      have he : pairing (X.mass (Nat.succ_le_succ hk)) (t • f - upOperator K (k + 1) g)
          (t • f - upOperator K (k + 1) g) =
          pairing (X.mass (Nat.succ_le_succ hk)) f f * (t * t) +
            (-2 * pairing (X.mass (Nat.le_succ_of_le hk)) g g) * t +
              pairing (X.mass (Nat.succ_le_succ hk)) (upOperator K (k + 1) g)
                (upOperator K (k + 1) g) := by
        rw [hgg]
        simp only [pairing, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linarith [hup g hg, pairing_self_nonneg (X.mass_pos (Nat.succ_le_succ hk))
        (t • f - upOperator K (k + 1) g)]
    have hdisc := discrim_le_zero hq
    rw [discrim] at hdisc
    by_contra! hlt
    have hpos := (mul_nonneg hc₀
      (pairing_self_nonneg (X.mass_pos (Nat.succ_le_succ hk)) f)).trans_lt hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hpos]

/-- **Alev–Lau local-to-global bound for the down-up walk.** Let $X$ be a pure weighted complex of
dimension $d$: a finite family of finite sets of natural numbers, closed under subsets, in which
every face lies in a face with $d + 1$ vertices, with a probability law $\Pi_d$ giving each face
with $d + 1$ vertices positive mass. For $-1 \le j \le d - 2$ let $\gamma_j$ be the largest value
of $\lambda_2(M_\tau)$ over the faces $\tau$ of dimension $j$, where $M_\tau$ is the random-walk
operator of the link of $\tau$. For $0 \le k \le d$ let $N_k^\vee$ be the down-up walk on the
$k$-faces: delete a uniformly random vertex, then draw a $k$-face from the induced law $\Pi_k$
conditional on containing the remaining face. Then

$$1 - \lambda_2(N_k^\vee) \ge \frac{1}{k+1} \prod_{j=-1}^{k-2} (1 - \gamma_j).$$

In particular, if $\gamma \le 1$ is a real number with $\lambda_2(M_\tau) \le \gamma$ for every
face $\tau$ of dimension $-1 \le j \le d - 2$, which holds when $0 \le \gamma < 1$ and $X$ is a
one-sided $\gamma$-local spectral expander, then
$1 - \lambda_2(N_k^\vee) \ge (1 - \gamma)^k / (k + 1)$.

Here $\lambda_2$ is the second largest eigenvalue, counted with multiplicity. At $k = 0$ the
product is empty and the bound reads $1 - \lambda_2(N_0^\vee) \ge 1$. If $X$ has a single $k$-face,
the walk on it has no second eigenvalue; $\lambda_2(N_k^\vee)$ is then $0$ by convention, and both
bounds still hold.

The first bound is the source's theorem; the second is derived from it here.

Source: [V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and
applications* (arXiv:2001.02827v3, Theorem 1.5, p. 3; definitions in §§2.2–2.4,
pp. 10–13)][alev2020higherorder]. -/
theorem downUpWalk_spectralGap_ge (hk : k ≤ d) :
    (∏ i : Fin k, (1 - X.maxLinkSecondEigenvalue (i.isLt.trans_le hk))) / (k + 1 : ℝ) ≤
        1 - secondEigenvalue (X.downUpWalk hk) ∧
      ∀ γ : ℝ, γ ≤ 1 → (∀ (n : ℕ) (hn : n < d) (τ : facesOfCard K n),
        secondEigenvalue (Matrix.toLin' (X.link τ hn).operator) ≤ γ) →
          (1 - γ) ^ k / (k + 1 : ℝ) ≤ 1 - secondEigenvalue (X.downUpWalk hk) := by
  have main : (∏ i : Fin k, (1 - X.maxLinkSecondEigenvalue (i.isLt.trans_le hk))) /
      (k + 1 : ℝ) ≤ 1 - secondEigenvalue (X.downUpWalk hk) := by
    obtain ⟨h₀, h⟩ := X.down_le k hk
    have : Nonempty (facesOfCard K (k + 1)) :=
      (X.faceLaw (Nat.succ_le_succ hk)).support_nonempty.nonempty
    have hadj (f g : facesOfCard K (k + 1) → ℝ) :
        pairing (X.mass (Nat.succ_le_succ hk)) (X.downUpWalk hk f) g =
          pairing (X.mass (Nat.le_succ_of_le hk)) (X.downOperator hk f) (X.downOperator hk g) := by
      rw [pairing_comm _ (X.downOperator hk g), X.adjoint hk]
      rfl
    refine le_sub_comm.mp ((weighted_secondEigenvalue
      (X.faceLaw_toReal_pos (Nat.succ_le_succ hk)) fun f g => ?_).1 _ h₀ fun f hf => ?_)
    · change pairing _ (X.downUpWalk hk f) g = pairing _ f (X.downUpWalk hk g)
      rw [hadj, pairing_comm f, hadj, pairing_comm]
    · exact (hadj f f).trans_le (h f hf)
  refine ⟨main, fun γ hγ h => le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) main⟩
  calc
    (1 - γ) ^ k = ∏ _i : Fin k, (1 - γ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hγ) fun i _ => by
      have : Nonempty (facesOfCard K i) :=
        (X.faceLaw (Nat.le_succ_of_le (i.isLt.trans_le hk).le)).support_nonempty.nonempty
      exact sub_le_sub_left (ciSup_le (h i (i.isLt.trans_le hk))) 1

end LocalToGlobal

end PureWeightedComplex

end MathlibExt.Combinatorics
