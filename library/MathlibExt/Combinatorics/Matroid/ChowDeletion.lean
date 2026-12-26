/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.MinorFlats
public import MathlibExt.Combinatorics.Matroid.DegreeMap
import Mathlib.Tactic.LinearCombination

/-!
# The deletion pullback of matroid Chow rings

For a matroid `M` and an element `i`, the pullback `θ_i : A*(M ＼ {i}) → A*(M)` sends `x_F` to
`x_F + x_{F ∪ i}`, where a variable is read as zero when its label is not a nonempty proper flat
of `M`. We follow T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small
decomposition of the Chow ring of a matroid*, Adv. Math. 409 (2022), arXiv:2002.03341 (cited as
BHMPW below), Section 3, where this ring is the Chow ring written with an underline.

## Main declarations

* `xOf M S`: the class `x_S`, read as zero unless `S` is a nonempty proper flat of `M`.
* `deletionPullback M i`: the algebra map `θ_i`, with `deletionPullback_x` and the grading
  `deletionPullback_mem_gradedPiece`.
* `deletionPullback_ellClass`, `deletionPullback_alphaClass`: images of `ℓ(c)` and of `α`.
* `deg_deletionPullback_of_not_isColoop`, `deg_mul_deletionPullback_of_isColoop`: compatibility
  with the degree maps (BHMPW, Lemma 3.3 (2) and (4)), proved through the uniqueness of degree
  maps.
* `xOf_ground_diff_mul_xOf_insert`, `xOf_ground_diff_mul_self`,
  `xOf_insert_mul_xOf_insert_of_ssubset`, `xOf_insert_mul_xOf_insert_of_not_subset`: products
  used by the semi-small decomposition.
* `deletionFlats`, `x_mem_degreeOneSpan`: the set `S_i` and the spanning of degree one.
* `gradedPiece_succ_eq_map_mul`: `A^{k+1}(M) = θ_i(A¹(M ＼ {i})) · A^k(M)` for `k ≥ 1`.
-/

@[expose] public section

open Set MvPolynomial
open scoped _root_.Matroid

namespace MathlibExt.Combinatorics.Matroid.Chow

variable {α : Type*} (M : _root_.Matroid α) (i : α)

open Classical in
/-- **The class $x_S$ of an arbitrary set.** For a matroid $M$ and a set $S$, `xOf M S` is the
generator $x_S$ of the Chow ring of
`M` when `S` is a nonempty proper flat of `M`, and $0$ otherwise. -/
noncomputable def xOf (S : Set α) : ChowRing M :=
  if h : M.IsFlat S ∧ S.Nonempty ∧ S ≠ M.E then x M ⟨S, h⟩ else 0

variable {M}

/-- For a matroid $M$, on a nonempty proper flat `F` of `M`, `xOf` is the generator $x_F$
(`x M F`) of the Chow ring
of `M`. -/
theorem xOf_val (F : ProperFlat M) : xOf M F.1 = x M F := by
  simp [xOf, F.2]

/-- `xOf M S` vanishes when `S` is not a nonempty proper flat of `M`. -/
theorem xOf_eq_zero {S : Set α} (h : ¬ (M.IsFlat S ∧ S.Nonempty ∧ S ≠ M.E)) : xOf M S = 0 := by
  simp only [xOf, h, dite_false]

/-- If `xOf M S ≠ 0`, then `S` is a nonempty proper flat of `M`. -/
theorem isProper_of_xOf_ne_zero {S : Set α} (h : xOf M S ≠ 0) :
    M.IsFlat S ∧ S.Nonempty ∧ S ≠ M.E := by
  by_contra h'
  exact h (xOf_eq_zero h')

/-- `xOf M S` vanishes when `S` is not a flat of `M`. -/
theorem xOf_eq_zero_of_not_isFlat {S : Set α} (h : ¬ M.IsFlat S) : xOf M S = 0 :=
  xOf_eq_zero fun h' => h h'.1

/-- `xOf M ∅ = 0`. -/
@[simp] theorem xOf_empty : xOf M ∅ = 0 := xOf_eq_zero fun h => Set.not_nonempty_empty h.2.1

/-- `xOf M M.E = 0`. -/
@[simp] theorem xOf_ground : xOf M M.E = 0 := xOf_eq_zero fun h => h.2.2 rfl

/-- If `xOf M S ≠ 0`, then `S ⊆ M.E`. -/
theorem subset_ground_of_xOf_ne_zero {S : Set α} (h : xOf M S ≠ 0) : S ⊆ M.E := by
  by_contra h'
  exact h (xOf_eq_zero fun h'' => h' h''.1.subset_ground)

/-- For a matroid $M$ and a set $S$, `xOf M S` lies in the degree-one piece `gradedPiece M 1` of
the Chow ring of `M`. -/
theorem xOf_mem_gradedPiece_one (S : Set α) : xOf M S ∈ gradedPiece M 1 := by
  unfold xOf
  split_ifs
  · exact x_mem_gradedPiece_one M _
  · exact Submodule.zero_mem _

/-- For a matroid $M$, the product of the classes `xOf M S` and `xOf M T` of two incomparable sets
`S` and `T` vanishes. -/
theorem xOf_mul_xOf_eq_zero {S T : Set α} (h₁ : ¬ S ⊆ T) (h₂ : ¬ T ⊆ S) :
    xOf M S * xOf M T = 0 := by
  unfold xOf
  split_ifs with hS hT
  · exact x_mul_x_eq_zero_of_incomparable M h₁ h₂
  all_goals simp

/-! ### Sums over sets -/

private theorem finite_support_of [M.Finite] {N : Type*} [Zero N] (f : Set α → N)
    (h : ∀ S, f S ≠ 0 → S ⊆ M.E) : (Function.support f).Finite :=
  M.ground_finite.finite_subsets.subset fun S hS => h S hS

private theorem mk_smul_X (N : _root_.Matroid α) (c : ℝ) (F : ProperFlat N) :
    Ideal.Quotient.mk (chowIdeal N) (c • X F) = c • x N F := by
  rw [← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul]
  rfl

/-- For a finite matroid $M$ and `c : Set α → ℝ`, the class $\ell_M(c)$ (`ellClass M c`) as a sum
$\sum_S c(S)\,x_S$ over all sets $S$, where $x_S$ is `xOf M S` (zero unless $S$ is a nonempty proper
flat of $M$). -/
private theorem ellClass_eq_finsum [M.Finite] (c : Set α → ℝ) :
    ellClass M c = ∑ᶠ S : Set α, c S • xOf M S := by
  classical
  unfold ellClass
  rw [map_finsum _ (Set.toFinite _)]
  simp only [mk_smul_X, ← xOf_val]
  rw [finsum_subtype_eq_finsum_cond (f := fun S => c S • xOf M S)]
  refine finsum_congr fun S => ?_
  rw [finsum_eq_if]
  split_ifs with h
  · rfl
  · rw [xOf_eq_zero h, smul_zero]

open Classical in
/-- Splitting a sum over all sets according to whether `i` belongs to the set, for a finite matroid
$M$ and a function `h` on sets, with values in an additive commutative monoid, that vanishes off the
subsets of `M.E`. -/
private theorem finsum_split [M.Finite] {N : Type*} [AddCommMonoid N] (h : Set α → N)
    (hh : ∀ S, h S ≠ 0 → S ⊆ M.E) :
    ∑ᶠ S, h S = ∑ᶠ T, if i ∉ T then h T + h (insert i T) else 0 := by
  classical
  have hfin := finite_support_of h hh
  have hfin' : (Function.support fun T => h (insert i T)).Finite :=
    finite_support_of _ fun T hT => (subset_insert i T).trans (hh _ hT)
  have e : ∀ T, (if i ∉ T then h T + h (insert i T) else 0) =
      Set.indicator {T | i ∉ T} (fun T => h T + h (insert i T)) T := fun T => by
    simp [Set.indicator_apply]
  rw [finsum_congr e, ← finsum_mem_def,
    finsum_mem_add_distrib' (hfin.subset inter_subset_right) (hfin'.subset inter_subset_right)]
  have hU : (Set.univ : Set (Set α)) = {T | i ∉ T} ∪ {T | i ∈ T} := by
    ext T
    simp [em']
  rw [← finsum_mem_univ, hU,
    finsum_mem_union' (Set.disjoint_left.2 fun T (h1 : i ∉ T) (h2 : i ∈ T) => h1 h2)
    (hfin.subset inter_subset_right) (hfin.subset inter_subset_right)]
  congr 1
  symm
  refine finsum_mem_eq_of_bijOn (insert i) ⟨fun T _ => mem_insert i T, ?_, ?_⟩ fun T _ => rfl
  · intro T₁ h₁ T₂ h₂ he
    rw [← insert_sdiff_self_of_notMem (show i ∉ T₁ from h₁),
      ← insert_sdiff_self_of_notMem (show i ∉ T₂ from h₂), he]
  · intro S hS
    refine ⟨S \ {i}, by simp, ?_⟩
    rw [insert_sdiff_singleton, insert_eq_of_mem (show i ∈ S from hS)]

/-! ### The pullback on polynomials -/

variable (M) in
/-- **The deletion pullback on polynomials.** For a matroid $M$ and any element $i$, the algebra map
from the polynomial ring of `M ＼ {i}` to the Chow ring of `M` sending the variable `X F` of each
nonempty proper flat $F$ of $M \setminus \{i\}$ to $x_F + x_{F \cup \{i\}}$, where $x_S$ is
`xOf M S` (each term read as zero when its label is not a nonempty proper flat of `M`). -/
noncomputable def deletionPullbackAux : MvPolynomial (ProperFlat (M ＼ {i})) ℝ →ₐ[ℝ] ChowRing M :=
  aeval fun F => xOf M F.1 + xOf M (insert i F.1)

/-- For a matroid $M$ and any element $i$, the pullback on polynomials `deletionPullbackAux M i`
sends the variable `X F` of a nonempty proper flat $F$ of $M \setminus \{i\}$ to
$x_F + x_{F \cup \{i\}}$, where $x_S$ is `xOf M S`. -/
@[simp]
theorem deletionPullbackAux_X (F : ProperFlat (M ＼ {i})) :
    deletionPullbackAux M i (X F) = xOf M F.1 + xOf M (insert i F.1) :=
  aeval_X _ _

/-- A nonempty proper flat of `M ＼ {i}` does not contain `i`. -/
theorem notMem_of_properFlat_deleteElem (F : ProperFlat (M ＼ {i})) : i ∉ F.1 := fun h =>
  ((F.2.1.subset_ground : F.1 ⊆ M.E \ {i}) h).2 rfl

private theorem subset_of_properFlat_deleteElem (F : ProperFlat (M ＼ {i})) : F.1 ⊆ M.E :=
  (F.2.1.subset_ground : F.1 ⊆ M.E \ {i}).trans sdiff_subset

/-- A set not containing `i` that is nonempty, distinct from `M.E \ {i}`, contained in `M.E`, and
such that it or its union with `i` is a flat of `M`, is a nonempty proper flat of `M ＼ {i}`. -/
private theorem isProper_deleteElem {T : Set α} (hiT : i ∉ T) (hTE : T ⊆ M.E)
    (hne : T.Nonempty) (hT : T ≠ M.E \ {i}) (hfl : M.IsFlat T ∨ M.IsFlat (insert i T)) :
    (M ＼ {i}).IsFlat T ∧ T.Nonempty ∧ T ≠ (M ＼ {i}).E :=
  ⟨_root_.Matroid.isFlat_deleteElem_iff.2 ⟨subset_sdiff_singleton hTE hiT, hfl⟩, hne, hT⟩

open Classical in
private theorem finsum_cond_X (N : _root_.Matroid α) (j : α) :
    ∑ᶠ (F : ProperFlat N) (_ : j ∈ F.1), (X F : MvPolynomial (ProperFlat N) ℝ) =
      ∑ᶠ F : ProperFlat N, (if j ∈ F.1 then 1 else 0 : ℝ) • X F := by
  classical
  refine finsum_congr fun F => ?_
  rw [finsum_eq_if]
  split_ifs <;> simp

open Classical in
/-- $\alpha_{N,j} = \ell_N(c)$ for the indicator $c$ of the sets containing `j`, where
$\alpha_{N,j}$ is `alphaClass N j` and $\ell_N(c)$ is `ellClass N c`. -/
private theorem alphaClass_eq_ellClass (N : _root_.Matroid α) (j : α) :
    alphaClass N j = ellClass N (fun S => if j ∈ S then 1 else 0) := by
  classical
  unfold alphaClass ellClass
  rw [finsum_cond_X]

/-- The pullback of a class $\sum_F c_F x_F$ (BHMPW, Section 3): for a finite matroid $M$ with
ground set $E$ and `c : Set α → ℝ`, the pullback on polynomials `deletionPullbackAux M i` sends
$\sum_F c_F x_F$, the sum over the nonempty proper flats $F$ of $M \setminus \{i\}$ with
$c_F = c(F)$ and $x_F$ the variable `X F`, to $\ell_M(S \mapsto c(S \setminus \{i\})) -$
$c(\emptyset)\,x_{\{i\}} - c(E \setminus \{i\})\,x_{E \setminus \{i\}}$. Here
$\ell_M(S \mapsto c(S \setminus \{i\}))$ is `ellClass M (fun S => c (S \ {i}))` and $x_S$ is
`xOf M S`. -/
private theorem deletionPullbackAux_finsum [M.Finite] (c : Set α → ℝ) :
    deletionPullbackAux M i (∑ᶠ F : ProperFlat (M ＼ {i}), c F.1 • X F) =
      ellClass M (fun S => c (S \ {i})) - c ∅ • xOf M {i} -
        c (M.E \ {i}) • xOf M (M.E \ {i}) := by
  classical
  set k : Set α → ChowRing M := fun T => c T • (xOf M T + xOf M (insert i T)) with hk
  set P : Set α → Prop := fun T => (M ＼ {i}).IsFlat T ∧ T.Nonempty ∧ T ≠ (M ＼ {i}).E
  have hL : deletionPullbackAux M i (∑ᶠ F : ProperFlat (M ＼ {i}), c F.1 • X F) =
      ∑ᶠ T, if P T then k T else 0 := by
    rw [map_finsum _ (Set.toFinite _)]
    simp only [map_smul, deletionPullbackAux_X]
    rw [finsum_subtype_eq_finsum_cond (f := k) P]
    exact finsum_congr fun T => finsum_eq_if
  have hkE : ∀ T, k T ≠ 0 → T ⊆ M.E := by
    intro T hT
    by_cases h1 : xOf M T = 0
    · by_cases h2 : xOf M (insert i T) = 0
      · exact absurd (by simp [hk, h1, h2]) hT
      · exact (subset_insert i T).trans (subset_ground_of_xOf_ne_zero h2)
    · exact subset_ground_of_xOf_ne_zero h1
  have hR : ellClass M (fun S => c (S \ {i})) = ∑ᶠ T, if i ∉ T then k T else 0 := by
    rw [ellClass_eq_finsum, finsum_split i _ fun S hS =>
      subset_ground_of_xOf_ne_zero (right_ne_zero_of_smul hS)]
    refine finsum_congr fun T => ?_
    by_cases hiT : i ∉ T
    · rw [ite_eq_left hiT, ite_eq_left hiT]
      simp [hk, sdiff_singleton_eq_self hiT, insert_sdiff_self_of_notMem hiT, smul_add]
    · rw [ite_eq_right hiT, ite_eq_right hiT]
  set g₁ : Set α → ChowRing M := fun T => if P T then k T else 0
  set g₂ : Set α → ChowRing M := fun T => if T = ∅ then c ∅ • xOf M {i} else 0
  set g₃ : Set α → ChowRing M := fun T =>
    if T = M.E \ {i} then c (M.E \ {i}) • xOf M (M.E \ {i}) else 0
  have hpt : ∀ T, (if i ∉ T then k T else 0) = g₁ T + g₂ T + g₃ T := by
    intro T
    by_cases hiT : i ∈ T
    · have h1 : ¬ P T := fun h => ((h.1.subset_ground : T ⊆ M.E \ {i}) hiT).2 rfl
      have h2 : T ≠ ∅ := Set.nonempty_iff_ne_empty.1 ⟨i, hiT⟩
      have h3 : T ≠ M.E \ {i} := fun h => (h ▸ hiT : i ∈ M.E \ {i}).2 rfl
      simp only [g₁, g₂, g₃, ite_eq_right (not_not.2 hiT), ite_eq_right h1, ite_eq_right h2,
        ite_eq_right h3, add_zero]
    · rw [ite_eq_left hiT]
      by_cases hP : P T
      · simp only [g₁, g₂, g₃, ite_eq_left hP, ite_eq_right hP.2.1.ne_empty, add_zero]
        rw [ite_eq_right (show ¬ T = M.E \ {i} from hP.2.2), add_zero]
      · simp only [g₁, ite_eq_right hP, zero_add]
        by_cases h2 : T = ∅
        · subst h2
          by_cases h3 : (∅ : Set α) = M.E \ {i}
          · simp only [g₂, g₃, ite_eq_left rfl, ← h3, xOf_empty, smul_zero, add_zero, hk,
              zero_add, insert_empty_eq]
          · simp only [g₂, g₃, ite_eq_left rfl, ite_eq_right h3, xOf_empty, add_zero, hk, zero_add,
              insert_empty_eq]
        · by_cases h3 : T = M.E \ {i}
          · subst h3
            have hz : xOf M (insert i (M.E \ {i})) = 0 := by
              by_cases hi : i ∈ M.E
              · rw [insert_sdiff_singleton, insert_eq_of_mem hi, xOf_ground]
              · exact xOf_eq_zero fun h => hi (h.1.subset_ground (mem_insert _ _))
            simp only [g₂, g₃, ite_eq_right h2, ite_eq_left rfl, hk, hz, add_zero, zero_add]
          · have hne : T.Nonempty := Set.nonempty_iff_ne_empty.2 h2
            have hz1 : xOf M T = 0 := by
              by_contra h
              have h' := isProper_of_xOf_ne_zero h
              exact hP (isProper_deleteElem i hiT h'.1.subset_ground hne h3 (Or.inl h'.1))
            have hz2 : xOf M (insert i T) = 0 := by
              by_contra h
              have h' := isProper_of_xOf_ne_zero h
              exact hP (isProper_deleteElem i hiT
                ((subset_insert i T).trans h'.1.subset_ground) hne h3 (Or.inr h'.1))
            simp only [g₂, g₃, ite_eq_right h2, ite_eq_right h3, hk, hz1, hz2, add_zero, smul_zero]
  have f₁ : (Function.support g₁).Finite := finite_support_of (M := M) g₁ fun T hT => by
    by_cases hP : P T
    · exact hkE T (by simpa [g₁, hP] using hT)
    · exact absurd (by simp [g₁, hP]) hT
  have f₂ : (Function.support g₂).Finite := finite_support_of (M := M) g₂ fun T hT => by
    by_cases h : T = ∅
    · rw [h]; exact empty_subset _
    · exact absurd (by simp [g₂, h]) hT
  have f₃ : (Function.support g₃).Finite := finite_support_of (M := M) g₃ fun T hT => by
    by_cases h : T = M.E \ {i}
    · rw [h]; exact sdiff_subset
    · exact absurd (by simp [g₃, h]) hT
  have f₁₂ : (Function.support fun T => g₁ T + g₂ T).Finite := by
    refine (f₁.union f₂).subset fun T hT => ?_
    simp only [Function.mem_support, Set.mem_union] at hT ⊢
    by_contra h
    simp only [not_or, not_not] at h
    exact hT (by rw [h.1, h.2, add_zero])
  rw [hL, hR, finsum_congr hpt, finsum_add_distrib f₁₂ f₃,
    finsum_add_distrib f₁ f₂, finsum_eq_single g₂ ∅ fun T hT => ite_eq_right hT,
    finsum_eq_single g₃ (M.E \ {i}) fun T hT => ite_eq_right hT]
  simp only [g₂, g₃, ite_eq_left rfl]
  abel

private theorem deletionPullbackAux_alpha [M.Finite] {j : α} (hj : j ∈ M.E \ {i}) :
    deletionPullbackAux M i (∑ᶠ (F : ProperFlat (M ＼ {i})) (_ : j ∈ F.1), X F) =
      alphaClass M j - xOf M (M.E \ {i}) := by
  classical
  have h := deletionPullbackAux_finsum (M := M) i (fun S => if j ∈ S then (1 : ℝ) else 0)
  beta_reduce at h
  rw [finsum_cond_X, h, alphaClass_eq_ellClass]
  have hji : j ≠ i := fun h => hj.2 h
  simp only [mem_empty_iff_false, hj, ↓reduceIte, zero_smul, sub_zero, one_smul]
  congr 2
  funext S
  by_cases hS : j ∈ S <;> simp [hS, hji]

/-- For a finite matroid $M$ and any element $i$, the pullback on polynomials
`deletionPullbackAux M i` kills the Chow ideal of `M ＼ {i}`. -/
theorem chowIdeal_deleteElem_le_ker [M.Finite] :
    chowIdeal (M ＼ {i}) ≤ RingHom.ker (deletionPullbackAux M i).toRingHom := by
  refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro p ⟨F, G, hFG, hGF, rfl⟩
    have hF := notMem_of_properFlat_deleteElem i F
    have hG := notMem_of_properFlat_deleteElem i G
    have key : ∀ A B : Set α, A \ {i} = F.1 → B \ {i} = G.1 → xOf M A * xOf M B = 0 := by
      intro A B hA hB
      refine xOf_mul_xOf_eq_zero (fun h => hFG ?_) (fun h => hGF ?_)
      · rw [← hA, ← hB]; exact sdiff_subset_sdiff_left h
      · rw [← hA, ← hB]; exact sdiff_subset_sdiff_left h
    have e1 : F.1 \ {i} = F.1 := sdiff_singleton_eq_self hF
    have e2 : insert i F.1 \ {i} = F.1 := insert_sdiff_self_of_notMem hF
    have e3 : G.1 \ {i} = G.1 := sdiff_singleton_eq_self hG
    have e4 : insert i G.1 \ {i} = G.1 := insert_sdiff_self_of_notMem hG
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change deletionPullbackAux M i (X F * X G) = 0
    simp only [map_mul, deletionPullbackAux_X, add_mul, mul_add, key _ _ e1 e3, key _ _ e1 e4,
      key _ _ e2 e3, key _ _ e2 e4, add_zero]
  · rintro p ⟨j, hj, k, hk, -, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change deletionPullbackAux M i (_ - _) = 0
    rw [map_sub, sub_eq_zero, deletionPullbackAux_alpha i hj, deletionPullbackAux_alpha i hk,
      alphaClass_eq M hj.1 hk.1]

variable (M) in
/-- **The deletion pullback** $\theta_i$ (`deletionPullback M i`). For a finite matroid $M$ and
any element $i$, the algebra map
$\theta_i \colon A^*(M \setminus \{i\})_{\mathbb{R}} \to A^*(M)_{\mathbb{R}}$ with
$\theta_i(x_F) = x_F + x_{F \cup \{i\}}$ for every nonempty proper flat $F$ of $M \setminus \{i\}$,
where on the left $x_F$ is the generator `x (M ＼ {i}) F` and on the right $x_S$ is `xOf M S`, a
term being read as zero when its label is not a nonempty proper flat of $M$ (`deletionPullback_x`).
Here $A^*(N)_{\mathbb{R}}$ is the Chow ring `ChowRing N` of a matroid $N$.

Source: T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small decomposition of
the Chow ring of a matroid*, Adv. Math. 409 (2022), arXiv:2002.03341, Section 3. -/
noncomputable def deletionPullback [M.Finite] : ChowRing (M ＼ {i}) →ₐ[ℝ] ChowRing M :=
  Ideal.Quotient.liftₐ (chowIdeal (M ＼ {i})) (deletionPullbackAux M i) fun _ ha =>
    chowIdeal_deleteElem_le_ker i ha

/-- For a finite matroid $M$ and any element $i$, the deletion pullback $\theta_i$
(`deletionPullback M i`) sends the class of a polynomial `p` to the image of `p` under the deletion
pullback on polynomials `deletionPullbackAux M i`. -/
theorem deletionPullback_mk [M.Finite] (p : MvPolynomial (ProperFlat (M ＼ {i})) ℝ) :
    deletionPullback M i (Ideal.Quotient.mk _ p) = deletionPullbackAux M i p :=
  rfl

/-- **The value of $\theta_i$ on a generator**: for a finite matroid $M$, any element $i$ and a
nonempty proper flat $F$ of $M \setminus \{i\}$, $\theta_i(x_F) = x_F + x_{F \cup \{i\}}$, where
$\theta_i$ is the deletion pullback `deletionPullback M i` from the Chow ring of $M \setminus \{i\}$
to that of $M$; on the left $x_F$ is the generator `x (M ＼ {i}) F`, and on the right $x_S$ is
`xOf M S`, the generator of the Chow ring of $M$ attached to $S$ when $S$ is a nonempty proper flat
of $M$ and $0$ otherwise.

Source: BHMPW, Section 3. -/
theorem deletionPullback_x [M.Finite] (F : ProperFlat (M ＼ {i})) :
    deletionPullback M i (x (M ＼ {i}) F) = xOf M F.1 + xOf M (insert i F.1) := by
  unfold x
  rw [deletionPullback_mk, deletionPullbackAux_X]

/-- **Pullback of $\ell(c)$ up to boundary terms.** For a finite matroid $M$ with ground set $E$,
any `i` and every function `c : Set α → ℝ`,
$\theta_i(\ell_{M \setminus \{i\}}(c)) = \ell_M(S \mapsto c(S \setminus \{i\})) -$
$c(\emptyset)\,x_{\{i\}} - c(E \setminus \{i\})\,x_{E \setminus \{i\}}$. Here $\theta_i$ is the
deletion pullback `deletionPullback M i`; for a matroid $N$, $\ell_N(c)$ is `ellClass N c`, the
class of $\sum_F c(F)\,x_F$ over the nonempty proper flats $F$ of $N$, with $x_F$ the generator of
the Chow ring of $N$ attached to $F$; and $x_S$ is `xOf M S`, the generator of the Chow ring of $M$
attached to $S$ when $S$ is a nonempty proper flat of $M$ and $0$ otherwise. -/
theorem deletionPullback_ellClass' [M.Finite] (c : Set α → ℝ) :
    deletionPullback M i (ellClass (M ＼ {i}) c) =
      ellClass M (fun S => c (S \ {i})) - c ∅ • xOf M {i} -
        c (M.E \ {i}) • xOf M (M.E \ {i}) :=
  deletionPullbackAux_finsum i c

/-- **Pullback of $\ell(c)$.** For a finite matroid $M$ with ground set $E$, any element $i$ and a
function `c : Set α → ℝ`, if $c(\emptyset) = 0$ and $c(E \setminus \{i\}) = 0$, then
$\theta_i(\ell_{M \setminus \{i\}}(c)) = \ell_M(S \mapsto c(S \setminus \{i\}))$, where $\theta_i$
is the deletion pullback `deletionPullback M i` and, for a matroid $N$, $\ell_N(c)$ is
`ellClass N c`, the class of $\sum_F c(F)\,x_F$ in the Chow ring of $N$ (the sum over the nonempty
proper flats $F$ of $N$, with $x_F$ the generator `x N F`). -/
theorem deletionPullback_ellClass [M.Finite] (c : Set α → ℝ) (h₀ : c ∅ = 0)
    (h₁ : c (M.E \ {i}) = 0) :
    deletionPullback M i (ellClass (M ＼ {i}) c) = ellClass M (fun S => c (S \ {i})) := by
  rw [deletionPullback_ellClass', h₀, h₁, zero_smul, zero_smul, sub_zero, sub_zero]

/-- **Pullback of $\alpha$**: for a finite matroid $M$ with ground set $E$, any `i` and
$j \in E \setminus \{i\}$, the deletion pullback $\theta_i$ (`deletionPullback M i`) and the classes
$\alpha_{M \setminus \{i\}}$ (`alphaClass (M ＼ {i}) j`) and $\alpha_M$ (`alphaClass M j`) satisfy
$\theta_i(\alpha_{M \setminus \{i\}}) = \alpha_M - x_{E \setminus \{i\}}$. Here, for $N$ equal to
$M \setminus \{i\}$ or $M$, $\alpha_N$ is the class of $\sum_{j \in F} x_F$, the sum over the
nonempty proper flats $F$ of $N$ containing $j$, with $x_F$ the generator of the Chow ring of $N$
attached to $F$; and $x_{E \setminus \{i\}}$ is `xOf M (M.E \ {i})`, the generator attached to
$E \setminus \{i\}$ when it is a nonempty proper flat of $M$ and $0$ otherwise (for $i \in E$ it is
$0$ when $i$ is not a coloop, see `xOf_ground_diff_eq_zero`).

Source: BHMPW, Section 3, proof of Lemma 3.3. -/
theorem deletionPullback_alphaClass [M.Finite] {j : α} (hj : j ∈ M.E \ {i}) :
    deletionPullback M i (alphaClass (M ＼ {i}) j) = alphaClass M j - xOf M (M.E \ {i}) :=
  deletionPullbackAux_alpha i hj

/-- For a matroid $M$ with ground set $E$, if $i \in E$ is not a coloop of $M$, then
$E \setminus \{i\}$ is not a flat, so $x_{E \setminus \{i\}}$ (`xOf M (M.E \ {i})`) is zero. -/
theorem xOf_ground_diff_eq_zero (hi : i ∈ M.E) (hic : ¬ M.IsColoop i) :
    xOf M (M.E \ {i}) = 0 := by
  refine xOf_eq_zero_of_not_isFlat fun h => ?_
  have h' := (_root_.Matroid.not_isColoop_iff_mem_closure hi).1 hic
  rw [h.closure] at h'
  exact h'.2 rfl

/-- For a finite matroid $M$ with ground set $E$, $i \in E$ not a coloop of $M$ and
$j \in E \setminus \{i\}$, the deletion pullback $\theta_i$ (`deletionPullback M i`) sends the class
$\alpha_{M \setminus \{i\}} = \sum_{j \in F} x_F$ (`alphaClass (M ＼ {i}) j`) of $M \setminus \{i\}$
to the class $\alpha_M = \sum_{j \in F} x_F$ (`alphaClass M j`) of $M$ (sums over the nonempty
proper flats $F$ of $M \setminus \{i\}$ and of $M$ respectively that contain $j$, with $x_F$ the
generator of the Chow ring attached to $F$): $\theta_i(\alpha_{M \setminus \{i\}}) = \alpha_M$.

Source: BHMPW, Section 3. -/
theorem deletionPullback_alphaClass_of_not_isColoop [M.Finite] {j : α} (hj : j ∈ M.E \ {i})
    (hic : ¬ M.IsColoop i) (hi : i ∈ M.E) :
    deletionPullback M i (alphaClass (M ＼ {i}) j) = alphaClass M j := by
  rw [deletionPullback_alphaClass i hj, xOf_ground_diff_eq_zero i hi hic, sub_zero]

/-- For a finite matroid $M$ with ground set $E$, a coloop `i` of $M$ and $j \in E \setminus \{i\}$,
the deletion pullback $\theta_i$ (`deletionPullback M i`) and the classes
$\alpha_{M \setminus \{i\}}$ (`alphaClass (M ＼ {i}) j`) and $\alpha_M$ (`alphaClass M j`) satisfy
$\theta_i(\alpha_{M \setminus \{i\}}) = \alpha_M - x_{E \setminus \{i\}}$, where $E \setminus \{i\}$
is a nonempty proper flat of $M$ and $x_{E \setminus \{i\}}$ is its generator in the Chow ring of
$M$ (`x M` applied to it). Here, for $N$ equal to $M \setminus \{i\}$ or $M$, $\alpha_N$ is the
class of $\sum_{j \in F} x_F$, the sum over the nonempty proper flats $F$ of $N$ containing $j$,
with $x_F$ the generator of the Chow ring of $N$ attached to $F$.

Source: BHMPW, Section 3, proof of Lemma 3.3. -/
theorem deletionPullback_alphaClass_of_isColoop [M.Finite] {j : α} (hj : j ∈ M.E \ {i})
    (hic : M.IsColoop i) :
    deletionPullback M i (alphaClass (M ＼ {i}) j) =
      alphaClass M j - x M ⟨M.E \ {i}, hic.isFlat_ground_sdiff, ⟨j, hj⟩,
        fun h => by
          have h' := hic.mem_ground
          rw [← h] at h'
          exact h'.2 rfl⟩ := by
  rw [deletionPullback_alphaClass i hj, ← xOf_val]

/-! ### Grading -/

open Classical in
variable (M) in
private noncomputable def xPoly (S : Set α) : MvPolynomial (ProperFlat M) ℝ :=
  if h : M.IsFlat S ∧ S.Nonempty ∧ S ≠ M.E then X ⟨S, h⟩ else 0

private theorem mk_xPoly (S : Set α) : Ideal.Quotient.mk (chowIdeal M) (xPoly M S) = xOf M S := by
  unfold xPoly xOf
  split_ifs <;> simp [x]

private theorem xPoly_isHomogeneous (S : Set α) : (xPoly M S).IsHomogeneous 1 := by
  unfold xPoly
  split_ifs
  · exact isHomogeneous_X ℝ _
  · exact isHomogeneous_zero _ _ _

private theorem mul_mem_gradedPiece' {N : _root_.Matroid α} {p q : ℕ} {a b : ChowRing N}
    (ha : a ∈ gradedPiece N p) (hb : b ∈ gradedPiece N q) : a * b ∈ gradedPiece N (p + q) := by
  obtain ⟨f, hf, rfl⟩ := ha
  obtain ⟨g, hg, rfl⟩ := hb
  exact ⟨f * g, (show f.IsHomogeneous p from hf).mul hg,
    by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

/-- **$\theta_i$ is graded**: for a finite matroid $M$, any element $i$ and every $q$, it maps
$A^q(M \setminus \{i\})_{\mathbb{R}}$ into $A^q(M)_{\mathbb{R}}$, where $\theta_i$ is the deletion
pullback `deletionPullback M i` and $A^q(N)_{\mathbb{R}}$ is the degree-$q$ piece `gradedPiece N q`
of the Chow ring of a matroid $N$. -/
theorem deletionPullback_mem_gradedPiece [M.Finite] {q : ℕ} {a : ChowRing (M ＼ {i})}
    (ha : a ∈ gradedPiece (M ＼ {i}) q) : deletionPullback M i a ∈ gradedPiece M q := by
  obtain ⟨p, hp, rfl⟩ := ha
  set P : ProperFlat (M ＼ {i}) → MvPolynomial (ProperFlat M) ℝ :=
    fun F => xPoly M F.1 + xPoly M (insert i F.1)
  have hc : (Ideal.Quotient.mkₐ ℝ (chowIdeal M)).comp (aeval P) = deletionPullbackAux M i := by
    rw [MvPolynomial.comp_aeval]
    unfold deletionPullbackAux
    congr 1
    funext F
    rw [map_add, Ideal.Quotient.mkₐ_eq_mk, mk_xPoly, mk_xPoly]
  refine ⟨aeval P p, ?_, ?_⟩
  · have := (show p.IsHomogeneous q from hp).aeval P fun F =>
      (xPoly_isHomogeneous _).add (xPoly_isHomogeneous _)
    rwa [one_mul] at this
  · exact DFunLike.congr_fun hc p

/-- For a finite matroid $M$, any element $i$ and every $q$, $\theta_i$ maps
$A^q(M \setminus \{i\})_{\mathbb{R}}$ into $A^q(M)_{\mathbb{R}}$, as a submodule inclusion, where
$\theta_i$ is the deletion pullback `deletionPullback M i` and $A^q(N)_{\mathbb{R}}$ is the
degree-$q$ piece `gradedPiece N q` of the Chow ring of a matroid $N$. -/
theorem map_gradedPiece_le [M.Finite] (q : ℕ) :
    (gradedPiece (M ＼ {i}) q).map (deletionPullback M i).toLinearMap ≤ gradedPiece M q := by
  rintro _ ⟨a, ha, rfl⟩
  exact deletionPullback_mem_gradedPiece i ha

/-! ### Ranks along chains -/

variable (M) in
private noncomputable def rkN (X : Set α) : ℕ := (M.eRk X).toNat

private theorem cast_rkN [M.Finite] (X : Set α) : (rkN M X : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (M.isRkFinite_set X).eRk_lt_top.ne

private theorem rkN_lt [M.Finite] {A B : Set α} (hA : M.IsFlat A) (hAB : A ⊂ B) (hB : B ⊆ M.E) :
    rkN M A < rkN M B := by
  have h := hA.eRk_lt_eRk_of_ssubset hAB hB
  rw [← cast_rkN, ← cast_rkN] at h
  exact_mod_cast h

private theorem rkN_closure (X : Set α) : rkN M (M.closure X) = rkN M X := by
  unfold rkN
  rw [M.eRk_closure_eq]

private theorem rkN_insert [M.Finite] {X : Set α} {e : α} (he : e ∈ M.E \ M.closure X) :
    rkN M (insert e X) = rkN M X + 1 := by
  have h := _root_.Matroid.eRk_insert_eq_add_one he
  rw [← cast_rkN, ← cast_rkN] at h
  exact_mod_cast h

private theorem one_le_rkN [M.Finite] [M.Loopless] {X : Set α} (hX : X.Nonempty) (hXE : X ⊆ M.E) :
    1 ≤ rkN M X := by
  have h := _root_.Matroid.one_le_eRk_of_nonempty hX hXE
  rw [← cast_rkN] at h
  exact_mod_cast h

private theorem rkN_ground [M.Finite] {r : ℕ} (hr : M.eRank = r + 1) : rkN M M.E = r + 1 := by
  have h : (rkN M M.E : ℕ∞) = r + 1 := by rw [cast_rkN, _root_.Matroid.eRk_ground, hr]
  exact_mod_cast h

private theorem nat_chain {r : ℕ} (g : Fin r → ℕ) (k : Fin r)
    (hg : ∀ a b : Fin r, k ≤ a → a < b → g a < g b) (l : Fin r) (hkl : k ≤ l) :
    g k + ((l : ℕ) - k) ≤ g l := by
  obtain ⟨n, hn⟩ : ∃ n, (l : ℕ) = k + n := ⟨l - k, by rw [Fin.le_iff_val_le_val] at hkl; omega⟩
  induction n generalizing l with
  | zero =>
    have : l = k := Fin.ext (by omega)
    subst this
    simp
  | succ n ih =>
    have hlt : (k : ℕ) + n < r := by have := l.2; omega
    have h1 := ih ⟨k + n, hlt⟩ (Fin.le_iff_val_le_val.2 (by simp)) rfl
    have h2 := hg ⟨k + n, hlt⟩ l (Fin.le_iff_val_le_val.2 (by simp))
      (Fin.lt_def.2 (by simp; omega))
    simp only at h1
    omega

private theorem mul_ne_zero_of_prod_ne_zero {R : Type*} [CommMonoidWithZero R] {r : ℕ}
    (f : Fin r → R) (h : ∏ k, f k ≠ 0) {l m : Fin r} (hlm : l ≠ m) : f l * f m ≠ 0 := by
  classical
  intro h0
  apply h
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hlm.symm, Finset.mem_univ m⟩), ← mul_assoc,
    h0, zero_mul]

/-! ### Closures of flats of the deletion -/

private theorem closure_sdiff_eq (F : ProperFlat (M ＼ {i})) : M.closure F.1 \ {i} = F.1 := by
  have h := F.2.1.closure
  rwa [_root_.Matroid.delete_closure_eq, sdiff_singleton_eq_self
    (notMem_of_properFlat_deleteElem i F)] at h

private theorem closure_eq_insert (F : ProperFlat (M ＼ {i})) (h : i ∈ M.closure F.1) :
    M.closure F.1 = insert i F.1 := by
  calc M.closure F.1 = insert i (M.closure F.1 \ {i}) := by
        rw [insert_sdiff_singleton, insert_eq_of_mem h]
    _ = insert i F.1 := by rw [closure_sdiff_eq i F]

private theorem closure_eq_self (F : ProperFlat (M ＼ {i})) (h : i ∉ M.closure F.1) :
    M.closure F.1 = F.1 :=
  (sdiff_singleton_eq_self h).symm.trans (closure_sdiff_eq i F)

private theorem val_eq_of_closure_eq {F G : ProperFlat (M ＼ {i})}
    (h : M.closure F.1 = M.closure G.1) : F.1 = G.1 := by
  rw [← closure_sdiff_eq i F, ← closure_sdiff_eq i G, h]

private theorem val_eq_of_insert_eq {F G : ProperFlat (M ＼ {i})}
    (h : insert i F.1 = insert i G.1) : F.1 = G.1 := by
  rw [← insert_sdiff_self_of_notMem (notMem_of_properFlat_deleteElem i F),
    ← insert_sdiff_self_of_notMem (notMem_of_properFlat_deleteElem i G), h]

private theorem closure_ne_ground (F : ProperFlat (M ＼ {i})) : M.closure F.1 ≠ M.E := by
  by_cases h : i ∈ M.closure F.1
  · rw [closure_eq_insert i F h]
    exact F.insert_ne_ground_of_deleteElem
  · rw [closure_eq_self i F h]
    exact F.ne_ground_of_deleteElem

/-- The closure in `M` of a nonempty proper flat of `M ＼ {i}`, as a nonempty proper flat of `M`. -/
private def closureFlat (F : ProperFlat (M ＼ {i})) : ProperFlat M :=
  ⟨M.closure F.1, M.isFlat_closure _,
    F.2.2.1.mono (M.subset_closure _ (subset_of_properFlat_deleteElem i F)),
    closure_ne_ground i F⟩

/-! ### Degree compatibility -/

open Classical in
/-- The flag monomials: for a finite matroid $M$ and nonempty proper flats $F_1, \dots, F_r$ of
$M \setminus \{i\}$ (`F : Fin r → ProperFlat (M ＼ {i})`), $\theta_i(x_{F_1} \cdots x_{F_r})$
expanded as a sum over the choices of $F_k$ or $F_k \cup \{i\}$ in each factor, where $\theta_i$ is
the deletion pullback `deletionPullback M i`, $x_{F_k}$ on the left is the generator
`x (M ＼ {i}) (F k)`, and the factors on the right are `xOf M S` for the chosen sets `S`. -/
private theorem deletionPullback_prod_eq [M.Finite] {r : ℕ} (F : Fin r → ProperFlat (M ＼ {i})) :
    deletionPullback M i (∏ k, x (M ＼ {i}) (F k)) =
      ∑ σ : Fin r → Bool, ∏ k, xOf M (if σ k then insert i (F k).1 else (F k).1) := by
  rw [map_prod]
  simp only [deletionPullback_x]
  have hsum : ∀ k, xOf M (F k).1 + xOf M (insert i (F k).1) =
      ∑ b : Bool, xOf M (if b then insert i (F k).1 else (F k).1) := fun k => by
    rw [Fintype.sum_bool]
    simp [add_comm]
  simp only [hsum]
  exact Fintype.prod_sum _

open Classical in
private theorem prod_eq_zero_of_ne [M.Finite] [M.Loopless] {r : ℕ} (hr : M.eRank = r + 1)
    (F : Fin r → ProperFlat (M ＼ {i})) (hF : StrictMono fun k => (F k).1) (σ : Fin r → Bool)
    (hσ : σ ≠ fun k => decide (i ∈ M.closure (F k).1)) :
    ∏ k, xOf M (if σ k then insert i (F k).1 else (F k).1) = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hσ
  cases hσk : σ k with
  | false =>
    have hik : i ∈ M.closure (F k).1 := by
      rw [hσk] at hk
      simpa using (Ne.symm hk)
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp only [hσk, Bool.false_eq_true, ↓reduceIte]
    refine xOf_eq_zero_of_not_isFlat fun hfl => ?_
    rw [hfl.closure] at hik
    exact notMem_of_properFlat_deleteElem i (F k) hik
  | true =>
    have hik : i ∉ M.closure (F k).1 := by
      rw [hσk] at hk
      simpa using (Ne.symm hk)
    by_contra hne
    set G : Fin r → Set α := fun l => if σ l then insert i (F l).1 else (F l).1 with hG
    have hGne : ∀ l, xOf M (G l) ≠ 0 := fun l h0 => hne (Finset.prod_eq_zero (Finset.mem_univ l) h0)
    have hup : ∀ l, k ≤ l → σ l = true := by
      intro l hkl
      by_contra hσl
      rw [Bool.not_eq_true] at hσl
      have hlk : k ≠ l := fun h => by rw [← h, hσk] at hσl; exact Bool.noConfusion hσl
      have hlt : k < l := lt_of_le_of_ne hkl hlk
      refine mul_ne_zero_of_prod_ne_zero (fun l => xOf M (G l)) hne hlk ?_
      simp only [G, hσk, hσl, ite_true, Bool.false_eq_true, ite_false]
      refine xOf_mul_xOf_eq_zero (fun h => ?_) (fun h => ?_)
      · exact notMem_of_properFlat_deleteElem i (F l) (h (mem_insert i _))
      · rw [subset_insert_iff_of_notMem (notMem_of_properFlat_deleteElem i (F l))] at h
        exact (not_le_of_gt (hF hlt)) h
    have hHflat : ∀ l, k ≤ l → M.IsFlat (insert i (F l).1) ∧ insert i (F l).1 ≠ M.E := by
      intro l hkl
      have h := isProper_of_xOf_ne_zero (hGne l)
      simp only [G, hup l hkl, ite_true] at h
      exact ⟨h.1, h.2.2⟩
    have hk0 : (0 : ℕ) < r := lt_of_le_of_lt (Nat.zero_le _) k.2
    set z : Fin r := ⟨0, hk0⟩
    set last : Fin r := ⟨r - 1, by omega⟩
    have hklast : k ≤ last := Fin.le_iff_val_le_val.2 (by simp [last]; have := k.2; omega)
    -- lower bound along the closures
    have hA := one_le_rkN (M := M) (closureFlat i (F z)).2.2.1
      (closureFlat i (F z)).2.1.subset_ground
    have hB := nat_chain (fun l => rkN M (M.closure (F l).1)) z
      (fun a b _ hab => rkN_lt (M.isFlat_closure _)
        (lt_of_le_of_ne (M.closure_subset_closure (hF hab).le) fun he =>
          (hF hab).ne (val_eq_of_closure_eq i he))
        (M.closure_subset_ground _)) k (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
    have hiE : i ∈ M.E := (hHflat k le_rfl).1.subset_ground (mem_insert i _)
    have hD := rkN_insert (M := M) (X := (F k).1) ⟨hiE, hik⟩
    have hE := nat_chain (fun l => rkN M (insert i (F l).1)) k
      (fun a b hka hab => rkN_lt (hHflat a hka).1
        (lt_of_le_of_ne (insert_subset_insert (hF hab).le) fun he =>
          (hF hab).ne (val_eq_of_insert_eq i he))
        (hHflat b (hka.trans hab.le)).1.subset_ground) last hklast
    have hF' := rkN_lt (M := M) (hHflat last hklast).1
      ((hHflat last hklast).1.subset_ground.ssubset_of_ne (hHflat last hklast).2) subset_rfl
    rw [rkN_ground hr] at hF'
    simp only [closureFlat, rkN_closure] at hA hB
    have hlv : (last : ℕ) = r - 1 := rfl
    have hzv : (z : ℕ) = 0 := rfl
    have := k.2
    omega

/-- **$\theta_i$ carries degree maps to degree maps.** If $M$ is a finite loopless matroid of rank
$r + 1$, $i$ is any element and `deg` is a degree map of $M$ for $r$ (`IsDegreeMap M r deg`), then
$\deg \circ \theta_i$ vanishes off degree $r$ and takes the value $1$ on every flag monomial
$x_{F_1} \cdots x_{F_r}$ of $M \setminus \{i\}$ (for a chain $F_1 \subsetneq \cdots \subsetneq F_r$
of nonempty proper flats of $M \setminus \{i\}$, with $x_{F_k}$ the generator of the Chow ring of
$M \setminus \{i\}$ attached to $F_k$), where $\deg$ is `deg` and $\theta_i$ is the deletion
pullback `deletionPullback M i`.

Source: BHMPW, Lemma 3.3 (2), proved through the uniqueness of degree maps. -/
theorem isDegreeMap_comp_deletionPullback [M.Finite] [M.Loopless] {r : ℕ} (hr : M.eRank = r + 1)
    {deg : ChowRing M →ₗ[ℝ] ℝ} (hdeg : IsDegreeMap M r deg) :
    IsDegreeMap (M ＼ {i}) r (deg ∘ₗ (deletionPullback M i).toLinearMap) := by
  classical
  refine ⟨fun q hq a ha => hdeg.1 q hq _ (deletionPullback_mem_gradedPiece i ha), fun F hF => ?_⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [deletionPullback_prod_eq, map_sum,
    Finset.sum_eq_single (fun k => decide (i ∈ M.closure (F k).1))
      (fun σ _ hσ => by rw [prod_eq_zero_of_ne i hr F hF σ hσ, map_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
  have e : ∀ k, xOf M (if decide (i ∈ M.closure (F k).1) then insert i (F k).1 else (F k).1) =
      x M (closureFlat i (F k)) := fun k => by
    rw [← xOf_val]
    congr 1
    by_cases h : i ∈ M.closure (F k).1
    · simp [closureFlat, closure_eq_insert i _ h]
    · simp [closureFlat, closure_eq_self i _ h]
  simp only [e]
  refine hdeg.2 _ fun a b hab => ?_
  change M.closure (F a).1 < M.closure (F b).1
  exact lt_of_le_of_ne (M.closure_subset_closure (hF hab).le) fun he =>
    (hF hab).ne (val_eq_of_closure_eq i he)

/-- **Degree compatibility, non-coloop case.** Let $M$ be a finite loopless matroid of rank $r + 1$
and let `i` be an element that is not a coloop of $M$. If `deg` and `deg'` are degree maps for $r$
of $M$ and of $M \setminus \{i\}$ respectively (`IsDegreeMap M r deg` and
`IsDegreeMap (M ＼ {i}) r deg'`), then $\deg \circ \theta_i = \deg'$, where $\deg$, $\deg'$ are
`deg`, `deg'` and $\theta_i$ is the deletion pullback `deletionPullback M i`.

Source: BHMPW, Lemma 3.3 (2). -/
theorem deg_deletionPullback_of_not_isColoop [M.Finite] [M.Loopless] (hic : ¬ M.IsColoop i)
    {r : ℕ} (hr : M.eRank = r + 1) {deg : ChowRing M →ₗ[ℝ] ℝ} (hdeg : IsDegreeMap M r deg)
    {deg' : ChowRing (M ＼ {i}) →ₗ[ℝ] ℝ} (hdeg' : IsDegreeMap (M ＼ {i}) r deg')
    (a : ChowRing (M ＼ {i})) : deg (deletionPullback M i a) = deg' a := by
  have hr' : (M ＼ {i}).eRank = r + 1 := by
    rw [(_root_.Matroid.not_isColoop_iff_eRank_deleteElem_eq).1 hic, hr]
  have h := (MathlibExt.Combinatorics.MatroidHodgeTheoryWanted.existsUnique_isDegreeMap
    (M ＼ {i}) r hr').unique
    (isDegreeMap_comp_deletionPullback i hr hdeg) hdeg'
  exact LinearMap.congr_fun h a

/-! ### The coloop case -/

private theorem isFlat_of_isColoop (hic : M.IsColoop i) (F : ProperFlat (M ＼ {i})) :
    M.IsFlat F.1 :=
  _root_.Matroid.isFlat_iff_closure_eq.2
    (closure_eq_self i F (hic.notMem_closure_of_notMem (notMem_of_properFlat_deleteElem i F)))

private theorem ssubset_ground_diff (F : ProperFlat (M ＼ {i})) : F.1 ⊂ M.E \ {i} :=
  (F.2.1.subset_ground : F.1 ⊆ M.E \ {i}).ssubset_of_ne F.2.2.2

/-- **$x_{E \setminus \{i\}}\,x_{F \cup \{i\}} = 0$** for a matroid $M$, any `i` and every nonempty
proper flat $F$ of $M \setminus \{i\}$, where $E$ is the ground set of $M$ and $x_S$ is
`xOf M S`: the sets
$E \setminus \{i\}$ and $F \cup \{i\}$ are incomparable.

Source: BHMPW, Section 3, proof of Theorem 1.1. -/
theorem xOf_ground_diff_mul_xOf_insert (F : ProperFlat (M ＼ {i})) :
    xOf M (M.E \ {i}) * xOf M (insert i F.1) = 0 := by
  refine xOf_mul_xOf_eq_zero (fun h => ?_) (fun h => (h (mem_insert i F.1)).2 (mem_singleton i))
  rw [subset_insert_iff_of_notMem (show i ∉ M.E \ {i} from fun h' => h'.2 rfl)] at h
  exact (ssubset_ground_diff i F).not_subset h

private theorem mul_prod_add {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (c : R)
    (a b : ι → R) (h : ∀ k, c * b k = 0) : c * ∏ k ∈ s, (a k + b k) = c * ∏ k ∈ s, a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    calc c * ((a k + b k) * ∏ l ∈ s, (a l + b l))
        = a k * (c * ∏ l ∈ s, (a l + b l)) + c * b k * ∏ l ∈ s, (a l + b l) := by ring
      _ = c * (a k * ∏ l ∈ s, a l) := by rw [h, ih]; ring

private theorem ground_diff_nonempty {r : ℕ} (hr : (M ＼ {i}).eRank = r + 1) :
    (M.E \ {i}).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h
  rw [← _root_.Matroid.eRk_ground] at hr
  change (M ＼ {i}).eRk (M.E \ {i}) = r + 1 at hr
  rw [h, _root_.Matroid.eRk_empty] at hr
  exact absurd hr.symm (by simp)

/-- **$x_{E \setminus \{i\}}\,\theta_i$ carries degree maps to degree maps.** Let $M$ be a finite
matroid with ground set $E$, let `i` be a coloop of $M$, and suppose $M \setminus \{i\}$ has rank
$r + 1$. If `deg` is a degree map of $M$ for $r + 1$ (`IsDegreeMap M (r + 1) deg`), then the linear
map $a \mapsto \deg(x_{E \setminus \{i\}}\,\theta_i(a))$ on the Chow ring of $M \setminus \{i\}$
vanishes on the graded pieces of degree $q \ne r$ of that ring and takes the value $1$ on
$x_{F_1} \cdots x_{F_r}$ for every chain $F_1 \subsetneq \cdots \subsetneq F_r$ of nonempty proper
flats of $M \setminus \{i\}$. Here $\deg$ is `deg`, $x_{E \setminus \{i\}}$ is `xOf M (M.E \ {i})`,
$\theta_i$ is the deletion pullback `deletionPullback M i`, and $x_{F_k}$ is the generator of the
Chow ring of $M \setminus \{i\}$ attached to $F_k$.

Source: BHMPW, Lemma 3.3 (4), proved through the uniqueness of degree maps. Here it is proved
directly from the two degree-map conditions on `deg`. -/
theorem isDegreeMap_comp_mul_deletionPullback [M.Finite] (hic : M.IsColoop i) {r : ℕ}
    (hr : (M ＼ {i}).eRank = r + 1) {deg : ChowRing M →ₗ[ℝ] ℝ} (hdeg : IsDegreeMap M (r + 1) deg) :
    IsDegreeMap (M ＼ {i}) r
      (deg ∘ₗ LinearMap.mulLeft ℝ (xOf M (M.E \ {i})) ∘ₗ (deletionPullback M i).toLinearMap) := by
  classical
  refine ⟨fun q hq a ha => ?_, fun F hF => ?_⟩
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
    exact hdeg.1 (1 + q) (by omega) _
      (mul_mem_gradedPiece' (xOf_mem_gradedPiece_one _) (deletionPullback_mem_gradedPiece i ha))
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, map_prod,
      deletionPullback_x]
    rw [mul_prod_add _ _ _ _ fun k => xOf_ground_diff_mul_xOf_insert i (F k)]
    let Hf : ProperFlat M := ⟨M.E \ {i}, hic.isFlat_ground_sdiff, ground_diff_nonempty i hr,
      fun h => by
        have h' := hic.mem_ground
        rw [← h] at h'
        exact h'.2 rfl⟩
    let Fm : Fin r → ProperFlat M := fun k =>
      ⟨(F k).1, isFlat_of_isColoop i hic (F k), (F k).2.2.1, (F k).ne_ground_of_deleteElem⟩
    let G : Fin (r + 1) → ProperFlat M := Fin.snoc (α := fun _ => ProperFlat M) Fm Hf
    have e : xOf M (M.E \ {i}) * ∏ k, xOf M (F k).1 = ∏ k, x M (G k) := by
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        simp only [G, Fin.snoc_castSucc]
        exact xOf_val (Fm k)
      · simp only [G, Fin.snoc_last]
        exact xOf_val Hf
    rw [e]
    refine hdeg.2 G fun a b hab => ?_
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a =>
        simp only [G, Fin.snoc_castSucc, Fin.snoc_last]
        exact ssubset_ground_diff i (F a)
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
      | cast a =>
        simp only [G, Fin.snoc_castSucc]
        exact hF (Fin.castSucc_lt_castSucc_iff.1 hab)

/-- **Degree compatibility, coloop case.** Let $M$ be a finite loopless matroid with ground set $E$.
If `i` is a coloop of $M$, $M \setminus \{i\}$ has rank $r + 1$, and `deg`, `deg'` are degree maps
of $M$ (for $r + 1$) and of $M \setminus \{i\}$ (for $r$), then
$\deg(x_{E \setminus \{i\}}\,\theta_i(a)) = \deg'(a)$ for every $a$ in the Chow ring of
$M \setminus \{i\}$, where $\deg$, $\deg'$ are `deg`, `deg'`, $x_{E \setminus \{i\}}$ is
`xOf M (M.E \ {i})` and $\theta_i$ is the deletion pullback `deletionPullback M i`.

Source: BHMPW, Lemma 3.3 (4). -/
theorem deg_mul_deletionPullback_of_isColoop [M.Finite] [M.Loopless] (hic : M.IsColoop i)
    {r : ℕ} (hr : (M ＼ {i}).eRank = r + 1) {deg : ChowRing M →ₗ[ℝ] ℝ}
    (hdeg : IsDegreeMap M (r + 1) deg) {deg' : ChowRing (M ＼ {i}) →ₗ[ℝ] ℝ}
    (hdeg' : IsDegreeMap (M ＼ {i}) r deg') (a : ChowRing (M ＼ {i})) :
    deg (xOf M (M.E \ {i}) * deletionPullback M i a) = deg' a := by
  have h := (MathlibExt.Combinatorics.MatroidHodgeTheoryWanted.existsUnique_isDegreeMap
    (M ＼ {i}) r hr).unique (isDegreeMap_comp_mul_deletionPullback i hic hr hdeg) hdeg'
  exact LinearMap.congr_fun h a

private theorem xOf_ground_diff_mul_alphaClass_self [M.Finite] (hi : i ∈ M.E) :
    xOf M (M.E \ {i}) * alphaClass M i = 0 := by
  classical
  rw [alphaClass_eq_ellClass, ellClass_eq_finsum, mul_finsum' _ _ (finite_support_of (M := M) _
    fun S hS => subset_ground_of_xOf_ne_zero (right_ne_zero_of_smul hS))]
  refine (finsum_congr fun S => ?_).trans finsum_zero
  by_cases hS : i ∈ S
  · rw [ite_eq_left hS, one_smul]
    by_cases h0 : xOf M S = 0
    · rw [h0, mul_zero]
    have hp := isProper_of_xOf_ne_zero h0
    refine xOf_mul_xOf_eq_zero (fun h => hp.2.2 (subset_antisymm hp.1.subset_ground ?_))
      (fun h => (h hS).2 rfl)
    rw [← insert_eq_of_mem hi, ← insert_sdiff_singleton]
    exact insert_subset hS h
  · rw [ite_eq_right hS, zero_smul, mul_zero]

/-- **The square of $x_{E \setminus \{i\}}$.** If $M$ is a finite matroid with ground set $E$, `i`
is a coloop of $M$ and $j \in E \setminus \{i\}$, then
$x_{E \setminus \{i\}}^2 = -x_{E \setminus \{i\}}\,\theta_i(\alpha_{M \setminus \{i\}})$, where
$x_{E \setminus \{i\}}$ is `xOf M (M.E \ {i})`, $\theta_i$ is the deletion pullback
`deletionPullback M i`, and $\alpha_{M \setminus \{i\}}$ is `alphaClass (M ＼ {i}) j`, the class of
$\sum_{j \in F} x_F$ (the sum over the nonempty proper flats $F$ of $M \setminus \{i\}$ containing
$j$, with $x_F$ the generator of the Chow ring of $M \setminus \{i\}$ attached to $F$).

Source: compare BHMPW, Section 3, proof of Theorem 1.1. -/
theorem xOf_ground_diff_mul_self [M.Finite] (hic : M.IsColoop i) {j : α} (hj : j ∈ M.E \ {i}) :
    xOf M (M.E \ {i}) * xOf M (M.E \ {i}) =
      -(xOf M (M.E \ {i}) * deletionPullback M i (alphaClass (M ＼ {i}) j)) := by
  have h0 := xOf_ground_diff_mul_alphaClass_self i hic.mem_ground
  rw [alphaClass_eq M hic.mem_ground hj.1] at h0
  have h1 := deletionPullback_alphaClass i hj
  rw [eq_sub_iff_add_eq] at h1
  rw [← h1] at h0
  linear_combination h0

/-! ### Products of the classes `x_{F ∪ i}` -/

/-- **Multiplying summands.** For a finite matroid $M$ and any element $i$, if $F_1 \subsetneq F_2$
are nonempty proper flats of $M \setminus \{i\}$, then
$x_{F_1 \cup \{i\}}\,x_{F_2 \cup \{i\}} = x_{F_1 \cup \{i\}}\,\theta_i(x_{F_2})$, where $\theta_i$
is the deletion pullback `deletionPullback M i`, $x_{F_2}$ inside $\theta_i$ is the generator
`x (M ＼ {i}) F₂`, and each other $x_S$ is `xOf M S`, read as zero off the nonempty proper flats of
$M$.

Source: BHMPW, Lemma 3.8 (stated there for $F_1, F_2$ in the set $S_i$). -/
theorem xOf_insert_mul_xOf_insert_of_ssubset [M.Finite] {F₁ F₂ : ProperFlat (M ＼ {i})}
    (h : F₁.1 ⊂ F₂.1) :
    xOf M (insert i F₁.1) * xOf M (insert i F₂.1) =
      xOf M (insert i F₁.1) * deletionPullback M i (x (M ＼ {i}) F₂) := by
  rw [deletionPullback_x, mul_add, xOf_mul_xOf_eq_zero
    (fun h' => notMem_of_properFlat_deleteElem i F₂ (h' (mem_insert i _)))
    (fun h' => h.not_subset ((subset_insert_iff_of_notMem
      (notMem_of_properFlat_deleteElem i F₂)).1 h')), zero_add]

/-- For a matroid $M$ and any `i`, if $F_1$ and $F_2$ are incomparable nonempty proper flats of
$M \setminus \{i\}$,
then $x_{F_1 \cup \{i\}}\,x_{F_2 \cup \{i\}} = 0$ in the Chow ring of $M$, where $x_S$ is `xOf M S`:
the generator attached to $S$ when $S$ is a nonempty proper flat of $M$, and $0$ otherwise.

Source: BHMPW, Section 3, proof of Theorem 1.1. -/
theorem xOf_insert_mul_xOf_insert_of_not_subset {F₁ F₂ : ProperFlat (M ＼ {i})}
    (h₁ : ¬ F₁.1 ⊆ F₂.1) (h₂ : ¬ F₂.1 ⊆ F₁.1) :
    xOf M (insert i F₁.1) * xOf M (insert i F₂.1) = 0 :=
  xOf_mul_xOf_eq_zero
    (fun h => h₁ ((subset_insert_iff_of_notMem (notMem_of_properFlat_deleteElem i F₁)).1
      ((subset_insert i F₁.1).trans h)))
    (fun h => h₂ ((subset_insert_iff_of_notMem (notMem_of_properFlat_deleteElem i F₂)).1
      ((subset_insert i F₂.1).trans h)))

/-! ### Degree one -/

variable (M) in
/-- **The set $S_i$** (`deletionFlats M i`) for a matroid $M$ and any element $i$: the nonempty
proper flats $F$ of $M \setminus \{i\}$ (nonempty proper subsets of $E \setminus \{i\}$, where $E$
is the ground set of $M$) such that both $F$ and $F \cup \{i\}$ are flats of $M$.

Source: BHMPW, Section 1, before Theorem 1.1 (the set $S_i$, here for the Chow ring). -/
def deletionFlats : Set (ProperFlat (M ＼ {i})) :=
  {F | M.IsFlat F.1 ∧ M.IsFlat (insert i F.1)}

variable (M) in
/-- For a finite matroid $M$ with ground set $E$ and any element $i$, the subspace
$\theta_i(A^1(M \setminus \{i\})_{\mathbb{R}}) +$
$\mathrm{span}\{x_{F \cup \{i\}} \mid F \in S_i\} + \mathbb{R}\,x_{E \setminus \{i\}}$ of the Chow
ring of $M$, where $\theta_i$ is the deletion pullback `deletionPullback M i`, $A^1(N)_{\mathbb{R}}$
is the degree-one piece `gradedPiece N 1` of the Chow ring of a matroid $N$, $S_i$ is
`deletionFlats M i` (the nonempty proper flats $F$ of $M \setminus \{i\}$ such that $F$ and
$F \cup \{i\}$ are flats of $M$), and $x_S$ is `xOf M S`. -/
noncomputable def degreeOneSpan [M.Finite] : Submodule ℝ (ChowRing M) :=
  (gradedPiece (M ＼ {i}) 1).map (deletionPullback M i).toLinearMap ⊔
    Submodule.span ℝ ((fun F => xOf M (insert i F.1)) '' deletionFlats M i) ⊔
    Submodule.span ℝ {xOf M (M.E \ {i})}

private theorem deletionPullback_x_mem [M.Finite] (F : ProperFlat (M ＼ {i})) :
    xOf M F.1 + xOf M (insert i F.1) ∈ degreeOneSpan M i := by
  rw [← deletionPullback_x]
  exact Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_map_of_mem (x_mem_gradedPiece_one _ F)))

private theorem xOf_insert_mem [M.Finite] {F : ProperFlat (M ＼ {i})}
    (hF : F ∈ deletionFlats M i) : xOf M (insert i F.1) ∈ degreeOneSpan M i :=
  Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨F, hF, rfl⟩))

private theorem xOf_ground_diff_mem [M.Finite] : xOf M (M.E \ {i}) ∈ degreeOneSpan M i :=
  Submodule.mem_sup_right (Submodule.subset_span rfl)

open Classical in
private theorem alphaClass_eq_sum [Fintype (ProperFlat M)] (k : α) :
    alphaClass M k = ∑ G : ProperFlat M, (if k ∈ G.1 then (1 : ℝ) else 0) • x M G := by
  rw [alphaClass_eq_ellClass]
  unfold ellClass
  rw [map_finsum _ (Set.toFinite _), finsum_eq_sum_of_fintype]
  simp only [mk_smul_X]

private theorem x_mem_degreeOneSpan_of_nonempty [M.Finite] (G : ProperFlat M)
    (hG : (G.1 \ {i}).Nonempty) : x M G ∈ degreeOneSpan M i := by
  classical
  have hT : G.1 \ {i} ⊆ M.E := sdiff_subset.trans G.2.1.subset_ground
  have hiT : i ∉ G.1 \ {i} := fun h => h.2 rfl
  by_cases hiG : i ∈ G.1
  · have hins : insert i (G.1 \ {i}) = G.1 := by rw [insert_sdiff_singleton, insert_eq_of_mem hiG]
    have hne : G.1 \ {i} ≠ M.E \ {i} := fun h => G.2.2.2 (by
      rw [← hins, h, insert_sdiff_singleton, insert_eq_of_mem (G.2.1.subset_ground hiG)])
    let F : ProperFlat (M ＼ {i}) :=
      ⟨G.1 \ {i}, isProper_deleteElem i hiT hT hG hne (Or.inr (by rw [hins]; exact G.2.1))⟩
    have hxG : x M G = xOf M (insert i F.1) := by
      rw [← xOf_val]
      exact congrArg (xOf M) hins.symm
    by_cases hfl : M.IsFlat (G.1 \ {i})
    · rw [hxG]
      exact xOf_insert_mem i ⟨hfl, show M.IsFlat (insert i (G.1 \ {i})) by rw [hins]; exact G.2.1⟩
    · have h := deletionPullback_x_mem i F
      rwa [show xOf M F.1 = 0 from xOf_eq_zero_of_not_isFlat hfl, zero_add, ← hxG] at h
  · have hTG : G.1 \ {i} = G.1 := sdiff_singleton_eq_self hiG
    by_cases hne : G.1 = M.E \ {i}
    · rw [← xOf_val, hne]
      exact xOf_ground_diff_mem i
    · let F : ProperFlat (M ＼ {i}) :=
        ⟨G.1 \ {i}, isProper_deleteElem i hiT hT hG (by rw [hTG]; exact hne)
          (Or.inl (by rw [hTG]; exact G.2.1))⟩
      have hxG : x M G = xOf M F.1 := by
        rw [← xOf_val]
        exact congrArg (xOf M) hTG.symm
      by_cases hfl : M.IsFlat (insert i F.1)
      · have h := Submodule.sub_mem _ (deletionPullback_x_mem i F)
          (xOf_insert_mem i ⟨show M.IsFlat (G.1 \ {i}) by rw [hTG]; exact G.2.1, hfl⟩)
        rwa [add_sub_cancel_right, ← hxG] at h
      · have h := deletionPullback_x_mem i F
        rwa [show xOf M (insert i F.1) = 0 from xOf_eq_zero_of_not_isFlat hfl, add_zero,
          ← hxG] at h

/-- **Degree one is contained in the span of the summands.** For a finite matroid $M$ with ground
set $E$ and $i \in E$, every generator $x_G$ (`x M G`, for a nonempty proper flat $G$ of $M$) of the
Chow ring of $M$ lies in `degreeOneSpan M i`, the subspace
$\theta_i(A^1(M \setminus \{i\})_{\mathbb{R}}) +$
$\mathrm{span}\{x_{F \cup \{i\}} \mid F \in S_i\} + \mathbb{R}\,x_{E \setminus \{i\}}$ (the last
term is zero unless `i` is a coloop of $M$, see `xOf_ground_diff_eq_zero`), where $\theta_i$ is the
deletion pullback `deletionPullback M i`, $A^1(N)_{\mathbb{R}}$ is the degree-one piece
`gradedPiece N 1` of the Chow ring of a matroid $N$, $S_i$ is `deletionFlats M i` (the nonempty
proper flats $F$ of $M \setminus \{i\}$ such that $F$ and $F \cup \{i\}$ are flats of $M$), and
$x_S$ is `xOf M S`.

Source: BHMPW, Section 3, proof of Theorem 1.1. -/
theorem x_mem_degreeOneSpan [M.Finite] (hi : i ∈ M.E) (G : ProperFlat M) :
    x M G ∈ degreeOneSpan M i := by
  classical
  by_cases hG : (G.1 \ {i}).Nonempty
  · exact x_mem_degreeOneSpan_of_nonempty i G hG
  have hGi : G.1 = {i} := by
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hG
    obtain ⟨e, he⟩ := G.2.2.1
    have : e = i := hG he
    subst this
    exact subset_antisymm hG (singleton_subset_iff.2 he)
  obtain ⟨j, hj⟩ : (M.E \ {i}).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    refine G.2.2.2 ?_
    rw [hGi]
    exact subset_antisymm (singleton_subset_iff.2 hi) (Set.sdiff_eq_empty.1 h)
  let : Fintype (ProperFlat M) := Fintype.ofFinite _
  have hα : alphaClass M i ∈ degreeOneSpan M i := by
    rw [alphaClass_eq M hi hj.1, ← sub_add_cancel (alphaClass M j) (xOf M (M.E \ {i})),
      ← deletionPullback_alphaClass i hj]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      ⟨alphaClass (M ＼ {i}) j, ?_, rfl⟩)) (xOf_ground_diff_mem i)
    rw [alphaClass_eq_ellClass]
    exact ellClass_mem_gradedPiece_one _ _
  rw [alphaClass_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ G), hGi] at hα
  simp only [mem_singleton_iff, ↓reduceIte, one_smul] at hα
  refine (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun G' hG' => ?_)).1 hα
  by_cases hiG' : i ∈ G'.1
  · rw [ite_eq_left hiG', one_smul]
    refine x_mem_degreeOneSpan_of_nonempty i G' ?_
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [Set.sdiff_eq_empty] at h
    refine (Finset.mem_erase.1 hG').1 (Subtype.ext ?_)
    rw [hGi]
    exact subset_antisymm h (singleton_subset_iff.2 hiG')
  · rw [ite_eq_right hiG', zero_smul]
    exact Submodule.zero_mem _

/-! ### Generation in degree one over `θ_i` -/

private theorem gradedPiece_succ' (N : _root_.Matroid α) (k : ℕ) :
    gradedPiece N (k + 1) = gradedPiece N 1 * gradedPiece N k := by
  unfold gradedPiece
  rw [← homogeneousSubmodule_one_pow (R := ℝ) (k + 1), pow_succ', Submodule.map_mul,
    homogeneousSubmodule_one_pow]

private theorem gradedPiece_one_eq (N : _root_.Matroid α) :
    gradedPiece N 1 = Submodule.span ℝ (Set.range (x N)) := by
  unfold gradedPiece
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  rfl

variable (M) in
private noncomputable def genW [M.Finite] : Submodule ℝ (ChowRing M) :=
  (gradedPiece (M ＼ {i}) 1).map (deletionPullback M i).toLinearMap * gradedPiece M 1

private theorem theta_mul_mem [M.Finite] {b : ChowRing (M ＼ {i})}
    (hb : b ∈ gradedPiece (M ＼ {i}) 1) {c : ChowRing M} (hc : c ∈ gradedPiece M 1) :
    deletionPullback M i b * c ∈ genW M i :=
  Submodule.mul_mem_mul ⟨b, hb, rfl⟩ hc

private theorem xOf_insert_mul_x_mem_of_mem [M.Finite] (F : ProperFlat (M ＼ {i}))
    (G : ProperFlat M) (hiG : i ∈ G.1) (hne : G.1 ≠ insert i F.1) :
    xOf M (insert i F.1) * x M G ∈ genW M i := by
  have hiF := notMem_of_properFlat_deleteElem i F
  by_cases h1 : insert i F.1 ⊆ G.1
  · have hT : G.1 \ {i} ⊆ M.E := sdiff_subset.trans G.2.1.subset_ground
    have hiT : i ∉ G.1 \ {i} := fun h => h.2 rfl
    have hins : insert i (G.1 \ {i}) = G.1 := by
      rw [insert_sdiff_singleton, insert_eq_of_mem hiG]
    have hFT : F.1 ⊆ G.1 \ {i} := subset_sdiff_singleton ((subset_insert i F.1).trans h1) hiF
    have hTne : G.1 \ {i} ≠ M.E \ {i} := fun h => G.2.2.2 (by
      rw [← hins, h, insert_sdiff_singleton, insert_eq_of_mem (G.2.1.subset_ground hiG)])
    let T : ProperFlat (M ＼ {i}) := ⟨G.1 \ {i}, isProper_deleteElem i hiT hT (F.2.2.1.mono hFT)
      hTne (Or.inr (by rw [hins]; exact G.2.1))⟩
    have h0 : xOf M (insert i F.1) * xOf M T.1 = 0 := by
      refine xOf_mul_xOf_eq_zero (fun h => hiT (h (mem_insert i _))) (fun h => hne ?_)
      have hGP : G.1 ⊆ insert i F.1 := by
        rw [← hins]
        exact insert_subset (mem_insert i _) h
      exact subset_antisymm hGP h1
    have hxG : x M G = xOf M (insert i T.1) := by
      rw [← xOf_val]
      exact congrArg (xOf M) hins.symm
    rw [hxG, show xOf M (insert i T.1) = deletionPullback M i (x (M ＼ {i}) T) - xOf M T.1 by
      rw [deletionPullback_x, add_sub_cancel_left], mul_sub, h0, sub_zero, mul_comm]
    exact theta_mul_mem i (x_mem_gradedPiece_one _ T) (xOf_mem_gradedPiece_one _)
  · by_cases h2 : G.1 ⊆ insert i F.1
    · have h0 : x M G * xOf M F.1 = 0 := by
        rw [← xOf_val]
        exact xOf_mul_xOf_eq_zero (fun h => hiF (h hiG)) (fun h => h1 (insert_subset hiG h))
      rw [mul_comm, show xOf M (insert i F.1) = deletionPullback M i (x (M ＼ {i}) F) - xOf M F.1 by
        rw [deletionPullback_x, add_sub_cancel_left], mul_sub, h0, sub_zero, mul_comm]
      exact theta_mul_mem i (x_mem_gradedPiece_one _ F) (x_mem_gradedPiece_one _ G)
    · rw [← xOf_val, xOf_mul_xOf_eq_zero h1 h2]
      exact Submodule.zero_mem _

private theorem xOf_insert_mul_self_mem [M.Finite] (hi : i ∈ M.E) (F : ProperFlat (M ＼ {i})) :
    xOf M (insert i F.1) * xOf M (insert i F.1) ∈ genW M i := by
  classical
  by_cases h0 : xOf M (insert i F.1) = 0
  · rw [h0, zero_mul]
    exact Submodule.zero_mem _
  have hp := isProper_of_xOf_ne_zero h0
  let Pp : ProperFlat M := ⟨insert i F.1, hp⟩
  obtain ⟨j, hjE, hjP⟩ := Set.exists_of_ssubset (hp.1.subset_ground.ssubset_of_ne hp.2.2)
  have hj : j ∈ M.E \ {i} :=
    ⟨hjE, fun h => hjP (by rw [mem_singleton_iff.1 h]; exact mem_insert i _)⟩
  have hα : xOf M (insert i F.1) * alphaClass M i ∈ genW M i := by
    rw [alphaClass_eq M hi hjE, ← sub_add_cancel (alphaClass M j) (xOf M (M.E \ {i})),
      ← deletionPullback_alphaClass i hj, mul_add,
      mul_comm (xOf M (insert i F.1)) (xOf M (M.E \ {i})), xOf_ground_diff_mul_xOf_insert,
      add_zero, mul_comm]
    refine theta_mul_mem i ?_ (xOf_mem_gradedPiece_one _)
    rw [alphaClass_eq_ellClass]
    exact ellClass_mem_gradedPiece_one _ _
  let : Fintype (ProperFlat M) := Fintype.ofFinite _
  rw [alphaClass_eq_sum, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ Pp)] at hα
  rw [ite_eq_left (show i ∈ Pp.1 from mem_insert i _), one_smul, ← xOf_val Pp] at hα
  refine (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun G hG => ?_)).1 hα
  rw [mul_smul_comm]
  by_cases hiG : i ∈ G.1
  · rw [ite_eq_left hiG, one_smul]
    exact xOf_insert_mul_x_mem_of_mem i F G hiG
      (fun h => (Finset.mem_erase.1 hG).1 (Subtype.ext h))
  · rw [ite_eq_right hiG, zero_smul]
    exact Submodule.zero_mem _

private theorem xOf_insert_mul_x_mem [M.Finite] (hi : i ∈ M.E) (F : ProperFlat (M ＼ {i}))
    (G : ProperFlat M) : xOf M (insert i F.1) * x M G ∈ genW M i := by
  by_cases hiG : i ∈ G.1
  · by_cases hGP : G.1 = insert i F.1
    · rw [← xOf_val, hGP]
      exact xOf_insert_mul_self_mem i hi F
    · exact xOf_insert_mul_x_mem_of_mem i F G hiG hGP
  · by_cases h2 : G.1 ⊆ insert i F.1
    · have hGF : G.1 ⊆ F.1 := (subset_insert_iff_of_notMem hiG).1 h2
      have hne : G.1 ≠ M.E \ {i} := fun h =>
        (ssubset_ground_diff i F).not_subset (h ▸ hGF)
      let Gd : ProperFlat (M ＼ {i}) :=
        ⟨G.1, isProper_deleteElem i hiG G.2.1.subset_ground G.2.2.1 hne (Or.inl G.2.1)⟩
      have e : x M G = deletionPullback M i (x (M ＼ {i}) Gd) - xOf M (insert i Gd.1) := by
        rw [deletionPullback_x, add_sub_cancel_right]
        exact (xOf_val G).symm
      rw [e, mul_sub]
      refine Submodule.sub_mem _ ?_ ?_
      · rw [mul_comm]
        exact theta_mul_mem i (x_mem_gradedPiece_one _ Gd) (xOf_mem_gradedPiece_one _)
      · rcases eq_or_ne G.1 F.1 with hGF' | hGF'
        · change xOf M (insert i F.1) * xOf M (insert i G.1) ∈ _
          rw [hGF']
          exact xOf_insert_mul_self_mem i hi F
        · have hss : Gd.1 ⊂ F.1 := hGF.ssubset_of_ne hGF'
          rw [mul_comm, xOf_insert_mul_xOf_insert_of_ssubset i hss, mul_comm]
          exact theta_mul_mem i (x_mem_gradedPiece_one _ F) (xOf_mem_gradedPiece_one _)
    · rw [← xOf_val, xOf_mul_xOf_eq_zero (fun h => hiG (h (mem_insert i _))) h2]
      exact Submodule.zero_mem _

private theorem xOf_ground_diff_mul_x_mem [M.Finite] (hi : i ∈ M.E) (G : ProperFlat M) :
    xOf M (M.E \ {i}) * x M G ∈ genW M i := by
  by_cases h0 : xOf M (M.E \ {i}) = 0
  · rw [h0, zero_mul]
    exact Submodule.zero_mem _
  have hp := isProper_of_xOf_ne_zero h0
  have hic : M.IsColoop i := by
    by_contra hic
    exact h0 (xOf_ground_diff_eq_zero i hi hic)
  by_cases h1 : G.1 ⊆ M.E \ {i}
  · by_cases h2 : G.1 = M.E \ {i}
    · obtain ⟨j, hj⟩ := hp.2.1
      rw [← xOf_val, h2, xOf_ground_diff_mul_self i hic hj, mul_comm]
      refine Submodule.neg_mem _ (theta_mul_mem i ?_ (xOf_mem_gradedPiece_one _))
      rw [alphaClass_eq_ellClass]
      exact ellClass_mem_gradedPiece_one _ _
    · have hiG : i ∉ G.1 := fun h => (h1 h).2 rfl
      let Gd : ProperFlat (M ＼ {i}) :=
        ⟨G.1, isProper_deleteElem i hiG G.2.1.subset_ground G.2.2.1 h2 (Or.inl G.2.1)⟩
      have e : x M G = deletionPullback M i (x (M ＼ {i}) Gd) - xOf M (insert i Gd.1) := by
        rw [deletionPullback_x, add_sub_cancel_right]
        exact (xOf_val G).symm
      rw [e, mul_sub, xOf_ground_diff_mul_xOf_insert i Gd, sub_zero, mul_comm]
      exact theta_mul_mem i (x_mem_gradedPiece_one _ Gd) (xOf_mem_gradedPiece_one _)
  · by_cases h2 : M.E \ {i} ⊆ G.1
    · exfalso
      obtain ⟨e, heG, he⟩ := not_subset.1 h1
      have hei : e = i := by
        by_contra hne
        exact he ⟨G.2.1.subset_ground heG, hne⟩
      rw [hei] at heG
      refine G.2.2.2 (subset_antisymm G.2.1.subset_ground ?_)
      calc M.E = insert i (M.E \ {i}) := by rw [insert_sdiff_singleton, insert_eq_of_mem hi]
        _ ⊆ G.1 := insert_subset heG h2
    · rw [← xOf_val, xOf_mul_xOf_eq_zero h2 h1]
      exact Submodule.zero_mem _

private theorem x_mul_x_mem [M.Finite] (hi : i ∈ M.E) (G G' : ProperFlat M) :
    x M G * x M G' ∈ genW M i := by
  have hQ : degreeOneSpan M i ≤ (genW M i).comap (LinearMap.mulRight ℝ (x M G')) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact theta_mul_mem i hb (x_mem_gradedPiece_one _ G')
    · rw [Submodule.span_le]
      rintro _ ⟨F, -, rfl⟩
      exact xOf_insert_mul_x_mem i hi F G'
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact xOf_ground_diff_mul_x_mem i hi G'
  exact hQ (x_mem_degreeOneSpan i hi G)

/-- **Generation over the image of the deletion pullback $\theta_i$.** For a finite matroid $M$ with
ground set $E$, $i \in E$ and $k \ge 1$, $A^{k+1}(M)_{\mathbb{R}}$ is the product of the submodules
$\theta_i(A^1(M \setminus \{i\})_{\mathbb{R}})$ and $A^k(M)_{\mathbb{R}}$, where $\theta_i$ is
`deletionPullback M i` and $A^q(N)_{\mathbb{R}}$ is the degree-$q$ piece `gradedPiece N q` of the
Chow ring of a matroid $N$.

Source: BHMPW, Section 3, proof of Theorem 1.1 (for $k \ge 1$, stated for the Chow ring). -/
theorem gradedPiece_succ_eq_map_mul [M.Finite] (hi : i ∈ M.E) {k : ℕ} (hk : 1 ≤ k) :
    gradedPiece M (k + 1) =
      (gradedPiece (M ＼ {i}) 1).map (deletionPullback M i).toLinearMap * gradedPiece M k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine le_antisymm ?_ ?_
  · have h11 : gradedPiece M 1 * gradedPiece M 1 ≤ genW M i := by
      rw [gradedPiece_one_eq, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨G, rfl⟩, _, ⟨G', rfl⟩, rfl⟩
      exact x_mul_x_mem i hi G G'
    set Θ := (gradedPiece (M ＼ {i}) 1).map (deletionPullback M i).toLinearMap
    have L1 : ∀ w ∈ genW M i, ∀ d ∈ gradedPiece M m, w * d ∈ Θ * gradedPiece M (m + 1) := by
      intro w hw d hd
      refine Submodule.mul_induction_on hw (fun a ha e he => ?_) (fun u v hu hv => ?_)
      · rw [mul_assoc]
        have h := mul_mem_gradedPiece' he hd
        rw [add_comm 1 m] at h
        exact Submodule.mul_mem_mul ha h
      · rw [add_mul]
        exact Submodule.add_mem _ hu hv
    rw [gradedPiece_succ' M (m + 1), Submodule.mul_le]
    intro a ha b hb
    rw [gradedPiece_succ' M m] at hb
    refine Submodule.mul_induction_on hb (fun c hc d hd => ?_) (fun u v hu hv => ?_)
    · rw [← mul_assoc]
      exact L1 _ (h11 (Submodule.mul_mem_mul ha hc)) d hd
    · rw [mul_add]
      exact Submodule.add_mem _ hu hv
  · rw [Submodule.mul_le]
    rintro _ ⟨b, hb, rfl⟩ c hc
    have h := mul_mem_gradedPiece' (deletionPullback_mem_gradedPiece i hb) hc
    rwa [add_comm 1 (m + 1)] at h

end MathlibExt.Combinatorics.Matroid.Chow
