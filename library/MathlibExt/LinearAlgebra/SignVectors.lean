/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Sign vectors of subspaces

For a vector `x : ι → ℝ`, its sign vector applies the sign function `SignType.sign` to every
coordinate. A subspace `U` of `ι → ℝ` has the set of sign vectors
`U.signVectors = {fun i => SignType.sign (u i) | u ∈ U}`. Orthogonal complements are taken for the
dot product, as `U.orthogonalBilin (dotProductBilin ℝ ℝ)`.

## Main definitions

* `Submodule.signVectors U`: the set of sign vectors of the vectors of `U`.

## Main results

* `Submodule.signVectors_inter_signVectors_orthogonalBilin`: for a finite index type, a subspace
  and its orthogonal complement share only the zero sign vector.
* `Submodule.forall_subsingleton_iff_signVectors_inter_eq`: Müller and Regensburger's criterion.
  For subspaces `S` and `T` of `ι → ℝ` (`ι` finite), every nonnegative coset `c' + S` with `c'`
  positive contains at most one point `c* ∘ exp v` with `v ⊥ T`, for every positive `c*`, exactly
  when the sign vectors of `S` and of the orthogonal complement of `T` share only the zero sign
  vector.

## Implementation notes

Both directions of the criterion use that the exponential is strictly increasing.

## References

* [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing equilibria
  and sign vectors of the stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1,
  Proposition 3.1 and Appendix)][mueller2012generalized]
-/

public section

namespace Submodule

variable {ι : Type*}

/-- **Sign vectors of a subspace.** For an index set $I$ and a subspace $U$ of $\mathbb{R}^I$, the
set of sign vectors of $U$ is $\sigma(U) = \{\sigma(u) : u \in U\} \subseteq \{-, 0, +\}^I$, where
the sign vector $\sigma(u)$ of $u$ has the sign of $u_i$ as its coordinate $i$.

Source: introduced here, for the sign vectors of [S. Müller and G. Regensburger, *Generalized mass
action systems: Complex balancing equilibria and sign vectors of the stoichiometric and
kinetic-order subspaces* (arXiv:1209.6488v1, Appendix, p. 20)][mueller2012generalized], which are
defined there for subsets of $\mathbb{R}^n$. -/
noncomputable def signVectors (U : Submodule ℝ (ι → ℝ)) : Set (ι → SignType) :=
  (fun u i => SignType.sign (u i)) '' (U : Set (ι → ℝ))

-- Unfolds `signVectors`: a sign vector of `U` is the coordinatewise sign of a vector of `U`.
theorem mem_signVectors_iff (U : Submodule ℝ (ι → ℝ)) (τ : ι → SignType) :
    τ ∈ U.signVectors ↔ ∃ u ∈ U, (fun i => SignType.sign (u i)) = τ :=
  Iff.rfl

theorem zero_mem_signVectors (U : Submodule ℝ (ι → ℝ)) : (0 : ι → SignType) ∈ U.signVectors :=
  ⟨0, U.zero_mem, funext fun _ => sign_zero⟩

/-- Equal signs give a nonnegative product. -/
private theorem mul_nonneg_of_sign_eq {x y : ℝ} (h : SignType.sign x = SignType.sign y) :
    0 ≤ x * y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg hx, eq_comm, sign_eq_neg_one_iff] at h
    exact (mul_pos_of_neg_of_neg hx h).le
  · simp
  · rw [sign_pos hx, eq_comm, sign_eq_one_iff] at h
    exact (mul_pos hx h).le

/-- The exponential preserves the sign of differences. -/
private theorem sign_exp_sub_exp (a b : ℝ) :
    SignType.sign (Real.exp a - Real.exp b) = SignType.sign (a - b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [sign_neg (sub_neg.2 (Real.exp_lt_exp.2 h)), sign_neg (sub_neg.2 h)]
  · simp
  · rw [sign_pos (sub_pos.2 (Real.exp_lt_exp.2 h)), sign_pos (sub_pos.2 h)]

variable [Fintype ι]

/-- **A subspace and its orthogonal complement share only the zero sign vector.** For a finite
index set $I$, a subspace $U$ of $\mathbb{R}^I$ and its orthogonal complement $U^\perp$ for the
dot product, $\sigma(U) \cap \sigma(U^\perp) = \{0\}$, where $\sigma(W)$ is the set of sign
vectors (coordinatewise signs) of the vectors of a subspace $W$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1,
p. 11, with Eqn. (A.1), p. 20)][mueller2012generalized], stated there for subspaces of
$\mathbb{R}^n$. -/
theorem signVectors_inter_signVectors_orthogonalBilin (U : Submodule ℝ (ι → ℝ)) :
    U.signVectors ∩ (U.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨U.zero_mem_signVectors, zero_mem_signVectors _⟩, ?_⟩
  rintro τ ⟨⟨u, hu, rfl⟩, ⟨w, hw, hwu⟩⟩
  have hsign : ∀ i, SignType.sign (w i) = SignType.sign (u i) := fun i => congrFun hwu i
  have hdot : u ⬝ᵥ w = 0 := by
    simpa using (mem_orthogonalBilin.1 hw) u hu
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ u i * w i := fun i _ =>
    mul_nonneg_of_sign_eq (hsign i).symm
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hdot
  funext i
  rcases mul_eq_zero.1 (hzero i (Finset.mem_univ i)) with h | h
  · simp [h]
  · change SignType.sign (u i) = 0
    rw [← hsign i, h, sign_zero]

/-- **Sign-vector criterion for at most one positive point in each coset.** Let $I$ be a finite
index set, let $S$ and $\tilde S$ be subspaces of $\mathbb{R}^I$, and let $\tilde S^\perp$ be the
orthogonal complement of $\tilde S$ for the dot product. The following are equivalent.

(a) For all $c^*, c' \in \mathbb{R}^I$ with positive coordinates, at most one $c$ lies both in
$(c' + S)_{\ge} = \{c \in c' + S : c_i \ge 0 \text{ for all } i\}$ and in
$\{c^* \circ e^{\tilde v} : \tilde v \in \tilde S^\perp\}$, where $c^* \circ e^{\tilde v}$ is the
vector with coordinates $c^*_i e^{\tilde v_i}$.

(b) $\sigma(S) \cap \sigma(\tilde S^\perp) = \{0\}$, where $\sigma(W)$ is the set of sign vectors
(coordinatewise signs) of the vectors of a subspace $W$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1,
Proposition 3.1, p. 10)][mueller2012generalized]. -/
theorem forall_subsingleton_iff_signVectors_inter_eq (S T : Submodule ℝ (ι → ℝ)) :
    (∀ cstar c' : ι → ℝ, (∀ i, 0 < cstar i) → (∀ i, 0 < c' i) →
      {c : ι → ℝ | (∀ i, 0 ≤ c i) ∧ c - c' ∈ S ∧
        ∃ v ∈ T.orthogonalBilin (dotProductBilin ℝ ℝ),
          c = fun i => cstar i * Real.exp (v i)}.Subsingleton) ↔
      S.signVectors ∩ (T.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors = {0} := by
  constructor
  · intro h
    refine Set.eq_singleton_iff_unique_mem.2
      ⟨⟨S.zero_mem_signVectors, zero_mem_signVectors _⟩, ?_⟩
    rintro τ ⟨⟨u, hu, rfl⟩, ⟨w, hw, hwu⟩⟩
    have hsign : ∀ i, SignType.sign (w i) = SignType.sign (u i) := fun i => congrFun hwu i
    -- the positive vector `c*` with `c*ᵢ (exp wᵢ - 1) = uᵢ`; the two points are `c* ∘ exp w` and
    -- `c*` itself (the source takes `c* ∘ exp (w / 2)` as the second point)
    let cstar : ι → ℝ := fun i => if w i = 0 then 1 else u i / (Real.exp (w i) - 1)
    have hcstar : ∀ i, 0 < cstar i := by
      intro i
      by_cases hwi : w i = 0
      · simp [cstar, hwi]
      · simp only [cstar, hwi, ↓reduceIte]
        rcases lt_or_gt_of_ne hwi with hlt | hgt
        · have hu : u i < 0 := by rw [← sign_eq_neg_one_iff, ← hsign i, sign_neg hlt]
          exact div_pos_of_neg_of_neg hu
            (sub_neg.2 (by simpa using Real.exp_lt_exp.2 hlt))
        · have hu : 0 < u i := by rw [← sign_eq_one_iff, ← hsign i, sign_pos hgt]
          exact div_pos hu (sub_pos.2 (by simpa using Real.exp_lt_exp.2 hgt))
    have hcu : (fun i => cstar i * Real.exp (w i)) - cstar = u := by
      funext i
      by_cases hwi : w i = 0
      · have hui : u i = 0 := by rw [← sign_eq_zero_iff, ← hsign i, hwi, sign_zero]
        simp [cstar, hwi, hui]
      · have hne : Real.exp (w i) - 1 ≠ 0 := by
          rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]
          exact hwi
        simp only [Pi.sub_apply, cstar, hwi, ↓reduceIte]
        field_simp
    let P : Set (ι → ℝ) := {c | (∀ i, 0 ≤ c i) ∧ c - cstar ∈ S ∧
      ∃ v ∈ T.orthogonalBilin (dotProductBilin ℝ ℝ), c = fun i => cstar i * Real.exp (v i)}
    have h₁ : (fun i => cstar i * Real.exp (w i)) ∈ P :=
      ⟨fun i => (mul_pos (hcstar i) (Real.exp_pos _)).le, by rw [hcu]; exact hu, w, hw, rfl⟩
    have h₂ : cstar ∈ P := ⟨fun i => (hcstar i).le, by simp, 0, zero_mem _, by simp⟩
    have hu0 : u = 0 := by rw [← hcu, h cstar cstar hcstar hcstar h₁ h₂, sub_self]
    subst hu0
    funext i
    simp
  · rintro h cstar c' hcstar - c₁ ⟨-, h₁, v₁, hv₁, rfl⟩ c₂ ⟨-, h₂, v₂, hv₂, rfl⟩
    have hmem : (fun i => SignType.sign
        (cstar i * Real.exp (v₁ i) - cstar i * Real.exp (v₂ i))) ∈
        S.signVectors ∩ (T.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors := by
      refine ⟨⟨(fun i => cstar i * Real.exp (v₁ i)) - fun i => cstar i * Real.exp (v₂ i),
        by simpa using S.sub_mem h₁ h₂, rfl⟩, ⟨v₁ - v₂, sub_mem hv₁ hv₂, ?_⟩⟩
      funext i
      change SignType.sign (v₁ i - v₂ i) =
        SignType.sign (cstar i * Real.exp (v₁ i) - cstar i * Real.exp (v₂ i))
      rw [← mul_sub, sign_mul, sign_pos (hcstar i), one_mul, sign_exp_sub_exp]
    rw [h] at hmem
    funext i
    exact sub_eq_zero.1 (sign_eq_zero_iff.1 (congrFun hmem i))

end Submodule
