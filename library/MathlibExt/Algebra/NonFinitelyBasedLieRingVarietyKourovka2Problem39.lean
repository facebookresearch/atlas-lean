/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.VarietyIdentitiesSharedDefs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A variety of Lie rings without a finite basis of identities (Kourovka Notebook Problem 2.39(c))

Part (c) of Problem 2.39 of the Kourovka Notebook, posed by A. I. Mal'cev, asks whether there is a
variety of Lie rings that no finite set of identities defines. We construct a Lie ring `L` such that
no finite set of its identities implies all of them. So the Lie rings that satisfy every identity of
`L` form such a variety.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.39 (A. I.
Mal'cev) (not read; unverified). UnsolvedMath record UM-00700112 (`KOU-2.39`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Lie ring identities are elements of the free Lie ring `FreeLieAlgebra ℤ ℕ`. The proof uses the
elements `wₖ = ⁅⁅x₀, x₁, …, xₖ₊₂⁆, ⁅x₀, x₁⁆⁆` for `k ≥ 0`, where the first bracket is left-normed.
These are the identities `[[x₁, …, xₙ], [x₁, x₂]] = 0` (`n ≥ 3`) of Vaughan-Lee's variety, described
at `nonFinitelyBasedLieRingVarietyExists_holds`.

## Proof

* *Lie rings `Mₙ`* (`lieRing`). Let `S = 𝔽₂[X₀, X₁, …]`, let `V` be the group of polynomials in `S`
  of total degree at most `1`, and let `t(s)` be the coefficient of `X₀ X₁ ⋯ Xₙ` in `s`. Then
  `t(s²) = 0` for every `s`, so
  `⁅(v, s, z), (v', s', z')⁆ = (0, v s' + v' s, t(s s'))` makes `V × S × 𝔽₂` a Lie ring `Mₙ`.
* *Identities of `Mₙ`* (`isLieIdentity_iff`, `coeff_sq_mul`). The values of `wₖ` in `Mₙ` are
  `(0, 0, t(c² v₂ v₃ ⋯ vₖ₊₂))` with `vᵢ ∈ V` and `c = v₀ s₁ + v₁ s₀`. Only the constant term of `c²`
  can contribute to this coefficient, so it is `0` when `k < n`, because `v₂ v₃ ⋯ vₖ₊₂` has degree
  at most `k + 1`. When `k = n` it is `1` for `c = 1` and `vᵢ₊₂ = Xᵢ`. So `wₖ` is an identity of
  `Mₙ` when `k < n`, but `wₙ` is not.
* *The Lie ring `L`* (`exists_not_lieIdentitiesFinitelyBased`). The elements of the free Lie ring
  that are identities of `Mₙ` for all large `n` form an ideal, and `L` is the quotient by it. The
  identities of `L` are exactly the elements of this ideal, so every `wₖ` is an identity of `L`. A
  finite set of identities of `L` consists of identities of some `Mₙ`, so it does not imply `wₙ`.
-/

namespace MathlibExt.Algebra.NonFinitelyBasedVarietiesKourovka2Problem39Wanted

open MathlibExt.Algebra.VarietyIdentitiesShared

/-- Kourovka 2.39(c): some variety of Lie rings is not finitely based. -/
@[expose] public def nonFinitelyBasedLieRingVarietyExists : Prop :=
  ∃ (L : Type) (_ : LieRing L), ¬ LieIdentitiesFinitelyBased L

open Filter FreeLieAlgebra MvPolynomial

/-! ### A Lie ring satisfying the identities of almost all Lie rings of a sequence -/

/-- A homomorphism of Lie rings commutes with the evaluation of elements of the free Lie ring. -/
private theorem map_lift {L K : Type} [LieRing L] [LieRing K] [LieAlgebra ℤ L] [LieAlgebra ℤ K]
    (φ : L →ₗ⁅ℤ⁆ K) (a : ℕ → L) (w : FreeLieAlgebra ℤ ℕ) :
    φ (lift ℤ a w) = lift ℤ (φ ∘ a) w := by
  have h : φ.comp (lift ℤ a) = lift ℤ (φ ∘ a) := by ext; simp
  exact congr($h w)

/-- If each `f k` is an identity of `M n` for all large `n`, but no `f n` is an identity of `M n`,
then the identities of some Lie ring are not finitely based. This Lie ring is the quotient of the
free Lie ring by the ideal of the elements that are identities of `M n` for all large `n`. -/
private theorem exists_not_lieIdentitiesFinitelyBased {M : ℕ → Type} [∀ n, LieRing (M n)]
    {f : ℕ → FreeLieAlgebra ℤ ℕ} (hf : ∀ k, ∀ᶠ n in atTop, IsLieIdentity (M n) (f k))
    (hf' : ∀ n, ¬ IsLieIdentity (M n) (f n)) :
    ∃ (L : Type) (_ : LieRing L), ¬ LieIdentitiesFinitelyBased L := by
  let I : LieIdeal ℤ (FreeLieAlgebra ℤ ℕ) :=
    { carrier := {w | ∀ᶠ n in atTop, IsLieIdentity (M n) w}
      add_mem' := fun hv hw ↦ by
        filter_upwards [hv, hw] with n hv hw a
        rw [map_add, hv a, hw a, add_zero]
      zero_mem' := .of_forall fun n a ↦ map_zero _
      smul_mem' := fun c w hw ↦ by
        filter_upwards [hw] with n hw a
        rw [map_smul, hw a, smul_zero]
      lie_mem := fun hw ↦ by
        filter_upwards [hw] with n hw a
        rw [LieHom.map_lie, hw a, lie_zero] }
  have key (w : FreeLieAlgebra ℤ ℕ) :
      IsLieIdentity (FreeLieAlgebra ℤ ℕ ⧸ I) w ↔ ∀ᶠ n in atTop, IsLieIdentity (M n) w := by
    constructor
    · intro h
      have hw : I.mkQ w = lift ℤ (I.mkQ ∘ of ℤ) w := congr($(lift_comp_of I.mkQ) w).symm
      exact I.mkQ_eq_zero.1 (hw.trans (h _))
    · intro h a
      obtain ⟨b, rfl⟩ : ∃ b : ℕ → FreeLieAlgebra ℤ ℕ, I.mkQ ∘ b = a :=
        ⟨_, funext fun i ↦ (I.surjective_mkQ (a i)).choose_spec⟩
      refine (map_lift I.mkQ b w).symm.trans (I.mkQ_eq_zero.2 ?_)
      filter_upwards [h] with n hn c
      exact (map_lift _ b w).trans (hn _)
  refine ⟨FreeLieAlgebra ℤ ℕ ⧸ I, inferInstance, ?_⟩
  rintro ⟨B, hB, h⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finset B).2 fun w hw ↦ (key w).1 (hB w hw)).exists
  exact hf' n (h (M n) hn (f n) ((key _).2 (hf n)))

/-! ### Vaughan-Lee's identities in the Lie rings `V × S × Z` -/

/-- The left-normed bracket `⁅x₀, x₁, …, xₖ₊₁⁆` in the free Lie ring. -/
private noncomputable def chain : ℕ → FreeLieAlgebra ℤ ℕ
  | 0 => ⁅of ℤ 0, of ℤ 1⁆
  | k + 1 => ⁅chain k, of ℤ (k + 2)⁆

section LieRing

variable {V S Z : Type} [AddCommGroup V] [CommRing S] [CharP S 2] [AddCommGroup Z]

/-- Let `S` be a commutative ring of characteristic `2`, and let `θ : V → S` and `t : S → Z` be
additive maps such that `t` vanishes on squares. Then `V × S × Z` is a Lie ring with the bracket
`⁅(v, s, z), (v', s', z')⁆ = (0, θ v * s' + θ v' * s, t (s * s'))`. -/
private abbrev lieRing (θ : V →+ S) (t : S →+ Z) (ht : ∀ s, t (s ^ 2) = 0) :
    LieRing (V × S × Z) where
  bracket x y := (0, θ x.1 * y.2.1 + θ y.1 * x.2.1, t (x.2.1 * y.2.1))
  add_lie x y z := by
    ext
    · simp
    · simp; ring
    · simp [add_mul]
  lie_add x y z := by
    ext
    · simp
    · simp; ring
    · simp [mul_add]
  lie_self x := by simp [← sq, ht, CharTwo.add_self_eq_zero]
  leibniz_lie x y z := by
    ext
    · simp
    · simp
      linear_combination -(θ y.1 * θ z.1 * x.2.1) * CharTwo.two_eq_zero (R := S)
    · simp [← map_add]
      congr 1
      linear_combination -(θ x.1 * y.2.1 * z.2.1) * CharTwo.two_eq_zero (R := S)

/-- The element `⁅⁅x₀, x₁, …, xₖ₊₁⁆, ⁅x₀, x₁⁆⁆` is an identity of the Lie ring `lieRing θ t ht` if
and only if `t (c ^ 2 * θ v₂ * θ v₃ * ⋯ * θ vₖ₊₁) = 0` for all `v₀, v₁, …` in `V` and `s₀, s₁` in
`S`, where `c = θ v₀ * s₁ + θ v₁ * s₀`. -/
private theorem isLieIdentity_iff (θ : V →+ S) (t : S →+ Z) (ht : ∀ s, t (s ^ 2) = 0) (k : ℕ) :
    letI := lieRing θ t ht
    IsLieIdentity (V × S × Z) ⁅chain k, chain 0⁆ ↔ ∀ (v : ℕ → V) (s : ℕ → S),
      t ((θ (v 0) * s 1 + θ (v 1) * s 0) ^ 2 * ∏ i ∈ Finset.range k, θ (v (i + 2))) = 0 := by
  let := lieRing θ t ht
  have lie_def (x y : V × S × Z) :
      ⁅x, y⁆ = (0, θ x.1 * y.2.1 + θ y.1 * x.2.1, t (x.2.1 * y.2.1)) := rfl
  have h (a : ℕ → V × S × Z) (k : ℕ) : ∃ z, lift ℤ a (chain k) =
      (0, (θ (a 0).1 * (a 1).2.1 + θ (a 1).1 * (a 0).2.1) *
        ∏ i ∈ Finset.range k, θ (a (i + 2)).1, z) := by
    induction k with
    | zero => simp [chain, lie_def]
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      simp only [chain, LieHom.map_lie, hz, lift_of_apply, lie_def, map_zero, zero_mul, zero_add,
        Finset.prod_range_succ, mul_comm, mul_left_comm]
      exact ⟨_, rfl⟩
  have h' (a : ℕ → V × S × Z) : lift ℤ a ⁅chain k, chain 0⁆ = (0, 0,
      t ((θ (a 0).1 * (a 1).2.1 + θ (a 1).1 * (a 0).2.1) ^ 2 *
        ∏ i ∈ Finset.range k, θ (a (i + 2)).1)) := by
    obtain ⟨z, hz⟩ := h a k
    obtain ⟨z', hz'⟩ := h a 0
    rw [LieHom.map_lie, hz, hz', lie_def]
    simp [sq, mul_assoc, mul_comm]
  constructor
  · intro H v s
    simpa [h'] using H fun i ↦ (v i, s i, 0)
  · intro H a
    rw [h', H (fun i ↦ (a i).1) fun i ↦ (a i).2.1]
    rfl

end LieRing

/-! ### The Lie rings `Mₙ` -/

/-- The exponent of the monomial `X₀ X₁ ⋯ Xₙ`. -/
private noncomputable def expo (n : ℕ) : ℕ →₀ ℕ := ∑ i ∈ Finset.range (n + 1), Finsupp.single i 1

/-- If `w` has total degree at most `n`, then the coefficient of `X₀ X₁ ⋯ Xₙ` in `c ^ 2 * w` is
zero. -/
private theorem coeff_sq_mul {n : ℕ} (c : MvPolynomial ℕ (ZMod 2)) {w : MvPolynomial ℕ (ZMod 2)}
    (hw : w.totalDegree ≤ n) : (c ^ 2 * w).coeff (expo n) = 0 := by
  induction c using MvPolynomial.induction_on' with
  | monomial u r =>
    rw [monomial_pow, coeff_monomial_mul']
    split_ifs with h
    · have hu : u = 0 := by
        ext i
        have h₁ : 2 * u i ≤ expo n i := h i
        have h₂ : expo n i ≤ 1 := by
          simp only [expo, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
          split_ifs <;> simp
        rw [Finsupp.zero_apply]
        lia
      have hn : (expo n).degree = n + 1 := by simp [expo]
      rw [hu, smul_zero, tsub_zero, coeff_eq_zero_of_totalDegree_lt, mul_zero]
      rw [← Finsupp.degree_apply, hn]
      lia
    · rfl
  | add p q hp hq => simp [CharTwo.add_sq, add_mul, hp, hq]

/--
Some variety of Lie rings is not finitely based: there is a Lie ring such that no finite set of its
identities implies all of them in every Lie ring. This gives Kourovka Problem 2.39(c) a positive
answer, as did Vaughan-Lee (1970), whose variety of Lie algebras over a field of characteristic `2`
defined by `[[x₁, x₂], [x₃, x₄], x₅] = 0` and `[[x₁, …, xₙ], [x₁, x₂]] = 0` (`n ≥ 3`) is not
finitely based (Drensky's survey, Theorem 8.1). Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 2.39 (A. I. Mal'cev) (not read; unverified); resolution: S. I.
Adian, Math. USSR-Izv. 4 (1970), 721-739; A. Yu. Ol'shanskii, Math. USSR-Izv. 4 (1970), 381-389; A.
Ya. Belov, Sb. Math. 191 (2000), 329-340; A. V. Grishin, Fundam. Prikl. Mat. 5 (1999), 101-118; V.
V. Shchigolev, Fundam. Prikl. Mat. 5 (1999), 307-312; M. R. Vaughan-Lee, Quart. J. Math. 21 (1970),
297-308; survey: V. Drensky, Finite basis problem for varieties of algebraic systems,
arXiv:2602.18805 (2026), Kourovka Archive, Problem 2.39: positive answers to parts (a), (b) and (c)
(not read; unverified); Drensky's survey, Theorems 7.1 and 7.3 (groups: Ol'shanskii, continuum many
varieties; Adian, an independent system of laws), Theorem 8.1 (Lie algebras over a field of
characteristic 2, Vaughan-Lee) and Theorems 9.1-9.3 (associative algebras in positive
characteristic: Belov, Grishin, Shchigolev), https://arxiv.org/abs/2602.18805.
-/
public theorem nonFinitelyBasedLieRingVarietyExists_holds :
    nonFinitelyBasedLieRingVarietyExists := by
  let V := restrictTotalDegree ℕ (ZMod 2) 1
  let θ : V →+ MvPolynomial ℕ (ZMod 2) := V.subtype.toAddMonoidHom
  let t (n : ℕ) : MvPolynomial ℕ (ZMod 2) →+ ZMod 2 := coeffAddMonoidHom (expo n)
  have ht (n : ℕ) (s : MvPolynomial ℕ (ZMod 2)) : t n (s ^ 2) = 0 := by
    rw [← mul_one (s ^ 2)]
    exact coeff_sq_mul s (by simp)
  refine @exists_not_lieIdentitiesFinitelyBased (fun _ ↦ _) (fun n ↦ lieRing θ (t n) (ht n))
    (fun k ↦ ⁅chain (k + 1), chain 0⁆) (fun k ↦ ?_) fun n h ↦ ?_
  · filter_upwards [eventually_gt_atTop k] with n hkn
    refine (isLieIdentity_iff θ (t n) (ht n) (k + 1)).2 fun v s ↦ coeff_sq_mul _ ?_
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦
      (mem_restrictTotalDegree _ _ _).1 (v (i + 2)).2).trans ?_)
    simpa using hkn
  · let v : ℕ → V
      | 0 => ⟨1, by simp [V, mem_restrictTotalDegree]⟩
      | 1 => 0
      | i + 2 => ⟨X i, by simp [V, mem_restrictTotalDegree]⟩
    have h := (isLieIdentity_iff θ (t n) (ht n) (n + 1)).1 h v 1
    have hX : ∏ i ∈ Finset.range (n + 1), (X i : MvPolynomial ℕ (ZMod 2)) = monomial (expo n) 1 :=
      (monomial_sum_one _ _).symm
    simp [v, θ, t, hX, coeff_monomial] at h

end MathlibExt.Algebra.NonFinitelyBasedVarietiesKourovka2Problem39Wanted
