/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Artinian.Ring
import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace

/-!
# IA-automorphism groups of free groups are not linear (Kourovka Notebook Problem 15.10)

For every `n ≥ 3`, the group `IA(Fₙ)` of the automorphisms of the free group of rank `n` that induce
the identity on its abelianization has no faithful finite-dimensional linear representation over a
field (`iaAutLinear_refuted`). This gives a negative answer to Problem 15.10 of the Kourovka
Notebook. The module also holds the definitions `iaAut` and `iaAutLinear` used to state the result.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 15.10 (Yu. I.
Merzlyakov; V. G. Bardakov) (not read; unverified). UnsolvedMath record UM-00701098 (`KOU-15.10`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A group is called linear here if it embeds in `GLₘ(K)` for a field `K` and a natural number `m`.
Restricting to fields in `Type` loses nothing: `IA(Fₙ)` is countable, so the matrix entries of a
representation generate a countable field. The statement `iaAutLinear` asks for a single `n ≥ 3`, so
its negation concerns all of them.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.IAAutomorphismsLinearKourovka15Problem10Wanted

/-- **IA-automorphisms of a free group.** Let $F_n$ be the free group on $n$ generators, for a
natural number $n$. The subgroup $\mathrm{IA}(F_n)$ of its automorphism group consists of the
automorphisms $\varphi$ inducing the identity on the abelianization $F_n/[F_n, F_n]$: for every
$x \in F_n$, the elements $\varphi(x)$ and $x$ have the same class in $F_n/[F_n, F_n]$. -/
def iaAut (n : ℕ) : Subgroup (MulAut (FreeGroup (Fin n))) where
  carrier := {φ | ∀ x, Group.Abelianization.of (φ x) = Group.Abelianization.of x}
  one_mem' _ := rfl
  mul_mem' {φ ψ} hφ hψ x := (hφ (ψ x)).trans (hψ x)
  inv_mem' {φ} hφ x := by
    have h := hφ (φ⁻¹ x)
    simp only [MulAut.apply_inv_self] at h
    exact h.symm

/-- **Kourovka Problem 15.10 (statement): linearity of IA-automorphism groups of free groups.**
The statement that there is a natural number $n \ge 3$ for which $\mathrm{IA}(F_n)$, the group of
the automorphisms of the free group $F_n$ of rank $n$ inducing the identity on its abelianization
$F_n/[F_n, F_n]$, is linear: some homomorphism from $\mathrm{IA}(F_n)$ to a group
$\mathrm{GL}_m(K)$, with $K$ a field and $m$ a natural number, is injective. -/
def iaAutLinear : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ (K : Type) (_ : Field K) (m : ℕ)
    (ρ : iaAut n →* Matrix.GeneralLinearGroup (Fin m) K), Function.Injective ρ

open Module Polynomial

/-! ### Eigenvalues of commuting operators -/

section Eigenvalues

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The characteristic polynomial of an endomorphism preserving each summand of an internal direct
sum is the product of those of its restrictions. -/
private theorem charpoly_eq_prod_restrict [FiniteDimensional K V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ι → Submodule K V} (h : DirectSum.IsInternal N) {f : End K V}
    (hf : ∀ i, Set.MapsTo f (N i) (N i)) :
    LinearMap.charpoly f = ∏ i, LinearMap.charpoly (f.restrict (hf i)) := by
  classical
  let b := fun i ↦ finBasis K (N i)
  let o : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [← LinearMap.charpoly_toMatrix f (h.collectedBasis b),
    LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' h h b b hf, Matrix.charpoly,
    (Matrix.blockTriangular_blockDiagonal' _).charmatrix.det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e : Fin (finrank K (N i)) ≃ {a : Σ i, Fin (finrank K (N i)) // a.1 = i} :=
    { toFun := fun a ↦ ⟨⟨i, a⟩, rfl⟩
      invFun := fun a ↦ Fin.cast (by rw [a.2]) a.1.2
      left_inv := fun a ↦ rfl
      right_inv := by rintro ⟨⟨j, a⟩, rfl⟩; rfl }
  rw [← LinearMap.charpoly_toMatrix (f.restrict (hf i)) (b i), Matrix.charpoly,
    ← Matrix.charmatrix_toSquareBlock, ← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext a c : 2
  by_cases hac : a = c <;> simp [Matrix.toSquareBlock_def, hac, e]

/-- If `f` and `g` commute and `g - b` is nilpotent, then the generalised eigenspace of `f` for `a`
lies in that of `f * g` for `b * a`. -/
private theorem maxGenEigenspace_le_mul {f g : End K V} (hfg : Commute f g) {b : K}
    (hg : IsNilpotent (g - algebraMap K (End K V) b)) (a : K) :
    f.maxGenEigenspace a ≤ (f * g).maxGenEigenspace (b * a) := by
  intro v hv
  obtain ⟨l, hl⟩ := hg
  have h1 : v ∈ (b • f).maxGenEigenspace (b * a) := End.genEigenspace_le_smul f a b ⊤ hv
  have hc : Commute f (g - algebraMap K (End K V) b) :=
    hfg.sub_right (Algebra.commute_algebraMap_right b f)
  have h2 : v ∈ (f * (g - algebraMap K (End K V) b)).maxGenEigenspace 0 := by
    rw [End.mem_maxGenEigenspace]
    exact ⟨l, by simp [hc.mul_pow, hl]⟩
  have h3 := End.genEigenspace_inf_le_add (b • f) (f * (g - algebraMap K (End K V) b)) (b * a) 0
    ⊤ ⊤ (((Commute.refl f).mul_right hc).smul_left b) ⟨h1, h2⟩
  have h4 : b • f + f * (g - algebraMap K (End K V) b) = f * g := by
    rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, add_sub_cancel]
  rwa [h4, add_zero] at h3

/-- If `f` and `g` commute and `g - b` is nilpotent with `b ≠ 0`, then the eigenvalues of `f * g`,
counted with multiplicity, are those of `f` multiplied by `b`. -/
private theorem roots_charpoly_mul [FiniteDimensional K V] [IsAlgClosed K] {f g : End K V}
    (hfg : Commute f g) {b : K} (hb : b ≠ 0) (hg : IsNilpotent (g - algebraMap K (End K V) b)) :
    (LinearMap.charpoly (f * g)).roots = (LinearMap.charpoly f).roots.map (b * ·) := by
  classical
  refine (Multiset.eq_of_le_of_card_le ?_ ?_).symm
  · rw [Multiset.le_iff_count]
    intro c
    obtain ⟨a, rfl⟩ : ∃ a, c = b * a := ⟨b⁻¹ * c, by field_simp⟩
    rw [Multiset.count_map_eq_count' (b * ·) _ (mul_right_injective₀ hb), count_roots, count_roots,
      ← LinearMap.finrank_maxGenEigenspace_eq, ← LinearMap.finrank_maxGenEigenspace_eq]
    exact Submodule.finrank_mono (maxGenEigenspace_le_mul hfg hg a)
  · rw [Multiset.card_map, splits_iff_card_roots.mp (IsAlgClosed.splits (LinearMap.charpoly f)),
      LinearMap.charpoly_natDegree, ← LinearMap.charpoly_natDegree (f * g)]
    exact card_roots' _

/-- Suppose that `A` and `B` commute, that `B` is invertible, that `A * B` and `B` have the same
characteristic polynomial and that `A` has determinant one on each generalised eigenspace of `B`.
Then a function to the rationals that turns products of nonzero elements into sums vanishes at every
eigenvalue of `A`. -/
private theorem log_eigenvalue_eq_zero [FiniteDimensional K V] [IsAlgClosed K] {A B : End K V}
    (hAB : Commute A B) (hB : IsUnit B)
    (hchar : LinearMap.charpoly (A * B) = LinearMap.charpoly B)
    (hdet : ∀ b, LinearMap.det (A.restrict (End.mapsTo_maxGenEigenspace_of_comm hAB.symm b)) = 1)
    (L : K → ℚ) (hL : ∀ x y, x ≠ 0 → y ≠ 0 → L (x * y) = L x + L y) :
    ∀ a ∈ (LinearMap.charpoly A).roots, L a = 0 := by
  classical
  let ι := {b : K // B.maxGenEigenspace b ≠ ⊥}
  have : Fintype ι :=
    (WellFoundedGT.finite_ne_bot_of_iSupIndep B.independent_maxGenEigenspace).fintype
  have hint : DirectSum.IsInternal fun b : ι ↦ B.maxGenEigenspace b :=
    DirectSum.isInternal_ne_bot_iff.mpr <|
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        B.independent_maxGenEigenspace B.iSup_maxGenEigenspace_eq_top
  have hsum (f : End K V)
      (hf : ∀ b : ι, Set.MapsTo f (B.maxGenEigenspace b) (B.maxGenEigenspace b)) :
      ((LinearMap.charpoly f).roots.map fun x ↦ L x ^ 2).sum =
        ∑ b, ((LinearMap.charpoly (f.restrict (hf b))).roots.map fun x ↦ L x ^ 2).sum := by
    rw [charpoly_eq_prod_restrict hint hf, roots_prod, Multiset.map_bind, Multiset.sum_bind]
    · rfl
    · exact Finset.prod_ne_zero_iff.mpr fun b _ ↦ (LinearMap.charpoly_monic _).ne_zero
  have hA' (b : ι) := End.mapsTo_maxGenEigenspace_of_comm hAB.symm (b : K)
  have hB' (b : ι) := End.mapsTo_maxGenEigenspace_of_comm (Commute.refl B) (b : K)
  have hAB' (b : ι) :=
    End.mapsTo_maxGenEigenspace_of_comm (hAB.symm.mul_right (Commute.refl B)) (b : K)
  have hL1 : L 1 = 0 := by simpa using hL 1 1 one_ne_zero one_ne_zero
  have key (b : ι) :
      ((LinearMap.charpoly ((A * B).restrict (hAB' b))).roots.map fun x ↦ L x ^ 2).sum =
        ((LinearMap.charpoly (A.restrict (hA' b))).roots.map fun x ↦ L x ^ 2).sum +
          ((LinearMap.charpoly (B.restrict (hB' b))).roots.map fun x ↦ L x ^ 2).sum := by
    have hb : (b : K) ≠ 0 := by
      intro hb
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp b.2
      obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp hv
      rw [hb, zero_smul, sub_zero] at hk
      exact hv0 (((End.isUnit_iff _).mp (hB.pow k)).injective (by rw [hk, map_zero]))
    have hnil : IsNilpotent (B.restrict (hB' b) - algebraMap K (End K _) (b : K)) :=
      End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap B b
    have hcomm : Commute (A.restrict (hA' b)) (B.restrict (hB' b)) :=
      LinearMap.restrict_commute hAB _ _
    have hAB₁ : (A * B).restrict (hAB' b) = A.restrict (hA' b) * B.restrict (hB' b) := rfl
    have hprod : (LinearMap.charpoly (A.restrict (hA' b))).roots.prod = 1 := by
      rw [← End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), hdet]
    have hB₁ : (LinearMap.charpoly (B.restrict (hB' b))).roots =
        Multiset.replicate (LinearMap.charpoly (A.restrict (hA' b))).roots.card (b : K) := by
      have := roots_charpoly_mul (Commute.one_left (B.restrict (hB' b))) hb hnil
      rw [one_mul] at this
      rw [this, splits_iff_card_roots.mp (IsAlgClosed.splits _), LinearMap.charpoly_natDegree,
        LinearMap.charpoly_one, ← C_1, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton,
        Multiset.map_replicate, mul_one]
    have hmul (s : Multiset K) (hs : (0 : K) ∉ s) : (s.map fun a ↦ L (b * a) ^ 2).sum =
        (s.map fun a ↦ L a ^ 2).sum + 2 * L b * L s.prod + s.card * L b ^ 2 := by
      induction s using Multiset.induction with
      | empty => simp [hL1]
      | cons a s ih =>
        rw [Multiset.mem_cons, not_or] at hs
        have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero hs.2
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Multiset.card_cons,
          ih hs.2, hL _ _ hb (Ne.symm hs.1), hL _ _ (Ne.symm hs.1) hs0]
        push_cast
        ring
    rw [hAB₁, roots_charpoly_mul hcomm hb hnil, Multiset.map_map, hB₁]
    have h0 : (0 : K) ∉ (LinearMap.charpoly (A.restrict (hA' b))).roots := fun h ↦
      one_ne_zero (hprod.symm.trans (Multiset.prod_eq_zero h))
    simpa [hprod, hL1] using hmul _ h0
  have h0 : ((LinearMap.charpoly A).roots.map fun x ↦ L x ^ 2).sum = 0 := by
    have h1 := hsum (A * B) hAB'
    rw [Finset.sum_congr rfl fun b _ ↦ key b, Finset.sum_add_distrib, ← hsum A hA', ← hsum B hB',
      hchar] at h1
    linarith
  intro a ha
  have := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
    positivity) h0 _ (Multiset.mem_map_of_mem _ ha)
  simpa using this

/-- A nonzero element of a field is a root of unity if every function to the rationals that turns
products of nonzero elements into sums vanishes at it. -/
private theorem isOfFinOrder_of_log_eq_zero {a : K} (ha : a ≠ 0)
    (h : ∀ L : K → ℚ, (∀ x y, x ≠ 0 → y ≠ 0 → L (x * y) = L x + L y) → L a = 0) :
    IsOfFinOrder a := by
  classical
  by_contra hfin
  have hu : ¬ IsOfFinOrder (Units.mk0 a ha) := fun hu ↦
    hfin (by simpa using (Units.isOfFinOrder_val (u := Units.mk0 a ha)).mpr hu)
  obtain ⟨l, hl⟩ := (Baer.of_divisible ℚ).extension_property_addMonoidHom
    (zmultiplesHom (Additive Kˣ) (Additive.ofMul (Units.mk0 a ha)))
    (injective_zpow_iff_not_isOfFinOrder.mpr hu) (Int.castAddHom ℚ)
  have h1 := h (fun x ↦ if hx : x = 0 then 0 else l (Additive.ofMul (Units.mk0 x hx)))
    fun x y hx hy ↦ by simp [hx, hy, Units.mk0_mul]
  have h2 := DFunLike.congr_fun hl 1
  simp only [ha, dite_false] at h1
  simp [h1] at h2

/-- If a representation commutes with an operator `B`, then the elements of the commutator subgroup
act with determinant one on each generalised eigenspace of `B`. -/
private theorem det_restrict_eq_one {G : Type*} [Group G] (α : G →* End K V) {B : End K V}
    (hB : ∀ h, Commute (α h) B) {g : G} (hg : g ∈ commutator G) (b : K) :
    LinearMap.det ((α g).restrict (End.mapsTo_maxGenEigenspace_of_comm (hB g).symm b)) = 1 := by
  let φ : G →* K :=
    { toFun := fun h ↦
        LinearMap.det ((α h).restrict (End.mapsTo_maxGenEigenspace_of_comm (hB h).symm b))
      map_one' := by
        convert! map_one LinearMap.det using 2
        ext x
        simp
      map_mul' := fun x y ↦ by
        rw [← map_mul]
        congr 1
        ext v
        exact congrArg (fun f : End K V ↦ f v) (map_mul α x y) }
  have h : g ∈ φ.toHomUnits.ker := Group.Abelianization.commutator_le_ker _ hg
  exact congrArg Units.val (MonoidHom.mem_ker.mp h)

/-- Let `α` be a representation commuting with an invertible operator `B`. If `g` is in the
commutator subgroup and `α g * B` and `B` have the same characteristic polynomial, then every
eigenvalue of `α g` is a root of unity. -/
private theorem isOfFinOrder_of_mem_roots [FiniteDimensional K V] [IsAlgClosed K] {G : Type*}
    [Group G] (α : G →* End K V) {B : End K V} (hBu : IsUnit B) (hB : ∀ h, Commute (α h) B) {g : G}
    (hg : g ∈ commutator G) (hchar : LinearMap.charpoly (α g * B) = LinearMap.charpoly B) :
    ∀ a ∈ (LinearMap.charpoly (α g)).roots, IsOfFinOrder a := by
  intro a ha
  refine isOfFinOrder_of_log_eq_zero ?_ fun L hL ↦ log_eigenvalue_eq_zero (hB g) hBu hchar
    (det_restrict_eq_one α hB hg) L hL a ha
  rintro rfl
  have h1 := End.det_eq_prod_roots_charpoly_of_splits
    (IsAlgClosed.splits (LinearMap.charpoly (α g)))
  rw [Multiset.prod_eq_zero ha] at h1
  exact (((Group.isUnit g).map α).map LinearMap.det).ne_zero h1

/-- An operator whose eigenvalues are roots of unity has a positive power `P` with `P - 1`
nilpotent. -/
private theorem exists_pow_sub_one_isNilpotent [FiniteDimensional K V] [IsAlgClosed K]
    {A : End K V} (hA : ∀ a ∈ (LinearMap.charpoly A).roots, IsOfFinOrder a) :
    ∃ k, 0 < k ∧ IsNilpotent (A ^ k - 1) := by
  have hk (s : Multiset K) (hs : ∀ a ∈ s, IsOfFinOrder a) :
      ∃ k, 0 < k ∧ (s.map fun a ↦ X - C a).prod ∣ (X ^ k - 1) ^ s.card := by
    refine ⟨(s.map orderOf).prod, Nat.pos_of_ne_zero fun h ↦ ?_, ?_⟩
    · obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
      exact (hs a ha).orderOf_pos.ne' h0
    · have h1 : ∀ a ∈ s, a ^ (s.map orderOf).prod = 1 := fun a ha ↦
        orderOf_dvd_iff_pow_eq_one.mp (Multiset.dvd_prod (Multiset.mem_map_of_mem _ ha))
      generalize (s.map orderOf).prod = k at h1
      clear hs
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_dvd_mul (dvd_iff_isRoot.mpr (by simp [h1 a (Multiset.mem_cons_self a s)]))
          (ih fun b hb ↦ h1 b (Multiset.mem_cons_of_mem hb))
  obtain ⟨k, hk0, hk⟩ := hk _ hA
  refine ⟨k, hk0, (LinearMap.charpoly A).roots.card, ?_⟩
  rw [← (IsAlgClosed.splits (LinearMap.charpoly A)).eq_prod_roots_of_monic
    (LinearMap.charpoly_monic A)] at hk
  obtain ⟨q, hq⟩ := hk
  simpa [LinearMap.aeval_self_charpoly] using congrArg (aeval A) hq

/-- Over a field of characteristic `p`, an operator `A` for which some `A ^ k - 1` with `k > 0` is
nilpotent has finite order. -/
private theorem exists_pow_eq_one {p : ℕ} [Fact p.Prime] [CharP K p] {A : End K V} {k : ℕ}
    (hk : 0 < k) (hA : IsNilpotent (A ^ k - 1)) : ∃ l, 0 < l ∧ A ^ l = 1 := by
  obtain ⟨n, hn⟩ := hA
  refine ⟨k * p ^ n, Nat.mul_pos hk (pow_pos (Fact.out : p.Prime).pos n), ?_⟩
  have h1 : ((X : K[X]) ^ k - 1) ^ p ^ n = X ^ (k * p ^ n) - 1 := by
    rw [sub_pow_char_pow, one_pow, pow_mul]
  have h2 : (A ^ k - 1) ^ p ^ n = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hn
  have h3 := congrArg (aeval A) h1
  simp only [map_pow, map_sub, aeval_X, map_one, h2] at h3
  exact sub_eq_zero.mp h3.symm

end Eigenvalues

/-! ### Bounded sequences of sums of roots of unity -/

section Bounded

variable {K : Type*} [Field K] [CharZero K]

/-- A sum of `m` roots of unity is algebraic over the rationals, and an embedding of the algebraic
elements into the complex numbers sends it to a number of modulus at most `m`. -/
private theorem exists_lift_sum (φ : algebraicClosure ℚ K →ₐ[ℚ] ℂ) (s : Multiset K)
    (hs : ∀ a ∈ s, IsOfFinOrder a) :
    ∃ y : algebraicClosure ℚ K, (y : K) = s.sum ∧ ‖φ y‖ ≤ s.card := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨y, hy, hy'⟩ := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    obtain ⟨k, hk, hak⟩ := isOfFinOrder_iff_pow_eq_one.mp (hs a (Multiset.mem_cons_self a s))
    have ha : a ∈ algebraicClosure ℚ K := mem_algebraicClosure_iff.mpr
      (IsIntegral.of_pow hk (hak ▸ isIntegral_one)).isAlgebraic
    refine ⟨⟨a, ha⟩ + y, by simp [hy], ?_⟩
    have h1 : ‖φ ⟨a, ha⟩‖ = 1 := by
      refine Complex.norm_eq_one_of_pow_eq_one (n := k) ?_ hk.ne'
      rw [← map_pow, show (⟨a, ha⟩ : algebraicClosure ℚ K) ^ k = 1 from
        Subtype.ext (by simpa using hak), map_one]
    rw [map_add, Multiset.card_cons]
    push_cast
    linarith [norm_add_le (φ ⟨a, ha⟩) (φ y)]

/-- A sequence of algebraic elements whose images under an embedding into the complex numbers are
bounded is constant if one of its iterated differences vanishes. -/
private theorem fwdDiff_eq_zero_of_bounded (φ : algebraicClosure ℚ K →ₐ[ℚ] ℂ) (m : ℕ) (g : ℕ → K)
    (C : ℝ) (hg : ∀ a, ∃ y : algebraicClosure ℚ K, (y : K) = g a ∧ ‖φ y‖ ≤ C)
    (hm : (fwdDiff 1)^[m + 1] g = 0) : fwdDiff 1 g = 0 := by
  induction m generalizing g C with
  | zero => simpa using hm
  | succ m ih =>
    choose y hy hyC using hg
    have h1 : fwdDiff 1 (fwdDiff 1 g) = 0 := by
      refine ih (fwdDiff 1 g) (C + C) (fun a ↦ ⟨y (a + 1) - y a, by simp [fwdDiff, hy], ?_⟩) hm
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hyC _) (hyC _))
    have h2 (a : ℕ) : g (a + 1) - g a = g 1 - g 0 := by
      induction a with
      | zero => rfl
      | succ a iha => rw [← iha]; exact sub_eq_zero.mp (congrFun h1 a)
    have h3 (a : ℕ) : y a = y 0 + a * (y 1 - y 0) := by
      induction a with
      | zero => simp
      | succ a iha =>
        refine Subtype.ext ?_
        have := congrArg (Subtype.val : algebraicClosure ℚ K → K) iha
        push_cast [hy] at this ⊢
        linear_combination this + h2 a
    have h4 : φ (y 1 - y 0) = 0 := by
      by_contra hc
      obtain ⟨a, ha⟩ := exists_nat_gt ((C + C) / ‖φ (y 1 - y 0)‖)
      rw [div_lt_iff₀ (norm_pos_iff.mpr hc)] at ha
      have h5 : (a : ℂ) * φ (y 1 - y 0) = φ (y a) - φ (y 0) := by
        rw [h3 a]
        simp
      have h6 : ‖(a : ℂ) * φ (y 1 - y 0)‖ ≤ C + C := by
        rw [h5]
        exact (norm_sub_le _ _).trans (add_le_add (hyC _) (hyC _))
      rw [norm_mul, Complex.norm_natCast] at h6
      linarith
    have h5 : g 1 - g 0 = 0 := by
      rw [← hy, ← hy, ← AddSubgroupClass.coe_sub, (map_eq_zero φ).mp h4]
      rfl
    ext a
    exact (h2 a).trans h5

/-- In characteristic zero, if `U - 1` is nilpotent and every eigenvalue of every `U ^ a * M` is a
root of unity, then `(U - 1) * M` has trace zero. -/
private theorem trace_sub_one_mul_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [IsAlgClosed K] {U M : End K V} (hU : IsNilpotent (U - 1))
    (h : ∀ a : ℕ, ∀ x ∈ (LinearMap.charpoly (U ^ a * M)).roots, IsOfFinOrder x) :
    LinearMap.trace K V ((U - 1) * M) = 0 := by
  obtain ⟨m, hm⟩ := hU
  let φ : algebraicClosure ℚ K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hiter (j : ℕ) : (fwdDiff 1)^[j] (fun a ↦ LinearMap.trace K V (U ^ a * M)) =
      fun a ↦ LinearMap.trace K V ((U - 1) ^ j * (U ^ a * M)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      ext a
      rw [fwdDiff, ← map_sub]
      congr 1
      rw [pow_succ' U a, pow_succ (U - 1) j]
      noncomm_ring
  have h1 := fwdDiff_eq_zero_of_bounded φ m (fun a ↦ LinearMap.trace K V (U ^ a * M))
    (finrank K V)
    (fun a ↦ by
      obtain ⟨y, hy, hy'⟩ := exists_lift_sum φ _ (h a)
      refine ⟨y, hy.trans
        (End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)).symm, ?_⟩
      rwa [splits_iff_card_roots.mp (IsAlgClosed.splits _), LinearMap.charpoly_natDegree] at hy')
    (by
      rw [Function.iterate_succ_apply', hiter, hm]
      ext a
      simp [fwdDiff])
  simpa using congrFun ((hiter 1).symm.trans h1) 0

end Bounded

/-! ### Nil ideals and iterated commutators -/

section Nil

/-- In characteristic zero, an operator all of whose positive powers have trace zero is
nilpotent. -/
private theorem isNilpotent_of_trace_pow_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [IsAlgClosed K] [CharZero K] {x : End K V}
    (hx : ∀ n, LinearMap.trace K V (x ^ (n + 1)) = 0) : IsNilpotent x := by
  classical
  have h1 (q : K[X]) : ((LinearMap.charpoly x).roots.map fun a ↦ a * q.eval a).sum = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add, mul_add, Multiset.sum_map_add, hp, hq, add_zero]
    | monomial n c =>
      have := LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow K x (n + 1)
      rw [Algebra.algebraMap_self, Polynomial.map_id, hx, map_zero] at this
      calc _ = ((LinearMap.charpoly x).roots.map fun a ↦ c * a ^ (n + 1)).sum := by
            congr 1
            refine Multiset.map_congr rfl fun a _ ↦ ?_
            rw [eval_monomial]
            ring
        _ = 0 := by rw [Multiset.sum_map_mul_left, this, mul_zero]
  have h2 : ∀ a ∈ (LinearMap.charpoly x).roots, a = 0 := by
    intro a ha
    by_contra ha0
    have h3 := h1 (∏ b ∈ (LinearMap.charpoly x).roots.toFinset.erase a, (X - C b))
    rw [Multiset.sum_map_eq_nsmul_single a, nsmul_eq_mul] at h3
    · simp only [mul_eq_zero, Nat.cast_eq_zero, ha0, eval_prod, Finset.prod_eq_zero_iff,
        Finset.mem_erase, eval_sub, eval_X, eval_C, false_or] at h3
      rcases h3 with h3 | ⟨b, ⟨hb, -⟩, hab⟩
      · exact (Multiset.count_pos.mpr ha).ne' h3
      · exact hb (sub_eq_zero.mp hab).symm
    · intro b hb hbx
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb, Multiset.mem_toFinset.mpr hbx⟩),
        mul_zero]
      simp
  rw [LinearMap.isNilpotent_iff_charpoly,
    (IsAlgClosed.splits (LinearMap.charpoly x)).eq_prod_roots_of_monic (LinearMap.charpoly_monic x),
    Multiset.eq_replicate_card.mpr h2, splits_iff_card_roots.mp (IsAlgClosed.splits _),
    LinearMap.charpoly_natDegree]
  simp

variable {A : Type*} [Ring A]

/-- A left ideal of nilpotent elements in an Artinian ring is nilpotent. -/
private theorem exists_pow_eq_bot [IsArtinianRing A] (J : Ideal A) (hJ : ∀ x ∈ J, IsNilpotent x) :
    ∃ n, J ^ n = ⊥ := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson A
  refine ⟨n, le_bot_iff.mp ((Ideal.pow_right_mono (fun x hx ↦ ?_) n).trans hn.le)⟩
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨z, hz⟩ := (hJ _ (J.mul_mem_left y hx)).isUnit_add_one.exists_left_inv
  refine ⟨z, ?_⟩
  rw [Submodule.mem_bot, mul_assoc, ← mul_add_one, hz, sub_self]

/-- If a homomorphism from a group to the multiplicative monoid of a ring is trivial modulo a
two-sided ideal `J` at `w` and `v`, then it is trivial modulo `J ^ (n + 1)` at the `n`-th iterated
commutator of `w` with `v`. -/
private theorem map_iterate_commutator_sub_one_mem {D : Type*} [Group D] (β : D →* A) (J : Ideal A)
    [J.IsTwoSided] {w v : D} (hw : β w - 1 ∈ J) (hv : β v - 1 ∈ J) (n : ℕ) :
    β ((fun g ↦ g * v * g⁻¹ * v⁻¹)^[n] w) - 1 ∈ J ^ (n + 1) := by
  induction n with
  | zero => simpa [Submodule.pow_one] using hw
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set g := (fun g ↦ g * v * g⁻¹ * v⁻¹)^[n] w
    have h1 : β (g * v * g⁻¹ * v⁻¹) - 1 =
        ((β g - 1) * (β v - 1) - (β v - 1) * (β g - 1)) * β (g⁻¹ * v⁻¹) := by
      calc _ = β g * β v * β (g⁻¹ * v⁻¹) - β v * β g * β (g⁻¹ * v⁻¹) := by
            rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_one β]
            congr 2 <;> group
        _ = _ := by noncomm_ring
    rw [h1]
    refine Ideal.mul_mem_right _ _ (sub_mem ?_ ?_)
    · rw [Submodule.pow_succ]
      exact Ideal.mul_mem_mul ih hv
    · rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hv ih

end Nil

/-! ### A criterion for a representation not to be faithful -/

/-- Let `α` be a finite-dimensional representation of a group `G` over an algebraically closed
field. Suppose that for every `g` in the commutator subgroup there is an invertible operator `B`
commuting with the image of `α` such that `α g * B` and `B` have the same characteristic polynomial.
Then every `g` in the commutator subgroup has a power `u = g ^ k` with `k > 0` such that, for every
`h`, some iterated commutator of `h * u * h⁻¹` with `u` is in the kernel of `α`. -/
private theorem exists_iterate_commutator_map_eq_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [IsAlgClosed K] {G : Type*} [Group G] (α : G →* End K V)
    (hα : ∀ g ∈ commutator G, ∃ B : End K V, IsUnit B ∧ (∀ h, Commute (α h) B) ∧
      LinearMap.charpoly (α g * B) = LinearMap.charpoly B) {g : G} (hg : g ∈ commutator G) :
    ∃ k, 0 < k ∧ ∀ h : G, ∃ n,
      α ((fun x ↦ x * g ^ k * x⁻¹ * (g ^ k)⁻¹)^[n] (h * g ^ k * h⁻¹)) = 1 := by
  have hroots : ∀ g ∈ commutator G, ∀ a ∈ (LinearMap.charpoly (α g)).roots, IsOfFinOrder a := by
    intro g hg
    obtain ⟨B, hBu, hB, hchar⟩ := hα g hg
    exact isOfFinOrder_of_mem_roots α hBu hB hg hchar
  obtain ⟨k, hk, hnil⟩ := exists_pow_sub_one_isNilpotent (hroots g hg)
  rcases CharP.exists' K with hchar | ⟨p, hp, hchar⟩
  · refine ⟨k, hk, fun h ↦ ?_⟩
    let D : Subgroup G := commutator G
    let A : Subalgebra K (End K V) := Algebra.adjoin K (D.toSubmonoid.map α : Set (End K V))
    have hAmem (d : D) : α d ∈ A := Algebra.subset_adjoin ⟨d, d.2, rfl⟩
    let β : D →* A := (α.comp D.subtype).codRestrict A hAmem
    have htr {w : G} (hw : w ∈ D) (hwn : IsNilpotent (α w - 1)) (x : A) :
        LinearMap.trace K V ((α w - 1) * x) = 0 := by
      obtain ⟨x, hx⟩ := x
      have hx' : x ∈ Submodule.span K (D.toSubmonoid.map α : Set (End K V)) := by
        rw [← Submonoid.closure_eq (D.toSubmonoid.map α), ← Algebra.adjoin_eq_span]
        exact hx
      change LinearMap.trace K V ((α w - 1) * x) = 0
      clear hx
      induction hx' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨d, hd, rfl⟩ := hx
        refine trace_sub_one_mul_eq_zero hwn fun a ↦ ?_
        rw [← map_pow, ← map_mul]
        exact hroots _ (mul_mem (pow_mem hw a) hd)
      | zero => simp
      | add x y _ _ hx hy => simp only [mul_add, map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
    let J : Ideal A :=
      { carrier := {x | ∀ y : A, LinearMap.trace K V (x * y : End K V) = 0}
        add_mem' := fun {x y} hx hy z ↦ by
          have := congrArg₂ (· + ·) (hx z) (hy z)
          simpa [add_mul] using this
        zero_mem' := fun y ↦ by simp
        smul_mem' := fun c x hx y ↦ by
          have := hx (y * c)
          rw [smul_eq_mul, MulMemClass.coe_mul, mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
          simpa using this }
    have : J.IsTwoSided := ⟨fun b hx y ↦ by simpa [mul_assoc] using hx (b * y)⟩
    have : IsArtinianRing A := IsArtinianRing.of_finite K A
    obtain ⟨n, hn⟩ := exists_pow_eq_bot J fun x hx ↦ by
      obtain ⟨m, hm⟩ := isNilpotent_of_trace_pow_eq_zero (x := (x : End K V)) fun n ↦ by
        simpa [pow_succ'] using hx (x ^ n)
      exact ⟨m, Subtype.ext (by simpa using hm)⟩
    have hgk : g ^ k ∈ D := pow_mem hg k
    have hhk : h * g ^ k * h⁻¹ ∈ D := (inferInstance : D.Normal).conj_mem _ hgk h
    have h1 := map_iterate_commutator_sub_one_mem β J (w := ⟨_, hhk⟩) (v := ⟨_, hgk⟩)
      (fun y ↦ htr hhk (by
        obtain ⟨m, hm⟩ := hnil
        have h2 : α (h * g ^ k * h⁻¹) - 1 =
            α.toHomUnits h * (α g ^ k - 1) * ((α.toHomUnits h)⁻¹ : (End K V)ˣ) := by
          rw [mul_sub, sub_mul, mul_one, Units.mul_inv, ← map_inv, MonoidHom.coe_toHomUnits,
            MonoidHom.coe_toHomUnits, map_mul, map_mul, map_pow]
        exact ⟨m, by rw [h2, Units.conj_pow, hm, mul_zero, zero_mul]⟩) y)
      (fun y ↦ htr hgk (by rwa [map_pow]) y) n
    refine ⟨n, ?_⟩
    have h2 := Ideal.pow_le_pow_right n.le_succ h1
    rw [hn, Submodule.mem_bot, sub_eq_zero] at h2
    have h3 := (Function.Semiconj.iterate_right (f := D.subtype)
      (ga := fun x ↦ x * ⟨_, hgk⟩ * x⁻¹ * ⟨_, hgk⟩⁻¹)
      (gb := fun x ↦ x * g ^ k * x⁻¹ * (g ^ k)⁻¹) (fun x ↦ rfl) n) ⟨_, hhk⟩
    exact (congrArg α h3.symm).trans (congrArg Subtype.val h2)
  · obtain ⟨l, hl, hgl⟩ := exists_pow_eq_one (p := p) hk hnil
    refine ⟨l, hl, fun h ↦ ⟨0, ?_⟩⟩
    rw [Function.iterate_zero_apply, map_mul, map_mul, map_pow, hgl, mul_one, ← map_mul,
      mul_inv_cancel, map_one]

/-! ### Iterated commutators in the free group of rank two -/

section RankTwo

/-- The commutator of the two generators of the free group of rank two. -/
private def gensComm : FreeGroup (Fin 2) := .of 0 * .of 1 * (.of 0)⁻¹ * (.of 1)⁻¹

/-- A homomorphism from the free group of rank two to `SL₂(ℤ)`. -/
private def modularRep : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  FreeGroup.lift ![.mk !![3, 1; -1, 0] (by simp), .mk !![2, 1; 1, 1] (by simp)]

/-- The images of the powers of the commutator of the generators are upper triangular with equal
diagonal entries. -/
private theorem modularRep_gensComm_pow (k : ℕ) :
    (modularRep (gensComm ^ k) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(-1) ^ k, -(6 * (k : ℤ) * (-1) ^ k); 0, (-1) ^ k] := by
  have h : (modularRep gensComm : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 6; 0, -1] := by
    simp [modularRep, gensComm, Matrix.adjugate_fin_two]
  rw [map_pow, Matrix.SpecialLinearGroup.coe_pow, h]
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

variable {U : Matrix.SpecialLinearGroup (Fin 2) ℤ}

/-- The lower left entry of a conjugate of an upper triangular matrix with equal diagonal
entries. -/
private theorem conj_lower_left (h0 : U 1 0 = 0) (h1 : U 0 0 = U 1 1)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (M * U * M⁻¹) 1 0 = -(U 0 1 * M 1 0 ^ 2) := by
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, h0, h1]
  ring

/-- The lower left entry of a commutator with an upper triangular matrix with equal diagonal
entries. -/
private theorem commutator_lower_left (h0 : U 1 0 = 0) (h1 : U 0 0 = U 1 1)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (M * U * M⁻¹ * U⁻¹) 1 0 = -(U 1 1 * U 0 1 * M 1 0 ^ 2) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, conj_lower_left h0 h1]
  simp [Matrix.adjugate_fin_two, h0]
  ring

/-- If `U` is upper triangular with equal diagonal entries and nonzero upper right entry, and `M` is
not upper triangular, then no iterated commutator of `M * U * M⁻¹` with `U` is upper triangular. -/
private theorem iterate_lower_left_ne_zero (h0 : U 1 0 = 0) (h1 : U 0 0 = U 1 1) (h2 : U 0 1 ≠ 0)
    {M : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hM : M 1 0 ≠ 0) (n : ℕ) :
    ((fun x ↦ x * U * x⁻¹ * U⁻¹)^[n] (M * U * M⁻¹)) 1 0 ≠ 0 := by
  have h3 : U 1 1 ≠ 0 := by
    intro h
    have := U.det_coe
    rw [Matrix.det_fin_two, h0, h] at this
    simp at this
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, conj_lower_left h0 h1]
    exact neg_ne_zero.mpr (mul_ne_zero h2 (pow_ne_zero 2 hM))
  | succ n ih =>
    rw [Function.iterate_succ_apply', commutator_lower_left h0 h1]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h3 h2) (pow_ne_zero 2 ih))

/-- Let `u` be a positive power of the commutator of the two generators of the free group of rank
two. No iterated commutator with `u` of the conjugate of `u` by the first generator is trivial. -/
private theorem iterate_commutator_ne_one {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (fun x ↦ x * gensComm ^ k * x⁻¹ * (gensComm ^ k)⁻¹)^[n]
      (.of 0 * gensComm ^ k * (.of 0)⁻¹) ≠ 1 := by
  intro h
  have h1 := (Function.Semiconj.iterate_right (f := modularRep)
    (ga := fun x ↦ x * gensComm ^ k * x⁻¹ * (gensComm ^ k)⁻¹)
    (gb := fun x ↦ x * modularRep (gensComm ^ k) * x⁻¹ * (modularRep (gensComm ^ k))⁻¹)
    (fun x ↦ by simp only [map_mul, map_inv]) n) (.of 0 * gensComm ^ k * (.of 0)⁻¹)
  rw [h, map_one, map_mul, map_mul, map_inv] at h1
  have h2 := modularRep_gensComm_pow k
  refine iterate_lower_left_ne_zero (U := modularRep (gensComm ^ k)) (M := modularRep (.of 0))
    (by rw [h2]; simp) (by rw [h2]; simp) (by rw [h2]; simp [hk.ne']) (by simp [modularRep]) n ?_
  rw [← h1]
  simp

end RankTwo

/-! ### Some IA-automorphisms -/

section Automorphisms

variable {n : ℕ} (a b c : Fin n)

/-- The homomorphism from the free group of rank two sending its generators to the generators `a`
and `b`. -/
private def incl : FreeGroup (Fin 2) →* FreeGroup (Fin n) :=
  FreeGroup.lift ![.of a, .of b]

/-- The endomorphism that multiplies the generator `c` on the right by the image of `w` and fixes
the other generators. -/
private def transvEnd (w : FreeGroup (Fin 2)) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Function.update .of c (.of c * incl a b w))

variable {a b c}

private theorem incl_injective (hab : a ≠ b) : Function.Injective (incl a b) := by
  have h : (FreeGroup.lift fun i ↦ if i = a then .of 0 else .of 1).comp (incl a b) =
      MonoidHom.id (FreeGroup (Fin 2)) := by
    ext i
    fin_cases i <;> simp [incl, hab.symm]
  exact Function.LeftInverse.injective (DFunLike.congr_fun h)

private theorem transvEnd_incl (hac : a ≠ c) (hbc : b ≠ c) (w v : FreeGroup (Fin 2)) :
    transvEnd a b c w (incl a b v) = incl a b v := by
  have h : (transvEnd a b c w).comp (incl a b) = incl a b := by
    ext i
    fin_cases i <;> simp [transvEnd, incl, hac, hbc]
  exact DFunLike.congr_fun h v

private theorem transvEnd_comp (hac : a ≠ c) (hbc : b ≠ c) (w v : FreeGroup (Fin 2)) :
    (transvEnd a b c w).comp (transvEnd a b c v) = transvEnd a b c (w * v) := by
  ext i
  by_cases hi : i = c
  · subst hi
    have h := transvEnd_incl hac hbc w v
    simp only [transvEnd] at h
    simp [transvEnd, mul_assoc, h]
  · simp [transvEnd, hi]

private theorem transvEnd_one : transvEnd a b c 1 = MonoidHom.id _ := by
  ext i
  by_cases hi : i = c <;> simp [transvEnd, hi]

/-- The automorphism that multiplies the generator `c` on the right by the image of `w` and fixes
the other generators. -/
private def transv (hac : a ≠ c) (hbc : b ≠ c) (w : FreeGroup (Fin 2)) :
    MulAut (FreeGroup (Fin n)) :=
  (transvEnd a b c w).toMulEquiv (transvEnd a b c w⁻¹)
    (by rw [transvEnd_comp hac hbc, inv_mul_cancel, transvEnd_one])
    (by rw [transvEnd_comp hac hbc, mul_inv_cancel, transvEnd_one])

private theorem transv_mem (hac : a ≠ c) (hbc : b ≠ c) {w : FreeGroup (Fin 2)}
    (hw : w ∈ commutator (FreeGroup (Fin 2))) : transv hac hbc w ∈ iaAut n := by
  have hw' : Group.Abelianization.of (incl a b w) = 1 :=
    Group.Abelianization.commutator_le_ker (Group.Abelianization.of.comp (incl a b)) hw
  have h : Group.Abelianization.of.comp (transvEnd a b c w) = Group.Abelianization.of := by
    ext i
    by_cases hi : i = c
    · subst hi
      simp [transvEnd, hw']
    · simp [transvEnd, hi]
  exact DFunLike.congr_fun h

private theorem conj_mem (x : FreeGroup (Fin n)) : MulAut.conj x ∈ iaAut n := by
  intro y
  simp

private theorem mul_conj {H : Type*} [Group H] (φ : MulAut H) (x : H) :
    φ * MulAut.conj x = MulAut.conj (φ x) * φ := by
  ext y
  simp

end Automorphisms

/-! ### Nonlinearity -/

private theorem charpoly_mul_comm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f g : End K V) :
    LinearMap.charpoly (f * g) = LinearMap.charpoly (g * f) := by
  let b := finBasis K V
  rw [← LinearMap.charpoly_toMatrix (f * g) b, ← LinearMap.charpoly_toMatrix (g * f) b,
    LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, Matrix.charpoly_mul_comm]

/-- If the free group has three distinct generators `a`, `b` and `c`, then no finite-dimensional
representation of its group of IA-automorphisms over an algebraically closed field is faithful. -/
private theorem not_injective_of_isAlgClosed {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : iaAut n →* End K V) : ¬ Function.Injective ρ := by
  intro hρ
  let α : FreeGroup (Fin 2) →* iaAut n :=
    (MulAut.conj.comp (incl a b)).codRestrict (iaAut n) fun w ↦ conj_mem _
  let t : iaAut n := ⟨MulAut.conj (.of c), conj_mem _⟩
  have hα : ∀ g ∈ commutator (FreeGroup (Fin 2)), ∃ B : End K V, IsUnit B ∧
      (∀ h, Commute (ρ.comp α h) B) ∧
        LinearMap.charpoly (ρ.comp α g * B) = LinearMap.charpoly B := by
    intro g hg
    let r : iaAut n := ⟨transv hac hbc g, transv_mem hac hbc hg⟩
    refine ⟨ρ r, (Group.isUnit r).map ρ, fun h ↦ ?_, ?_⟩
    · have h1 : α h * r = r * α h := by
        refine Subtype.ext ((mul_conj _ _).trans ?_).symm
        exact congrArg (fun x ↦ MulAut.conj x * transv hac hbc g) (transvEnd_incl hac hbc g h)
      exact (map_mul ρ _ _).symm.trans ((congrArg ρ h1).trans (map_mul ρ _ _))
    · have h1 : r * t = t * (α g * r) := by
        refine Subtype.ext ((mul_conj _ _).trans ?_)
        have h2 : transv hac hbc g (.of c) = .of c * incl a b g := by
          simp [transv, transvEnd]
        rw [h2, map_mul, mul_assoc]
        rfl
      have h3 : ρ (α g) * ρ r = ρ t⁻¹ * (ρ r * ρ t) := by
        rw [← map_mul, ← map_mul, ← map_mul, h1, inv_mul_cancel_left]
      have h4 : ρ r * ρ t * ρ t⁻¹ = ρ r := by
        rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      change LinearMap.charpoly (ρ (α g) * ρ r) = _
      rw [h3, charpoly_mul_comm, h4]
  have hg : gensComm ∈ commutator (FreeGroup (Fin 2)) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  obtain ⟨k, hk, h⟩ := exists_iterate_commutator_map_eq_one (ρ.comp α) hα hg
  obtain ⟨j, hj⟩ := h (.of 0)
  have h1 : MulAut.conj (incl a b _) = 1 := congrArg Subtype.val (hρ (hj.trans (map_one ρ).symm))
  have h2 := DFunLike.congr_fun h1 (incl a b (gensComm ^ k))
  rw [MulAut.conj_apply, MulAut.one_apply, ← map_inv, ← map_mul, ← map_mul] at h2
  refine iterate_commutator_ne_one hk (j + 1) ?_
  rw [Function.iterate_succ_apply', incl_injective hab h2, mul_inv_cancel]

/--
**IA-automorphism group of a free group is not linear.** Let $F_n$ be the free group of rank
$n \ge 3$, and let $\mathrm{IA}(F_n)$ be the group of its automorphisms inducing the identity on the
abelianization $F_n/[F_n, F_n]$. For every field $K$ and every natural number $m$, no homomorphism
$\mathrm{IA}(F_n) \to \mathrm{GL}_m(K)$ is injective.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 15.10 (Yu. I.
Merzlyakov; V. G. Bardakov) (not read; unverified); resolution: V. G. Bardakov and R. Mikhailov,
Commun. Algebra 36 (2008), no. 4, 1489-1499 (n ≥ 3); A. Pettet, Cohomology of some subgroups of the
automorphism group of a free group, Ph.D. thesis, 2006 (n ≥ 5), Kourovka Archive, Problem 15.10
(not read; unverified).
-/
public theorem iaAutLinear_refuted : ¬ iaAutLinear := by
  rintro ⟨n, hn, K, _, m, ρ, hρ⟩
  let e : Matrix (Fin m) (Fin m) K →* End (AlgebraicClosure K) (Fin m → AlgebraicClosure K) :=
    (Matrix.toLinAlgEquiv' : _ ≃ₐ[AlgebraicClosure K] _).toMonoidHom.comp
      (algebraMap K (AlgebraicClosure K)).mapMatrix.toMonoidHom
  have he : Function.Injective e := Matrix.toLinAlgEquiv'.injective.comp
    (Matrix.map_injective (algebraMap K (AlgebraicClosure K)).injective)
  exact not_injective_of_isAlgClosed (a := ⟨0, by lia⟩) (b := ⟨1, by lia⟩) (c := ⟨2, by lia⟩)
    (by simp) (by simp) (by simp) ((e.comp (Units.coeHom _)).comp ρ)
    (he.comp (Units.val_injective.comp hρ))

end MathlibExt.GroupTheory.IAAutomorphismsLinearKourovka15Problem10Wanted
