/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.InvertedAbelian
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tools for coprime actions with an automorphism of order four

Eigenvalues shifted by a root of unity, the index bound for an involution, the characters of an
abelian group permuted in one orbit, and the second centre of a `q`-group whose centre is cyclic and
fixed by the automorphism. The hypotheses are stated with each lemma.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimeAction

open InvertedAbelian

section Eigen

variable {R W : Type*} [CommRing R] [IsDomain R] [AddCommGroup W] [Module R W] [Finite W]

omit [Finite W] in
/-- Let `W` be a module over a domain. If `ξ ≠ 1`, `ξ ^ n = 1` and `n` is coprime to `Nat.card W`,
then `ξ` fixes only zero in `W`. -/
private theorem eq_zero_of_root_smul {n : ℕ} (hn : n.Coprime (Nat.card W)) {ξ : R} (h1 : ξ ≠ 1)
    (hξ : ξ ^ n = 1) {w : W} (hw : ξ • w = w) : w = 0 := by
  have hs : ∑ i ∈ Finset.range n, ξ ^ i = 0 := by
    have h := geom_sum_mul ξ n
    rw [hξ, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)
  have hp : ∀ i : ℕ, ξ ^ i • w = w := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_smul, hw, ih]
  have h : (∑ i ∈ Finset.range n, ξ ^ i) • w = n • w := by
    rw [Finset.sum_smul, Finset.sum_congr rfl fun i _ => hp i]
    simp
  rw [hs, zero_smul] at h
  exact hn.symm.nsmul_right_bijective.1 (h.symm.trans (smul_zero n).symm)

/-- **Shifted eigenvalues.** Let `Q` act linearly on a finite module `W` over a domain. If `n` is
coprime to `|W|`, `ζ ^ n = 1`, `ζ² ≠ 1` and `e • t • w = ζ • t • e • w` for every `w`, then
`|C_W(e)|³ ≤ |W|`. -/
theorem card_fixed_pow_three_le {Q : Type*} [Group Q] [DistribMulAction Q W] [SMulCommClass Q R W]
    {n : ℕ} (hn : n.Coprime (Nat.card W)) (e t : Q) {ζ : R} (hζ : ζ ^ n = 1) (h2 : ζ ^ 2 ≠ 1)
    (het : ∀ w : W, e • t • w = ζ • t • e • w) :
    Nat.card {w : W // e • w = w} ^ 3 ≤ Nat.card W := by
  have h1 : ζ ≠ 1 := fun h => h2 (by rw [h, one_pow])
  have hζ2 : (ζ ^ 2) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  let C := {w : W // e • w = w}
  let F : C × C × C → W := fun p => p.1.1 + t • p.2.1.1 + t • t • p.2.2.1
  have ey : ∀ b : C, e • t • b.1 = ζ • t • b.1 := fun b => by rw [het, b.2]
  have ez : ∀ c : C, e • t • t • c.1 = ζ ^ 2 • t • t • c.1 := fun c => by
    rw [het, ey, smul_comm t ζ, smul_smul, sq]
  have key : ∀ x y z : W, e • x = x → e • y = ζ • y → e • z = ζ ^ 2 • z → x + y + z = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z hx hy hz h
    have h' := congrArg (e • ·) h
    simp only [smul_add, hx, hy, hz, smul_zero] at h'
    -- `(ζ - 1) y + (ζ² - 1) z = 0`
    have h3 : (ζ • y - y) + (ζ ^ 2 • z - z) = 0 := by
      have : (ζ • y - y) + (ζ ^ 2 • z - z) = (x + ζ • y + ζ ^ 2 • z) - (x + y + z) := by abel
      rw [this, h', h, sub_zero]
    have h4 : e • (ζ • y - y) = ζ • (ζ • y - y) := by
      rw [smul_sub, smul_sub, smul_comm e ζ, hy]
    have h5 : e • (ζ ^ 2 • z - z) = ζ ^ 2 • (ζ ^ 2 • z - z) := by
      rw [smul_sub, smul_sub, smul_comm e (ζ ^ 2), hz]
    have h6 : ζ ^ 2 • z - z = -(ζ • y - y) := (neg_eq_of_add_eq_zero_right h3).symm
    rw [h6, smul_neg, smul_neg, h4, neg_inj, sq, mul_smul] at h5
    have h7 := eq_zero_of_root_smul hn h1 hζ h5.symm
    have h8 : ζ • y - y = 0 := eq_zero_of_root_smul hn h1 hζ (by
      rw [h7]
      have := congrArg (ζ ^ (n - 1) • ·) h7
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have hc : Nat.card W = 1 := by simpa using hn
        have := (Nat.card_eq_one_iff_unique.mp hc).1
        exact Subsingleton.elim _ _
      · simp only [smul_smul, ← pow_succ, Nat.sub_add_cancel hpos, hζ, one_smul, smul_zero] at this
        exact this.symm)
    have hy0 := eq_zero_of_root_smul hn h1 hζ (sub_eq_zero.mp h8)
    rw [h8, neg_zero] at h6
    have hz0 := eq_zero_of_root_smul hn h2 hζ2 (sub_eq_zero.mp h6)
    rw [hy0, hz0, add_zero, add_zero] at h
    exact ⟨h, hy0, hz0⟩
  have hF : Function.Injective F := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    have h0 : (a.1 - a'.1) + t • (b.1 - b'.1) + t • t • (c.1 - c'.1) = 0 := by
      have h' : a.1 + t • b.1 + t • t • c.1 = a'.1 + t • b'.1 + t • t • c'.1 := h
      simp only [smul_sub]
      rw [← sub_eq_zero] at h'
      rw [← h']
      abel
    have hs : ∀ u u' : C, e • (u.1 - u'.1) = u.1 - u'.1 := fun u u' => by
      rw [smul_sub, u.2, u'.2]
    obtain ⟨r1, r2, r3⟩ := key _ _ _ (hs a a') (ey ⟨b.1 - b'.1, hs b b'⟩)
      (ez ⟨c.1 - c'.1, hs c c'⟩) h0
    have r2' : b.1 - b'.1 = 0 := by simpa using congrArg (t⁻¹ • ·) r2
    have r3' : c.1 - c'.1 = 0 := by simpa using congrArg (t⁻¹ • t⁻¹ • ·) r3
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext (sub_eq_zero.mp r1), Subtype.ext (sub_eq_zero.mp r2'),
      Subtype.ext (sub_eq_zero.mp r3')⟩
  have hcard := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod, Nat.card_prod] at hcard
  calc Nat.card C ^ 3 = Nat.card C * (Nat.card C * Nat.card C) := by ring
    _ ≤ Nat.card W := hcard

end Eigen

section Involution

variable {A V : Type*} [CommGroup A] [Finite A] [AddCommGroup V] [Finite V] [DistribMulAction A V]

/-- The norm map `1 + τ` of an endomorphism `τ`. -/
def normTwo {V : Type*} [AddCommGroup V] (τ : V →+ V) : V →+ V := AddMonoidHom.id V + τ

/-- **The index bound for an involution.** Let a finite abelian group `A` act on a finite abelian
group `V` of coprime order, compatibly with an automorphism `σ` of `A` and an endomorphism `τ` of
`V`, where `σ² = 1` and `τ² = 1`. The vectors fixed by all the elements `a / σ a` have index in `V`
at most the square of the order of the image of `1 + τ`. This is deduced from
`card_le_card_mul_card_norm_pow_four` by doubling the module. -/
theorem card_le_card_mul_card_norm_sq (hcop : (Nat.card A).Coprime (Nat.card V))
    (σ : A ≃* A) (hσ : ∀ a, σ (σ a) = a) (τ : V →+ V) (hτ : ∀ v, τ (τ v) = v)
    (hc : ∀ (a : A) (v : V), τ (a • v) = σ a • τ v) :
    Nat.card V ≤ Nat.card {v : V // ∀ a : A, (a / σ a) • v = v} *
      Nat.card (normTwo τ).range ^ 2 := by
  let _ : DistribMulAction (A × A) (V × V) :=
    { smul := fun a v => (a.1 • v.1, a.2 • v.2)
      one_smul := fun v => Prod.ext (one_smul A v.1) (one_smul A v.2)
      mul_smul := fun a b v => Prod.ext (mul_smul a.1 b.1 v.1) (mul_smul a.2 b.2 v.2)
      smul_zero := fun a => Prod.ext (smul_zero a.1) (smul_zero a.2)
      smul_add := fun a v w => Prod.ext (smul_add a.1 v.1 w.1) (smul_add a.2 v.2 w.2) }
  let σ' : A × A ≃* A × A :=
    { toFun := fun a => (σ a.2, a.1)
      invFun := fun a => (a.2, σ a.1)
      left_inv := fun a => Prod.ext rfl (hσ a.2)
      right_inv := fun a => Prod.ext (hσ a.1) rfl
      map_mul' := fun a b => Prod.ext (map_mul σ a.2 b.2) rfl }
  let φ : V × V →+ V × V :=
    { toFun := fun v => (τ v.2, v.1)
      map_zero' := Prod.ext (map_zero τ) rfl
      map_add' := fun v w => Prod.ext (map_add τ v.2 w.2) rfl }
  have h := card_le_card_mul_card_norm_pow_four (A := A × A) (V := V × V)
    (by
      rw [Nat.card_prod, Nat.card_prod]
      exact (hcop.mul_right hcop).mul_left (hcop.mul_right hcop))
    σ' (fun a => Prod.ext (hσ a.1) (hσ a.2)) φ (fun v => Prod.ext (hτ v.1) (hτ v.2))
    (fun a v => Prod.ext (hc a.2 v.2) rfl)
  have e1 : Nat.card {v : V × V // ∀ a : A × A, (a / σ' (σ' a)) • v = v} =
      Nat.card {v : V // ∀ a : A, (a / σ a) • v = v} ^ 2 := by
    rw [sq, ← Nat.card_prod]
    refine Nat.card_congr ⟨fun v => (⟨v.1.1, fun a => congrArg Prod.fst (v.2 (a, 1))⟩,
      ⟨v.1.2, fun a => congrArg Prod.snd (v.2 (1, a))⟩), fun v => ⟨(v.1.1, v.2.1), fun a =>
      Prod.ext (v.1.2 a.1) (v.2.2 a.2)⟩, fun _ => rfl, fun _ => rfl⟩
  have hφn : ∀ v : V × V, normMap φ v = (normTwo τ (v.1 + v.2), normTwo τ (v.1 + v.2)) :=
    fun v => Prod.ext
      (by
        change v.1 + τ v.2 + τ v.1 + τ (τ v.2) = v.1 + v.2 + τ (v.1 + v.2)
        rw [hτ, map_add]
        abel)
      (by
        change v.2 + v.1 + τ v.2 + τ v.1 = v.1 + v.2 + τ (v.1 + v.2)
        rw [map_add]
        abel)
  have e2 : Nat.card (normMap φ).range = Nat.card (normTwo τ).range := by
    refine Nat.card_congr ⟨fun v => ⟨v.1.1, ?_⟩, fun v => ⟨(v.1, v.1), ?_⟩, ?_, fun _ => rfl⟩
    · obtain ⟨_, z, rfl⟩ := v
      exact ⟨z.1 + z.2, (congrArg Prod.fst (hφn z)).symm⟩
    · obtain ⟨_, z, rfl⟩ := v
      exact ⟨(z, 0), by rw [hφn, add_zero]⟩
    · rintro ⟨_, z, rfl⟩
      refine Subtype.ext ?_
      change ((normMap φ z).1, (normMap φ z).1) = normMap φ z
      rw [hφn]
  rw [Nat.card_prod, e1, e2, ← sq] at h
  refine (Nat.pow_le_pow_iff_left (two_ne_zero)).mp (h.trans_eq ?_)
  ring

end Involution

section Characters

variable {A R V : Type*} [CommGroup A] [Fintype A] [CommRing R] [AddCommGroup V] [Module R V]
  [DistribMulAction A V]

/-- For a finite abelian group `A` acting on an `R`-module and a character `χ` of `A` with values in
the units of `R`, the map `m • charSum χ`. It is the projection to the `χ`-eigenspace when `R` is a
domain, the action is linear and `m` is inverse to `|A|` on the module (`smul_eigenProj`,
`eigenProj_self`). -/
def eigenProj (m : ℤ) (χ : A →* Rˣ) : V →+ V := m • charSum χ

/-- For a finite abelian group `A`, the value of `eigenProj m χ` at `v` is `m • charSum χ v`. -/
theorem eigenProj_apply (m : ℤ) (χ : A →* Rˣ) (v : V) : eigenProj m χ v = m • charSum χ v := rfl

/-- If the action of the finite abelian group `A` commutes with scalars, `eigenProj m χ` takes
values in the `χ`-eigenspace. -/
theorem smul_eigenProj [SMulCommClass A R V] (m : ℤ) (χ : A →* Rˣ) (a : A) (v : V) :
    a • eigenProj m χ v = ((χ a : Rˣ) : R) • eigenProj m χ v := by
  rw [eigenProj_apply, smul_comm a m, smul_charSum, smul_comm (_ : R) m]

/-- For a finite abelian group `A` acting linearly over a domain, `eigenProj m χ` is idempotent if
`m • |A| • v = v` for every `v`. -/
theorem eigenProj_self [IsDomain R] [SMulCommClass A R V] {m : ℤ}
    (hm : ∀ v : V, m • Nat.card A • v = v) (χ : A →* Rˣ) (v : V) :
    eigenProj m χ (eigenProj m χ v) = eigenProj m χ v := by
  rw [eigenProj_apply m χ (eigenProj m χ v),
    (charSum_of_eigen fun a => smul_eigenProj m χ a v).2 rfl, hm]

/-- For a finite abelian group `A` acting linearly over a domain, the maps `eigenProj m χ` and
`eigenProj m ψ` have zero composite for `χ ≠ ψ`. -/
theorem eigenProj_ne [IsDomain R] [SMulCommClass A R V] (m : ℤ) {χ ψ : A →* Rˣ} (h : χ ≠ ψ)
    (v : V) : eigenProj m χ (eigenProj m ψ v) = 0 := by
  rw [eigenProj_apply m χ, (charSum_of_eigen fun a => smul_eigenProj m ψ a v).1 h, smul_zero]

/-- Over a domain with enough roots of unity for the exponent of the finite abelian group `A`, the
maps `eigenProj m χ`, for all characters `χ` of `A`, sum to the identity if `m • |A| • v = v` for
every `v`. -/
private theorem sum_eigenProj [IsDomain R] [HasEnoughRootsOfUnity R (Monoid.exponent A)]
    [Fintype (A →* Rˣ)] {m : ℤ} (hm : ∀ v : V, m • Nat.card A • v = v) (v : V) :
    ∑ χ : A →* Rˣ, eigenProj m χ v = v := by
  simp only [eigenProj_apply]
  rw [← Finset.smul_sum, sum_charSum, hm]

/-- Let `A` be a finite abelian group, `σ` an automorphism of `A` and `φ` a linear map with
`φ (a • v) = σ a • φ v`. Then `φ` intertwines `eigenProj m χ` with
`eigenProj m (χ.comp σ.symm.toMonoidHom)`. -/
theorem map_eigenProj (σ : A ≃* A) (φ : V →+ V) (hc : ∀ (a : A) (v : V), φ (a • v) = σ a • φ v)
    (hR : ∀ (r : R) (v : V), φ (r • v) = r • φ v) (m : ℤ) (χ : A →* Rˣ) (v : V) :
    φ (eigenProj m χ v) = eigenProj m (χ.comp σ.symm.toMonoidHom) (φ v) := by
  rw [eigenProj_apply, eigenProj_apply, map_zsmul, map_charSum σ φ hc hR]

/-- **One orbit of characters.** Let a finite abelian group `A` act linearly on a nontrivial module
`V` over a domain with enough roots of unity for the exponent of `A`, with `m` inverse to `|A|` on
`V`. Let `σ⁴ = φ⁴ = 1`, with `φ` linear and compatible with `σ`. Suppose that for each finite
`σ`-stable set of characters the maps `eigenProj m χ` sum to zero or to the identity. Then either
`Nat.card V` is the fourth power of the natural cardinality of the image of the norm of `φ`, or the
identity is the sum of the maps `eigenProj m χ` for a single `σ`-orbit of characters of length one
or two. -/
theorem orbit_dichotomy [IsDomain R] [SMulCommClass A R V] [Nontrivial V]
    [HasEnoughRootsOfUnity R (Monoid.exponent A)] {m : ℤ} (hm : ∀ v : V, m • Nat.card A • v = v)
    (σ : A ≃* A) (hσ : ∀ a, σ (σ (σ (σ a))) = a) (φ : V →+ V) (hφ : ∀ v, φ (φ (φ (φ v))) = v)
    (hc : ∀ (a : A) (v : V), φ (a • v) = σ a • φ v) (hR : ∀ (r : R) (v : V), φ (r • v) = r • φ v)
    (hirr : ∀ S : Finset (A →* Rˣ), (∀ χ ∈ S, χ.comp σ.symm.toMonoidHom ∈ S) →
      (∀ v : V, ∑ χ ∈ S, eigenProj m χ v = 0) ∨ ∀ v : V, ∑ χ ∈ S, eigenProj m χ v = v) :
    Nat.card V = Nat.card (normMap φ).range ^ 4 ∨
      ∃ χ : A →* Rˣ, (χ.comp σ.symm.toMonoidHom).comp σ.symm.toMonoidHom = χ ∧
        ((χ.comp σ.symm.toMonoidHom = χ ∧ ∀ v : V, eigenProj m χ v = v) ∨
          (χ.comp σ.symm.toMonoidHom ≠ χ ∧ ∀ v : V,
            eigenProj m χ v + eigenProj m (χ.comp σ.symm.toMonoidHom) v = v)) := by
  classical
  have := Fintype.ofFinite (A →* Rˣ)
  let s : (A →* Rˣ) → (A →* Rˣ) := fun χ => χ.comp σ.symm.toMonoidHom
  have hs : ∀ χ, s (s (s (s χ))) = χ := comp_symm_four hσ
  have hmap : ∀ (χ : A →* Rˣ) (v : V), φ (eigenProj m χ v) = eigenProj m (s χ) (φ v) :=
    map_eigenProj σ φ hc hR m
  -- a character that occurs
  obtain ⟨χ, v₀, hχ⟩ : ∃ (χ : A →* Rˣ) (v : V), eigenProj m χ v ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by rw [← sum_eigenProj (R := R) hm v, Finset.sum_eq_zero fun χ _ => h χ v])
  let S : Finset (A →* Rˣ) := {χ, s χ, s (s χ), s (s (s χ))}
  have hSs : ∀ ψ ∈ S, s ψ ∈ S := fun ψ hψ => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hψ ⊢
    rcases hψ with rfl | rfl | rfl | rfl <;> simp [hs]
  have hS : ∀ v : V, ∑ ψ ∈ S, eigenProj m ψ v = v := by
    refine (hirr S hSs).resolve_left fun h => hχ ?_
    have h' := congrArg (eigenProj m χ) (h v₀)
    rw [map_sum, map_zero, Finset.sum_eq_single χ (fun ψ _ hne => eigenProj_ne m hne.symm v₀)
      (fun h => absurd (by simp [S]) h), eigenProj_self hm] at h'
    exact h'
  by_cases h2 : s (s χ) = χ
  · refine Or.inr ⟨χ, h2, ?_⟩
    by_cases h1 : s χ = χ
    · refine Or.inl ⟨h1, fun v => ?_⟩
      have h := hS v
      simpa [S, h1] using h
    · refine Or.inr ⟨h1, fun v => ?_⟩
      have h := hS v
      have hSe : S = {χ, s χ} := by
        simp only [S, h2]
        ext ψ
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rwa [hSe, Finset.sum_pair (Ne.symm h1)] at h
  · left
    have h1 : s χ ≠ χ := fun h => h2 (by rw [h, h])
    have h3 : s (s (s χ)) ≠ χ := fun h => h1 (by
      have h' := congrArg s h
      rw [hs] at h'
      exact h'.symm)
    have inj : ∀ {a b}, s a = s b → a = b := fun {a b} h => by
      have h' := congrArg (fun ψ => s (s (s ψ))) h
      simpa only [hs] using h'
    refine (count_of_idempotent φ hφ (eigenProj m χ) (fun v => eigenProj_self hm χ v)
      (fun v => ?_) (fun v => ?_) (fun v => ?_) fun v => ?_).1
    · rw [hmap, eigenProj_ne m h1.symm]
    · rw [hmap, hmap, eigenProj_ne m (Ne.symm h2)]
    · rw [hmap, hmap, hmap, eigenProj_ne m h3.symm]
    · simp only [hmap, hφ]
      have h := hS v
      have d1 : χ ∉ ({s χ, s (s χ), s (s (s χ))} : Finset (A →* Rˣ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h1.symm, Ne.symm h2, h3.symm⟩
      have d2 : s χ ∉ ({s (s χ), s (s (s χ))} : Finset (A →* Rˣ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => h1.symm (inj h), fun h => Ne.symm h2 (inj h)⟩
      have d3 : s (s χ) ∉ ({s (s (s χ))} : Finset (A →* Rˣ)) := by
        simp only [Finset.mem_singleton]
        exact fun h => h1.symm (inj (inj h))
      rw [show S = insert χ (insert (s χ) (insert (s (s χ)) {s (s (s χ))})) from rfl,
        Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_insert d3,
        Finset.sum_singleton, ← add_assoc, ← add_assoc] at h
      exact h

end Characters

section SecondCentre

open Subgroup
open scoped commutatorElement

variable {Q : Type*} [Group Q]

/-- The elements of the second centre of `Q`: membership in Mathlib's
`upperCentralSeriesStep (center Q)`, that is, all commutators `⁅y, x⁆` are central. -/
abbrev SecondCentral (y : Q) : Prop := y ∈ upperCentralSeriesStep (center Q)

namespace SecondCentral

variable {y y' : Q}

private theorem mul_right (hy : SecondCentral y) (x x' : Q) : ⁅y, x * x'⁆ = ⁅y, x⁆ * ⁅y, x'⁆ := by
  have h1 : ⁅y, x * x'⁆ = ⁅y, x⁆ * (x * ⁅y, x'⁆ * x⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [h1, mem_center_iff.mp (hy x') x, mul_inv_cancel_right]

private theorem mul_left (hy' : SecondCentral y') (y x : Q) : ⁅y * y', x⁆ = ⁅y, x⁆ * ⁅y', x⁆ := by
  have h1 : ⁅y * y', x⁆ = (y * ⁅y', x⁆ * y⁻¹) * ⁅y, x⁆ := by
    simp only [commutatorElement_def]
    group
  rw [h1, mem_center_iff.mp (hy' x) y, mul_inv_cancel_right, mem_center_iff.mp (hy' x)]

private theorem pow_left (hy : SecondCentral y) (n : ℕ) (x : Q) : ⁅y ^ n, x⁆ = ⁅y, x⁆ ^ n :=
  (Commute.commutatorElement_pow_left (mem_center_iff.mp (hy x) y) n).symm

private theorem pow_right (hy : SecondCentral y) (n : ℕ) (x : Q) : ⁅y, x ^ n⁆ = ⁅y, x⁆ ^ n :=
  (Commute.commutatorElement_pow_right (mem_center_iff.mp (hy x) x) n).symm

private theorem map (hy : SecondCentral y) (σ : MulAut Q) : SecondCentral (σ y) := fun x => by
  have h1 : ⁅σ y, x⁆ = σ ⁅y, σ⁻¹ x⁆ := by rw [map_commutatorElement, MulAut.apply_inv_self]
  rw [h1]
  exact map_center_le_center σ.surjective ⟨_, hy (σ⁻¹ x), rfl⟩

private theorem inv_right (hy : SecondCentral y) (x : Q) : ⁅y, x⁻¹⁆ = ⁅y, x⁆⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hy.mul_right, inv_mul_cancel, commutatorElement_one_right]

end SecondCentral

/-- Commutators with central elements are trivial. -/
private theorem commutator_center_right {z : Q} (hz : z ∈ center Q) (y : Q) : ⁅y, z⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  exact mem_center_iff.mp hz y

/-- Commutators of central elements are trivial. -/
private theorem commutator_center_left {z : Q} (hz : z ∈ center Q) (y : Q) : ⁅z, y⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  exact (mem_center_iff.mp hz y).symm

/-- Let `q` be a prime. A normal subgroup of a finite `q`-group that is not central contains a
noncentral element of the second centre whose `q`-th power is central. -/
theorem exists_secondCentral [Finite Q] {q : ℕ} [Fact q.Prime] (hQ : IsPGroup q Q)
    {C : Subgroup Q} (hCn : C.Normal) (hC : ¬ C ≤ center Q) :
    ∃ y ∈ C, y ∉ center Q ∧ SecondCentral y ∧ y ^ q ∈ center Q := by
  let π := QuotientGroup.mk' (center Q)
  have hN : (C.map π).Normal := hCn.map π (QuotientGroup.mk'_surjective _)
  have hN' : C.map π ≠ ⊥ := fun h => hC (by
    have h' := (Subgroup.map_eq_bot_iff C).mp h
    rwa [QuotientGroup.ker_mk'] at h')
  have hq : IsPGroup q (Q ⧸ center Q) := hQ.to_quotient (center Q)
  have : Group.IsNilpotent (Q ⧸ center Q) := hq.isNilpotent
  have hne := Group.IsNilpotent.inf_center_ne_bot_of_normal hN'
  have hnt : Nontrivial ↥(C.map π ⊓ center (Q ⧸ center Q)) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr hne
  have hdvd : q ∣ Nat.card ↥(C.map π ⊓ center (Q ⧸ center Q)) :=
    (hq.to_subgroup _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨n, hn⟩ := exists_prime_orderOf_dvd_card' q hdvd
  obtain ⟨y, hyC, hy⟩ := n.2.1
  have hmem : ∀ x : Q, π x = 1 ↔ x ∈ center Q := fun x => QuotientGroup.eq_one_iff x
  refine ⟨y, hyC, fun h => ?_, fun x => ?_, ?_⟩
  · have h1 : n = 1 := Subtype.ext (hy.symm.trans ((hmem y).2 h))
    rw [h1, orderOf_one] at hn
    exact (Fact.out : q.Prime).one_lt.ne hn
  · rw [← hmem, map_commutatorElement, hy, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp n.2.2 (π x)).symm
  · rw [← hmem, map_pow, hy]
    have h1 := pow_orderOf_eq_one n
    rw [hn] at h1
    exact congrArg Subtype.val h1

/-- **The anisotropic case.** Let `σ` be an automorphism of a finite `q`-group `Q`, `q` prime, with
cyclic centre `Z`, such that `σ` is trivial on `Z` and `σ²` inverts the second centre modulo `Z`. If
no element of the second centre outside `Z` commutes with its image under `σ`, then `Q / Z` is
abelian of order at most `|Z| ^ 2`. -/
theorem index_center_le_of_anisotropic [Finite Q] {q : ℕ} [Fact q.Prime] (hQ : IsPGroup q Q)
    [IsCyclic (center Q)] (σ : MulAut Q) (hσ : ∀ z ∈ center Q, σ z = z)
    (hinv : ∀ y, SecondCentral y → σ (σ y) * y ∈ center Q)
    (han : ∀ y, SecondCentral y → ⁅y, σ y⁆ = 1 → y ∈ center Q) :
    (∀ a b : Q, ⁅a, b⁆ ∈ center Q) ∧ (center Q).index ≤ Nat.card (center Q) ^ 2 := by
  by_cases hab : (⊤ : Subgroup Q) ≤ center Q
  · refine ⟨fun a b => hab (mem_top _), ?_⟩
    rw [top_le_iff.mp hab, index_top]
    exact Nat.one_le_pow _ _ Nat.card_pos
  obtain ⟨y, -, hy, hys, hyq⟩ := exists_secondCentral hQ inferInstance hab
  have hσs : ∀ x, SecondCentral x → SecondCentral (σ x) := fun x hx t => by
    have h := hx (σ⁻¹ t)
    rw [← hσ _ h, map_commutatorElement, MulAut.apply_inv_self] at h
    exact h
  set u := σ y with hu
  set k := ⁅y, u⁆ with hk
  have hus : SecondCentral u := hσs y hys
  have hk1 : k ≠ 1 := fun h => hy (han y hys h)
  have hkq : k ^ q = 1 := by rw [hk, ← hys.pow_left, commutator_center_left hyq]
  have hkσ : σ k = k := hσ k (hys u)
  obtain ⟨z, hz, hσu⟩ : ∃ z ∈ center Q, σ u = y⁻¹ * z := ⟨_, hinv y hys, by
    rw [mem_center_iff.mp (hinv y hys) y⁻¹, mul_inv_cancel_right]⟩
  -- commutators with `σ u`
  have hcu : ∀ x : Q, SecondCentral x → ⁅x, σ u⁆ = ⁅x, y⁆⁻¹ := fun x hx => by
    rw [hσu, hx.mul_right, commutator_center_right hz, mul_one, hx.inv_right]
  let f : Q →* center Q × center Q :=
    { toFun := fun t => (⟨⁅y, t⁆, hys t⟩, ⟨⁅u, t⁆, hus t⟩)
      map_one' := Prod.ext (Subtype.ext (commutatorElement_one_right y))
        (Subtype.ext (commutatorElement_one_right u))
      map_mul' := fun a b => Prod.ext (Subtype.ext (hys.mul_right a b))
        (Subtype.ext (hus.mul_right a b)) }
  have hf : ∀ t, t ∈ f.ker ↔ ⁅y, t⁆ = 1 ∧ ⁅u, t⁆ = 1 := fun t => by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h
      exact ⟨congrArg (fun p => (p.1 : Q)) h, congrArg (fun p => (p.2 : Q)) h⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hker : f.ker ≤ center Q := by
    by_contra hC
    obtain ⟨v, hvC, hv, hvs, hvq⟩ := exists_secondCentral hQ inferInstance hC
    obtain ⟨c1, c2⟩ := (hf v).1 hvC
    -- `σ v` commutes with `u` and `σ u`, hence with `y`
    have d1 : ⁅u, σ v⁆ = 1 := by rw [hu, ← map_commutatorElement, c1, map_one]
    have d2 : ⁅y, σ v⁆ = 1 := by
      have h : ⁅σ u, σ v⁆ = 1 := by rw [← map_commutatorElement, c2, map_one]
      rw [commutatorElement_eq_one_iff_commute] at h ⊢
      rw [hσu] at h
      have hzc : Commute z⁻¹ (σ v) := (mem_center_iff.mp (inv_mem hz) (σ v)).symm
      have h' := h.mul_left hzc
      rw [mul_inv_cancel_right] at h'
      simpa using h'.inv_left
    have e1 : ⁅v, y⁆ = 1 := by
      rw [commutatorElement_eq_one_iff_commute] at c1 ⊢
      exact c1.symm
    have e2 : ⁅v, u⁆ = 1 := by
      rw [commutatorElement_eq_one_iff_commute] at c2 ⊢
      exact c2.symm
    set l := ⁅v, σ v⁆ with hl
    have hl1 : l ≠ 1 := fun h => hv (han v hvs h)
    have hlq : l ^ q = 1 := by rw [hl, ← hvs.pow_left, commutator_center_left hvq]
    -- `l` is a power of `k`
    obtain ⟨s, hs⟩ : ∃ s : ℕ, l = k ^ s := by
      let k' : center Q := ⟨k, hys u⟩
      let l' : center Q := ⟨l, hvs _⟩
      have hk' : orderOf k' = q := orderOf_eq_prime (Subtype.ext hkq)
        fun h => hk1 (congrArg Subtype.val h)
      have hl' : orderOf l' = q := orderOf_eq_prime (Subtype.ext hlq)
        fun h => hl1 (congrArg Subtype.val h)
      have hmem : l' ∈ zpowers k' := by
        have h1 : zpowers l' = zpowers k' := by
          rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers, hl', hk']
        exact h1 ▸ mem_zpowers l'
      obtain ⟨s, hs⟩ := (mem_powers_iff_mem_zpowers.mpr hmem)
      exact ⟨s, (congrArg Subtype.val hs).symm⟩
    obtain ⟨a, b, hab'⟩ := ZMod.sq_add_sq q (-(s : ZMod q))
    have hsum : k ^ (a.val * a.val + b.val * b.val + s) = 1 := by
      have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
      have h : ((a.val * a.val + b.val * b.val + s : ℕ) : ZMod q) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← sq, ← sq, hab', neg_add_cancel]
      obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h
      rw [hc, pow_mul, hkq, one_pow]
    -- the isotropic element
    let w := y ^ a.val * u ^ b.val * v
    have hubs : SecondCentral (u ^ b.val) := pow_mem hus _
    have hws : SecondCentral w := mul_mem (mul_mem (pow_mem hys _) hubs) hvs
    have hσw : σ w = u ^ a.val * σ u ^ b.val * σ v := by simp only [w, map_mul, map_pow, ← hu]
    have g1 : ⁅y, σ w⁆ = k ^ a.val := by
      rw [hσw, hys.mul_right, hys.mul_right, hys.pow_right, hys.pow_right, hcu y hys, d2,
        commutatorElement_self, inv_one, one_pow, mul_one, mul_one]
    have g2 : ⁅u, σ w⁆ = k ^ b.val := by
      have h : ⁅u, σ u⁆ = k := by rw [hu, ← map_commutatorElement, ← hu, ← hk, hkσ]
      rw [hσw, hus.mul_right, hus.mul_right, hus.pow_right, hus.pow_right, d1, h,
        commutatorElement_self, one_pow, one_mul, mul_one]
    have g3 : ⁅v, σ w⁆ = l := by
      rw [hσw, hvs.mul_right, hvs.mul_right, hvs.pow_right, hvs.pow_right, hcu v hvs, e1, e2,
        inv_one, one_pow, one_pow, one_mul, one_mul]
    have hiso : ⁅w, σ w⁆ = 1 := by
      change ⁅y ^ a.val * u ^ b.val * v, σ w⁆ = 1
      rw [hvs.mul_left, hubs.mul_left, hys.pow_left, hus.pow_left, g1, g2, g3, hs, ← pow_mul,
        ← pow_mul, ← pow_add, ← pow_add, hsum]
    have hwz := han w hws hiso
    have h1 : ⁅w, σ v⁆ = l := by
      change ⁅y ^ a.val * u ^ b.val * v, σ v⁆ = l
      rw [hvs.mul_left, hubs.mul_left, hys.pow_left, hus.pow_left, d1, d2, one_pow, one_pow,
        one_mul, one_mul]
    exact hl1 (h1.symm.trans (commutator_center_left hwz _))
  refine ⟨fun a b => hker ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Prod.ext (Subtype.ext (mem_center_iff.mp (f b).1.2 _))
      (Subtype.ext (mem_center_iff.mp (f b).2.2 _))
  · calc (center Q).index ≤ f.ker.index :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le hker)
      _ = Nat.card f.range := index_ker f
      _ ≤ Nat.card (center Q × center Q) :=
          Nat.card_le_card_of_injective _ f.range.subtype_injective
      _ = Nat.card (center Q) ^ 2 := by rw [Nat.card_prod, sq]

/-- Let `σ⁴ = 1`, let `σ²` be trivial on the centre `Z` of `Q`, and let `Q` be generated by the
elements `x⁻¹ σ²(x)`. Then `σ²` inverts the second centre modulo `Z`. -/
theorem square_mul_self_mem_center (σ : MulAut Q) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x)
    (hz : ∀ z ∈ center Q, σ (σ z) = z)
    (hgen : ∀ H : Subgroup Q, (∀ x, x⁻¹ * σ (σ x) ∈ H) → H = ⊤) {y : Q} (hy : SecondCentral y) :
    σ (σ y) * y ∈ center Q := by
  have key : ∀ w, SecondCentral w → w⁻¹ * σ (σ w) ∈ center Q → w ∈ center Q := by
    intro w hw h
    have hH : centralizer {w} = ⊤ := hgen _ fun t => by
      rw [mem_centralizer_singleton_iff]
      have h1 : ⁅w, σ (σ t)⁆ = ⁅w, t⁆ := by
        have h2 := hz _ (hw t)
        have hs : SecondCentral (w⁻¹ * σ (σ w)) := mul_mem (inv_mem hw) ((hw.map σ).map σ)
        rw [map_commutatorElement, map_commutatorElement,
          show σ (σ w) = w * (w⁻¹ * σ (σ w)) by group, hs.mul_left, commutator_center_left h,
          mul_one] at h2
        exact h2
      have h3 : ⁅w, t⁻¹ * σ (σ t)⁆ = 1 := by
        rw [hw.mul_right, hw.inv_right, h1, inv_mul_cancel]
      exact ((commutatorElement_eq_one_iff_mul_comm).mp h3).symm
    rw [mem_center_iff]
    intro g
    have hg : g ∈ centralizer {w} := hH ▸ mem_top g
    exact mem_centralizer_singleton_iff.mp hg
  have hσs := (hy.map σ).map σ
  refine key _ (mul_mem hσs hy) ?_
  rw [map_mul, map_mul, hσ4]
  have h1 : (σ (σ y) * y)⁻¹ * (y * σ (σ y)) = ⁅y⁻¹, (σ (σ y))⁻¹⁆ := by
    simp only [commutatorElement_def]
    group
  rw [h1]
  exact (mem_upperCentralSeriesStep _ _).mp (inv_mem hy) _

/-- In a group of odd order, an element whose square is central is central. -/
private theorem mem_center_of_sq (hodd : Odd (Nat.card Q)) {y : Q} (h : y * y ∈ center Q) :
    y ∈ center Q := by
  obtain ⟨k, hk⟩ := hodd
  have h1 : y = ((y * y) ^ k)⁻¹ := by
    have h2 : y ^ Nat.card Q = 1 := pow_card_eq_one'
    rw [hk, pow_succ, pow_mul, sq] at h2
    exact (eq_inv_of_mul_eq_one_right h2)
  rw [h1]
  exact inv_mem (pow_mem h k)

/-- Let `σ` be an automorphism of a group of odd order with `σ⁴ = 1`. If `y` is a noncentral element
of the second centre and `σ²(y) y` is central, then `y (σ²(y))⁻¹` is a noncentral element of the
second centre that `σ²` inverts. -/
theorem exists_inverted (hodd : Odd (Nat.card Q)) (σ : MulAut Q)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {y : Q} (hy : SecondCentral y) (hy' : y ∉ center Q)
    (h : σ (σ y) * y ∈ center Q) :
    SecondCentral (y * (σ (σ y))⁻¹) ∧ y * (σ (σ y))⁻¹ ∉ center Q ∧
      σ (σ (y * (σ (σ y))⁻¹)) = (y * (σ (σ y))⁻¹)⁻¹ := by
  refine ⟨mul_mem hy (inv_mem ((hy.map σ).map σ)), fun h1 => hy' (mem_center_of_sq hodd ?_), ?_⟩
  · have h2 : y * y = y * (σ (σ y))⁻¹ * (σ (σ y) * y) := by group
    rw [h2]
    exact mul_mem h1 h
  · rw [map_mul, map_mul, map_inv, map_inv, hσ4, mul_inv_rev, inv_inv]

end SecondCentre

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimeAction
