/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.SectionFlags
public import MathlibExt.NumberTheory.Internal.UniversalBundleObstruction.MediantInduction

@[expose] public noncomputable section

/-!
# Section spaces built from two line charts
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module Matrix

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Charts k K} {a b : K} {D : Set K} {h : ℕ}

-- One-dimensional transition matrix.
def scalarChart (a : K) : Matrix (Fin 1) (Fin 1) K := a • 1

-- Multiplication by the one-dimensional transition matrix.
theorem scalarChart_mulVec (a : K) (x : Fin 1 → K) : (scalarChart a).mulVec x = a • x := by
  rw [scalarChart, Matrix.smul_mulVec, one_mulVec]

-- A nonzero scalar `a` in the first chart ring `A`, with inverse in the overlap ring `C`, such
-- that: any `z ∈ K` with `a v z ∈ A` for all sections `v` (that is, `v ∈ B` with `a v ∈ A`) lies in
-- `A`; every `y ∈ C` has some `x ∈ B` with `y + a x ∈ A`; and the space of sections has finite
-- dimension `h`.
structure GoodLine (X : Charts k K) (a : K) (h : ℕ) : Prop where
  ne : a ≠ 0
  mem : a ∈ X.A
  inv : a⁻¹ ∈ X.C
  gen : ∀ z : K, (∀ v ∈ X.B, a * v ∈ X.A → a * v * z ∈ X.A) → z ∈ X.A
  cech : ∀ y ∈ X.C, ∃ x ∈ X.B, y + a * x ∈ X.A
  finite : FiniteDimensional k (X.sections (scalarChart a))
  dim : finrank k (X.sections (scalarChart a)) = h

private theorem scalar_apply (f : (Fin 1 → K) →ₗ[K] K) (x : Fin 1 → K) :
    f x = x 0 * f 1 := by
  conv_rhs => rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext i
  rw [Subsingleton.elim i 0]
  simp

private theorem scalar_mem {x : Fin 1 → K} : x ∈ X.sections (scalarChart a) ↔
    x 0 ∈ X.B ∧ a * x 0 ∈ X.A := by
  rw [Charts.mem_sections, scalarChart_mulVec]
  constructor
  · intro h; exact ⟨h.1 0, h.2 0⟩
  · rintro ⟨hx, ha⟩
    constructor <;> intro i <;> rw [Subsingleton.elim i 0]
    · exact hx
    · exact ha

private theorem rank_one_expands (P : Submodule k (Fin 1 → K)) [FiniteDimensional k P]
    (h : (1 : Fin 1 → K) ∈ P) : Expands K P := by
  have hspan : ∀ W : Submodule k (Fin 1 → K), W ≠ ⊥ →
      Submodule.span K (W : Set (Fin 1 → K)) = ⊤ := by
    intro W hn
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have h0 : v 0 ≠ 0 := by
      intro he; apply hv0; funext i; rw [Subsingleton.elim i 0]; exact he
    apply top_unique
    intro x _
    have he : (x 0 / v 0) • v = x := by
      funext i
      rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
    exact he ▸ (Submodule.span K (W : Set (Fin 1 → K))).smul_mem _ (Submodule.subset_span hv)
  have h0 : P ≠ ⊥ := fun he ↦ one_ne_zero (α := Fin 1 → K) (by rwa [he, Submodule.mem_bot] at h)
  refine ⟨Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp h0), hspan P h0, ?_⟩
  intro W hw hn hne
  rw [Set.finrank, hspan W hn, finrank_top, finrank_pi, Fintype.card_fin, one_mul, mul_one]
  exact lt_of_le_of_ne (Submodule.finrank_mono hw)
    (fun he ↦ hne (Submodule.eq_of_le_of_finrank_le hw he.ge))

-- Good lines are expanding and carry both flags.
private theorem GoodLine.flagged (ha : GoodLine X a h) (hd : a ∈ D) :
    Flagged X D (scalarChart a) h := by
  have h1 : (1 : Fin 1 → K) ∈ X.sections (scalarChart a) := by
    rw [scalar_mem]; simp [ha.mem]
  have := ha.finite
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨0, a, hd, scalarChart_mulVec a _⟩,
    ⟨0, a, hd, fun v ↦ by rw [scalarChart_mulVec]; rfl⟩, ha.finite, ha.dim, rank_one_expands _ h1⟩
  · intro i j
    rw [Subsingleton.elim i j]
    simpa [scalarChart] using X.left ha.mem
  · refine ⟨scalarChart a⁻¹, ?_, ?_, fun i j ↦ ?_⟩
    · simp [scalarChart, smul_smul, ha.ne]
    · simp [scalarChart, smul_smul, ha.ne]
    · rw [Subsingleton.elim i j]
      simpa [scalarChart] using ha.inv
  · intro y hy
    obtain ⟨x, hx, he⟩ := ha.cech (y 0) (hy 0 trivial)
    refine ⟨fun _ ↦ x, fun _ _ ↦ hx, fun i _ ↦ ?_⟩
    rw [Subsingleton.elim i 0, Pi.add_apply, scalarChart_mulVec]
    exact he
  · intro f hf x hx
    rw [scalar_apply]
    exact X.B.mul_mem (hx 0 trivial) (hf 1 h1)
  · intro f hf x hx
    rw [scalar_apply]
    refine X.A.mul_mem (hx 0 trivial) (ha.gen (f 1) ?_)
    intro v hv hav
    have ht := hf ((scalarChart a).mulVec (fun _ ↦ v))
      ⟨fun _ ↦ v, scalar_mem.mpr ⟨hv, hav⟩, rfl⟩
    rw [scalar_apply, scalarChart_mulVec, Pi.smul_apply, smul_eq_mul] at ht
    exact ht

-- Let `a` and `b` be good lines with section spaces of dimensions `h` and `h + 1`, such that for
-- all `p, q ∈ {a, b}` some element of the overlap ring `C` lies outside `p B + q A`. For `s ≤ r`
-- with `gcd(r, s) = 1` there is a flagged `r × r` matrix with section space of dimension `h r + s`.
theorem exists_flagged (ha : GoodLine X a h) (hb : GoodLine X b (h + 1))
    (hgap : ∀ p ∈ ({a, b} : Set K), ∀ q ∈ ({a, b} : Set K),
      ∃ g ∈ X.C, ∀ y ∈ X.B, ∀ z ∈ X.A, p * y + g ≠ q * z)
    {r s : ℕ} (hs : s ≤ r) (hc : r.gcd s = 1) :
    ∃ M : Matrix (Fin r) (Fin r) K, Flagged X {a, b} M (h * r + s) := by
  refine MathlibExt.NumberTheory.Internal.mediant_induction
    (fun n l ↦ ∃ M : Matrix (Fin n) (Fin n) K, Flagged X {a, b} M l) h
    ⟨_, ha.flagged (by simp)⟩ ⟨_, hb.flagged (by simp)⟩ ?_ hs hc
  rintro i j x y ⟨M, hM⟩ ⟨N, hN⟩ hadj
  exact hM.mediant hN hadj hgap

end MathlibExt.LinearAlgebra.SectionPencil.Internal
