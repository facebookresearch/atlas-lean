/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Points of smooth algebras in complete Tate rings

Let `O` be a smooth algebra over a field `E` whose spectrum is connected, and let `ε : O → E` be a
rational point with nonzero kernel. Let `B` be an `E`-algebra which is a complete Hausdorff
topological ring with a bounded open subring and a topologically nilpotent unit (a complete Tate
ring); no compatibility between the scalars `E → B` and the topology is assumed.

* `Algebra.Smooth.exists_algHom_ne_of_ideal_ne_bot`: modulo every nonzero ideal of `B`, the constant
  point `ε` of `O` in `B` is congruent to another point of `O` in `B`.
-/

@[expose] public section

open Filter MvPolynomial Topology Uniformity

namespace Algebra.Smooth

/-! ### Tangent vectors -/

private theorem eq_zero_or_one_of_isIdempotentElem {O : Type*} [CommRing O]
    [PreconnectedSpace (PrimeSpectrum O)] {e : O} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have inj := PrimeSpectrum.basicOpen_injOn_isIdempotentElem (R := O)
  rcases isClopen_iff.1 (PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩) with h | h
  · refine .inl (inj he .zero (TopologicalSpace.Opens.ext ?_))
    rw [h, PrimeSpectrum.basicOpen_zero]
    rfl
  · refine .inr (inj he .one (TopologicalSpace.Opens.ext ?_))
    rw [h, PrimeSpectrum.basicOpen_one]
    rfl

-- A rational point with nonzero kernel has a nonzero tangent vector, as a map to the dual numbers.
private theorem exists_dualNumber {E O : Type*} [Field E] [CommRing O] [Algebra E O]
    [Algebra.FiniteType E O] [PreconnectedSpace (PrimeSpectrum O)] (ε : O →ₐ[E] E)
    (hε : RingHom.ker ε ≠ ⊥) :
    ∃ τ : O →ₐ[E] DualNumber E, (∀ o, (τ o).fst = ε o) ∧ ∃ o, (τ o).snd ≠ 0 := by
  have := Algebra.FiniteType.isNoetherianRing E O
  set m : Ideal O := RingHom.ker ε
  have hm : ¬ m ≤ m * m := by
    intro hle
    obtain ⟨e, he, hme⟩ := (Ideal.isIdempotentElem_iff_of_fg m (IsNoetherian.noetherian m)).1
      (le_antisymm Ideal.mul_le_right hle)
    rcases eq_zero_or_one_of_isIdempotentElem he with rfl | rfl
    · exact hε (by simpa using hme)
    · have : ε 1 = 0 := (hme ▸ Ideal.mem_span_singleton_self 1 : (1 : O) ∈ m)
      simp at this
  obtain ⟨o₁, ho₁, hn⟩ := Set.not_subset.1 hm
  obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_notMem
    (p := (m * m).restrictScalars E) (v := o₁) hn
  have hmm {a b : O} (ha : ε a = 0) (hb : ε b = 0) : l (a * b) = 0 :=
    hle (Ideal.mul_mem_mul (I := m) (J := m) ha hb)
  have hsub (a : O) : ε (a - algebraMap E O (ε a)) = 0 := by simp
  let τ : O →ₐ[E] DualNumber E :=
    { toFun := fun o ↦ TrivSqZeroExt.inl (ε o) + TrivSqZeroExt.inr (l (o - algebraMap E O (ε o)))
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun a b ↦ by
        ext
        · simp
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
            ← map_add]
          congr 1
          rw [map_add, map_add]
          ring
      map_mul' := fun a b ↦ by
        ext
        · simp
        · have key : a * b - algebraMap E O (ε (a * b)) =
              (a - algebraMap E O (ε a)) * (b - algebraMap E O (ε b)) +
                (ε a • (b - algebraMap E O (ε b)) + ε b • (a - algebraMap E O (ε a))) := by
            rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
            ring
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
            DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero]
          rw [key, map_add, hmm (hsub a) (hsub b), map_add, map_smul, map_smul]
          simp only [smul_eq_mul]
          ring
      commutes' := fun e ↦ by
        have : algebraMap E (DualNumber E) e = TrivSqZeroExt.inl e := rfl
        rw [this]
        ext <;> simp }
  refine ⟨τ, fun o ↦ ?_, o₁, ?_⟩
  · change (TrivSqZeroExt.inl (ε o) + TrivSqZeroExt.inr _ : DualNumber E).fst = ε o
    simp
  · change (TrivSqZeroExt.inl (ε o₁) + TrivSqZeroExt.inr _ : DualNumber E).snd ≠ 0
    have : ε o₁ = 0 := ho₁
    simpa [this] using hl

-- An equation of `O` vanishes to second order along the line of a tangent vector.
private theorem exists_quadratic {E O B N : Type*} [CommRing E] [CommRing O] [Algebra E O]
    [CommRing B] [Algebra E B] (π : MvPolynomial N E →ₐ[E] O) (τ : O →ₐ[E] DualNumber E)
    (P : MvPolynomial N E) (hP : π P = 0) :
    ∃ r : Polynomial E, ∀ x : B,
      aeval (fun i ↦ algebraMap E B (τ (π (X i))).fst + x * algebraMap E B (τ (π (X i))).snd) P =
        x ^ 2 * Polynomial.aeval x r := by
  have halg (e : E) : algebraMap E (DualNumber E) e = TrivSqZeroExt.inl e := rfl
  let ρ : MvPolynomial N E →ₐ[E] Polynomial E :=
    aeval fun i ↦ Polynomial.C (τ (π (X i))).fst + Polynomial.X * Polynomial.C (τ (π (X i))).snd
  have hρ : (Polynomial.aeval (DualNumber.eps : DualNumber E)).comp ρ = τ.comp π := by
    ext i <;> simp [ρ, halg]
  have h₀ : Polynomial.aeval (DualNumber.eps : DualNumber E) (ρ P) = 0 := by
    have h := DFunLike.congr_fun hρ P
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, hP, map_zero] at h
  have key (Q : Polynomial E) : Polynomial.aeval (DualNumber.eps : DualNumber E) Q =
      TrivSqZeroExt.inl (Q.coeff 0) + TrivSqZeroExt.inr (Q.coeff 1) := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq]; ext <;> simp
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      rcases n with _ | _ | n
      · ext <;> simp [halg]
      · ext <;> simp [halg]
      · have : (DualNumber.eps : DualNumber E) ^ (n + 1 + 1) = 0 := by
          rw [pow_add, pow_add, mul_assoc]
          simp
        rw [this]
        ext <;> simp [Polynomial.coeff_monomial]
  obtain ⟨r, hr⟩ : (Polynomial.X : Polynomial E) ^ 2 ∣ ρ P := by
    rw [Polynomial.X_pow_dvd_iff]
    rw [key] at h₀
    intro d hd
    interval_cases d
    · simpa using congrArg TrivSqZeroExt.fst h₀
    · simpa using congrArg TrivSqZeroExt.snd h₀
  refine ⟨r, fun x ↦ ?_⟩
  have hx : aeval (fun i ↦ algebraMap E B (τ (π (X i))).fst +
      x * algebraMap E B (τ (π (X i))).snd) = (Polynomial.aeval x).comp ρ := by
    ext i
    simp [ρ, mul_comm x]
  rw [hx, AlgHom.comp_apply, hr]
  simp

/-! ### Newton iteration -/

-- One step of Newton's method for all points at once: `γ` squares the ideal of the equations.
private theorem exists_newton_step {E O N : Type*} [CommRing E] [CommRing O] [Algebra E O]
    [Algebra.FormallySmooth E O] (π : MvPolynomial N E →ₐ[E] O) (hπ : Function.Surjective π) :
    ∃ γ : MvPolynomial N E →ₐ[E] MvPolynomial N E,
      (∀ P, γ P - P ∈ RingHom.ker π) ∧ ∀ P ∈ RingHom.ker π, γ P ∈ RingHom.ker π ^ 2 := by
  obtain ⟨s, hs⟩ := (Algebra.FormallySmooth.iff_split_surjection π hπ).1 inferInstance
  choose g hg using fun i ↦ Ideal.Quotient.mk_surjective (s (π (X i)))
  have hγ : (Ideal.Quotient.mkₐ E _).comp (aeval g) = s.comp π := by
    ext i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
    exact hg i
  have hγ' (P) : Ideal.Quotient.mk (RingHom.ker π.toRingHom ^ 2) (aeval g P) = s (π P) :=
    DFunLike.congr_fun hγ P
  refine ⟨aeval g, fun P ↦ ?_, fun P hP ↦ ?_⟩
  · rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    have h := DFunLike.congr_fun hs (π P)
    rwa [AlgHom.comp_apply, ← hγ'] at h
  · have h := hγ' P
    rwa [RingHom.mem_ker.1 hP, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h

section Bounds

variable {B : Type*} [CommRing B] {B₀ : Subring B} {ϖ : B}

private theorem eventually_pow_mul_mem [TopologicalSpace B] [IsTopologicalRing B]
    (ho : IsOpen (B₀ : Set B)) (hnil : IsTopologicallyNilpotent ϖ) (b : B) :
    ∀ᶠ n in atTop, ϖ ^ n * b ∈ B₀ := by
  have h : Tendsto (fun n ↦ ϖ ^ n * b) atTop (𝓝 0) := by
    simpa using Tendsto.mul_const b hnil
  exact h (ho.mem_nhds B₀.zero_mem)

-- A family of algebra maps that is bounded on generators is bounded on every element.
private theorem eventually_bounded {E S T : Type*} [CommRing E] [CommRing S] [Algebra E S]
    [Algebra E B] [TopologicalSpace B] [IsTopologicalRing B] (ho : IsOpen (B₀ : Set B))
    (hϖ : ϖ ∈ B₀) (hnil : IsTopologicallyNilpotent ϖ) (ψ : T → S →ₐ[E] B) {s : Set S}
    (hs : Algebra.adjoin E s = ⊤) (h : ∀ g ∈ s, ∀ᶠ n in atTop, ∀ t, ϖ ^ n * ψ t g ∈ B₀) (a : S) :
    ∀ᶠ n in atTop, ∀ t, ϖ ^ n * ψ t a ∈ B₀ := by
  have ha : a ∈ Algebra.adjoin E s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap e =>
    filter_upwards [eventually_pow_mul_mem ho hnil (algebraMap E B e)] with n hn t
    rwa [AlgHom.commutes]
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with n hx hy t
    rw [map_add, mul_add]
    exact B₀.add_mem (hx t) (hy t)
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx.exists
    obtain ⟨n, hn⟩ := hy.exists
    filter_upwards [eventually_ge_atTop (m + n)] with k hk t
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    have : ϖ ^ (m + n + l) * ψ t (x * y) = ϖ ^ l * ((ϖ ^ m * ψ t x) * (ϖ ^ n * ψ t y)) := by
      rw [map_mul]
      ring
    rw [this]
    exact B₀.mul_mem (B₀.pow_mem hϖ l) (B₀.mul_mem (hm t) (hn t))

private theorem sum_range_eq_add (hϖ : ϖ ∈ B₀) (w : ℕ → B) (hw : ∀ n, w n ∈ B₀) {n k : ℕ}
    (h : n ≤ k) : ∃ b ∈ B₀, ∑ j ∈ Finset.range k, ϖ ^ j * w j =
      (∑ j ∈ Finset.range n, ϖ ^ j * w j) + ϖ ^ n * b := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨0, B₀.zero_mem, by simp⟩
  | succ k h ih =>
    obtain ⟨b, hb, he⟩ := ih
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨b + ϖ ^ l * w (n + l), B₀.add_mem hb (B₀.mul_mem (B₀.pow_mem hϖ _) (hw _)), ?_⟩
    rw [Finset.sum_range_succ, he]
    ring

private theorem exists_tendsto_sum [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [CompleteSpace B] (ho : IsOpen (B₀ : Set B)) (hϖ : ϖ ∈ B₀)
    (hb : ∀ U ∈ 𝓝 (0 : B), ∃ n, ∀ b ∈ B₀, ϖ ^ n * b ∈ U) (w : ℕ → B) (hw : ∀ n, w n ∈ B₀) :
    ∃ s ∈ B₀, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ϖ ^ j * w j) atTop (𝓝 s) := by
  have hc : CauchySeq (fun n ↦ ∑ j ∈ Finset.range n, ϖ ^ j * w j) := by
    rw [cauchySeq_iff]
    intro V hV
    rw [uniformity_eq_comap_nhds_zero B] at hV
    obtain ⟨U, hU, hUV⟩ := hV
    obtain ⟨n, hn⟩ := hb U hU
    refine ⟨n, fun k hk l hl ↦ hUV ?_⟩
    obtain ⟨b, hb, he⟩ := sum_range_eq_add hϖ w hw hk
    obtain ⟨b', hb', he'⟩ := sum_range_eq_add hϖ w hw hl
    simp only [Set.mem_preimage, he, he']
    convert hn (b' - b) (B₀.sub_mem hb' hb) using 1
    ring
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hc
  have hcl : IsClosed (B₀ : Set B) := B₀.toAddSubgroup.isClosed_of_isOpen ho
  exact ⟨s, hcl.mem_of_tendsto hs (.of_forall fun n ↦
    B₀.sum_mem fun j _ ↦ B₀.mul_mem (B₀.pow_mem hϖ j) (hw j)), hs⟩

private theorem tendsto_mul_pow_zero [TopologicalSpace B] [IsTopologicalRing B] (hϖ : ϖ ∈ B₀)
    (hb : ∀ U ∈ 𝓝 (0 : B), ∃ n, ∀ b ∈ B₀, ϖ ^ n * b ∈ U) (x : B) (L : ℕ) (b : ℕ → B)
    (h : ∀ n, b n ∈ B₀) : Tendsto (fun n ↦ x * ϖ ^ (n + L) * b n) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n ↦ ϖ ^ (n + L) * b n) atTop (𝓝 0) := by
    intro U hU
    obtain ⟨n, hn⟩ := hb U hU
    rw [mem_map]
    filter_upwards [eventually_ge_atTop n] with k hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    have : ϖ ^ (n + l + L) * b (n + l) = ϖ ^ n * (ϖ ^ (l + L) * b (n + l)) := by ring
    simp only [Set.mem_preimage, this]
    exact hn _ (B₀.mul_mem (B₀.pow_mem hϖ _) (h _))
  simpa [mul_assoc] using h₀.const_mul x

end Bounds

section Newton

variable {E B N M : Type*} [CommRing E] [CommRing B] [Algebra E B] {B₀ : Subring B} {ϖ : B}
  [Fintype M] (γ : MvPolynomial N E →ₐ[E] MvPolynomial N E) (f : M → MvPolynomial N E)
  (a : N → M → MvPolynomial N E) (ha : ∀ i, γ (X i) = X i + ∑ k, a i k * f k)
  (q : M → M × M → MvPolynomial N E) (hq : ∀ j, γ (f j) = ∑ k, q j k * (f k.1 * f k.2))
  (c : N → B) (m l : ℕ)
  (bound : ∀ y : N → B, (∀ i, y i - c i ∈ B₀) →
    (∀ i k, ϖ ^ m * aeval y (a i k) ∈ B₀) ∧ ∀ j k, ϖ ^ m * aeval y (q j k) ∈ B₀)
  (x : B) (y₀ : N → B)

private noncomputable def iterates : ℕ → N → B
  | 0 => y₀
  | n + 1 => fun i ↦ aeval (iterates n) (γ (X i))

private theorem aeval_iterates_succ (n : ℕ) (P : MvPolynomial N E) :
    aeval (iterates γ y₀ (n + 1)) P = aeval (iterates γ y₀ n) (γ P) := by
  have h : aeval (iterates γ y₀ (n + 1)) = (aeval (iterates γ y₀ n)).comp γ := by
    ext i
    simp [iterates]
  exact DFunLike.congr_fun h P

include ha hq bound in
private theorem iterates_spec (hϖ : ϖ ∈ B₀) (hx : x ∈ B₀) (hy₀ : ∀ i, y₀ i - c i ∈ B₀)
    (hf₀ : ∀ j, ∃ b ∈ B₀, aeval y₀ (f j) = x * ϖ ^ (m + 1 + l) * b) (n : ℕ) :
    (∀ i, iterates γ y₀ n i - c i ∈ B₀) ∧
      (∀ j, ∃ b ∈ B₀, aeval (iterates γ y₀ n) (f j) = x * ϖ ^ (n + (m + 1 + l)) * b) ∧
      ∀ i, ∃ w ∈ B₀, iterates γ y₀ (n + 1) i =
        iterates γ y₀ n i + x * ϖ ^ (l + 1) * (ϖ ^ n * w) := by
  have step (n : ℕ) (h₁ : ∀ i, iterates γ y₀ n i - c i ∈ B₀)
      (h₂ : ∀ j, ∃ b ∈ B₀, aeval (iterates γ y₀ n) (f j) = x * ϖ ^ (n + (m + 1 + l)) * b) (i : N) :
      ∃ w ∈ B₀, iterates γ y₀ (n + 1) i =
        iterates γ y₀ n i + x * ϖ ^ (l + 1) * (ϖ ^ n * w) := by
    choose b hb hf using h₂
    refine ⟨∑ k, (ϖ ^ m * aeval (iterates γ y₀ n) (a i k)) * b k,
      B₀.sum_mem fun k _ ↦ B₀.mul_mem ((bound _ h₁).1 i k) (hb k), ?_⟩
    change aeval (iterates γ y₀ n) (γ (X i)) = _
    rw [ha, map_add, aeval_X, map_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, hf]
    ring
  induction n with
  | zero =>
    have hf : ∀ j, ∃ b ∈ B₀, aeval (iterates γ y₀ 0) (f j) = x * ϖ ^ (0 + (m + 1 + l)) * b := by
      simpa [iterates] using hf₀
    exact ⟨hy₀, hf, step 0 hy₀ hf⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    have h₁' (i) : iterates γ y₀ (n + 1) i - c i ∈ B₀ := by
      obtain ⟨w, hw, he⟩ := h₃ i
      rw [he, add_sub_right_comm]
      exact B₀.add_mem (h₁ i) (B₀.mul_mem (B₀.mul_mem hx (B₀.pow_mem hϖ _))
        (B₀.mul_mem (B₀.pow_mem hϖ _) hw))
    have h₂' (j) : ∃ b ∈ B₀, aeval (iterates γ y₀ (n + 1)) (f j) =
        x * ϖ ^ (n + 1 + (m + 1 + l)) * b := by
      choose b hb hf using h₂
      refine ⟨∑ k, (ϖ ^ m * aeval (iterates γ y₀ n) (q j k)) * (x * ϖ ^ (n + l) * (b k.1 * b k.2)),
        B₀.sum_mem fun k _ ↦ B₀.mul_mem ((bound _ h₁).2 j k)
          (B₀.mul_mem (B₀.mul_mem hx (B₀.pow_mem hϖ _)) (B₀.mul_mem (hb _) (hb _))), ?_⟩
      rw [aeval_iterates_succ, hq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, hf, hf]
      ring
    exact ⟨h₁', h₂', step _ h₁' h₂'⟩

include ha hq bound in
private theorem exists_newton_root [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [CompleteSpace B] [T2Space B] (ho : IsOpen (B₀ : Set B))
    (hb : ∀ U ∈ 𝓝 (0 : B), ∃ n, ∀ b ∈ B₀, ϖ ^ n * b ∈ U)
    (hϖ : ϖ ∈ B₀) (hx : x ∈ B₀) (hy₀ : ∀ i, y₀ i - c i ∈ B₀)
    (hf₀ : ∀ j, ∃ b ∈ B₀, aeval y₀ (f j) = x * ϖ ^ (m + 1 + l) * b) :
    ∃ s : N → B, (∀ i, s i ∈ B₀) ∧
      ∀ j, aeval (fun i ↦ y₀ i + x * ϖ ^ (l + 1) * s i) (f j) = 0 := by
  have spec := iterates_spec γ f a ha q hq c m l bound x y₀ hϖ hx hy₀ hf₀
  choose w hw hy using fun n ↦ (spec n).2.2
  choose s hs hl using fun i ↦ exists_tendsto_sum ho hϖ hb (fun n ↦ w n i) (fun n ↦ hw n i)
  have formula (n i) : iterates γ y₀ n i =
      y₀ i + x * ϖ ^ (l + 1) * ∑ j ∈ Finset.range n, ϖ ^ j * w j i := by
    induction n with
    | zero => simp [iterates]
    | succ n ih =>
      rw [hy, ih, Finset.sum_range_succ]
      ring
  have lim : Tendsto (iterates γ y₀) atTop (𝓝 fun i ↦ y₀ i + x * ϖ ^ (l + 1) * s i) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [formula]
    exact ((hl i).const_mul _).const_add _
  refine ⟨s, hs, fun j ↦ ?_⟩
  choose b hb' hf using fun n ↦ (spec n).2.1 j
  have cont : Continuous fun y : N → B ↦ aeval y (f j) := by
    simp only [aeval_def, ← eval_map]
    exact MvPolynomial.continuous_eval _
  exact tendsto_nhds_unique ((cont.tendsto _).comp lim)
    ((tendsto_mul_pow_zero hϖ hb x (m + 1 + l) b hb').congr fun n ↦ (hf n).symm)

end Newton

/-! ### Points near a rational point -/

section Points

variable {E O B : Type*} [Field E] [CommRing O] [Algebra E O] [CommRing B] [Algebra E B]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T2Space B]
  {B₀ : Subring B} {ϖ : B}

private theorem exists_algHom_of_dualNumber [Algebra.Smooth E O] (ho : IsOpen (B₀ : Set B))
    (hb : ∀ U ∈ 𝓝 (0 : B), ∃ n, ∀ b ∈ B₀, ϖ ^ n * b ∈ U) (hϖ : ϖ ∈ B₀) (hunit : IsUnit ϖ)
    (hnil : IsTopologicallyNilpotent ϖ) (τ : O →ₐ[E] DualNumber E) (hτ : ∃ o, (τ o).snd ≠ 0)
    (K : Ideal B) (hK : K ≠ ⊥) :
    ∃ φ : O →ₐ[E] B, (∀ o, φ o - algebraMap E B (τ o).fst ∈ K) ∧
      ∃ o, φ o ≠ algebraMap E B (τ o).fst := by
  -- a presentation, its equations `f`, and a Newton step
  obtain ⟨n, π, hπ, hfg⟩ := Algebra.FinitePresentation.out (R := E) (A := O)
  obtain ⟨γ, hγ, hγ'⟩ := exists_newton_step π hπ
  obtain ⟨M, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  replace hf : Ideal.span (Set.range f) = RingHom.ker π := hf
  have hfker (j) : π (f j) = 0 := RingHom.mem_ker.1 (hf ▸ Ideal.subset_span (Set.mem_range_self j))
  have ha (i : Fin n) : ∃ a : Fin M → MvPolynomial (Fin n) E, γ (X i) = X i + ∑ k, a k * f k := by
    have h := hγ (X i)
    rw [← hf] at h
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    simp only [smul_eq_mul] at ha
    exact ⟨a, by rw [ha]; ring⟩
  choose a ha using ha
  have hq (j : Fin M) : ∃ q : Fin M × Fin M → MvPolynomial (Fin n) E,
      γ (f j) = ∑ k, q k * (f k.1 * f k.2) := by
    have h := hγ' (f j) (hfker j)
    have hsq : RingHom.ker π ^ 2 =
        Ideal.span (Set.range fun k : Fin M × Fin M ↦ f k.1 * f k.2) := by
      rw [← hf, pow_two, Ideal.span_mul_span]
      congr 1
      ext z
      simp [Set.mem_mul]
    rw [hsq] at h
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    exact ⟨q, hq.symm⟩
  choose q hq using hq
  let c : Fin n → B := fun i ↦ algebraMap E B (τ (π (X i))).fst
  let v : Fin n → E := fun i ↦ (τ (π (X i))).snd
  -- a coordinate that moves
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hv
    obtain ⟨o, ho⟩ := hτ
    obtain ⟨P, rfl⟩ := hπ o
    refine ho ?_
    clear ho
    induction P using MvPolynomial.induction_on with
    | C e =>
      have : π (C e) = algebraMap E O e := π.commutes e
      rw [this, AlgHom.commutes]
      rfl
    | add P Q hP hQ => rw [map_add, map_add, TrivSqZeroExt.snd_add, hP, hQ, add_zero]
    | mul_X P i hP =>
      have : (τ (π (X i))).snd = 0 := hv i
      rw [map_mul, map_mul, DualNumber.snd_mul, hP, this]
      simp
  -- bounds on the unit ball around the base point, and on the line of the tangent vector
  let Y := {y : Fin n → B // ∀ i, y i - c i ∈ B₀}
  have hball (P : MvPolynomial (Fin n) E) :
      ∀ᶠ k in atTop, ∀ y : Y, ϖ ^ k * aeval y.1 P ∈ B₀ := by
    refine eventually_bounded ho hϖ hnil (fun y : Y ↦ aeval y.1)
      (MvPolynomial.adjoin_range_X) ?_ P
    rintro _ ⟨i, rfl⟩
    filter_upwards [eventually_pow_mul_mem ho hnil (c i)] with k hk y
    have : ϖ ^ k * aeval y.1 (X i : MvPolynomial (Fin n) E) =
        ϖ ^ k * c i + ϖ ^ k * (y.1 i - c i) := by
      rw [aeval_X]
      ring
    rw [this]
    exact B₀.add_mem hk (B₀.mul_mem (B₀.pow_mem hϖ k) (y.2 i))
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, (∀ i k, ∀ y : Y, ϖ ^ m * aeval y.1 (a i k) ∈ B₀) ∧
      ∀ j k, ∀ y : Y, ϖ ^ m * aeval y.1 (q j k) ∈ B₀ :=
    Eventually.exists (f := atTop)
      ((eventually_all.2 fun i ↦ eventually_all.2 fun k ↦ hball (a i k)).and
        (eventually_all.2 fun j ↦ eventually_all.2 fun k ↦ hball (q j k)))
  obtain ⟨l, hl⟩ := (eventually_pow_mul_mem ho hnil (algebraMap E B (v i₀)⁻¹)).exists
  choose r hr using fun j ↦ exists_quadratic (B := B) π τ (f j) (hfker j)
  have hline (P : Polynomial E) :
      ∀ᶠ k in atTop, ∀ x : B₀, ϖ ^ k * Polynomial.aeval x.1 P ∈ B₀ := by
    refine eventually_bounded ho hϖ hnil (fun x : B₀ ↦ Polynomial.aeval x.1)
      Polynomial.adjoin_X ?_ P
    rintro _ rfl
    refine .of_forall fun k x ↦ ?_
    rw [Polynomial.aeval_X]
    exact B₀.mul_mem (B₀.pow_mem hϖ k) x.2
  obtain ⟨m₁, hm₁'⟩ : ∃ m₁, ∀ j, ∀ x : B₀, ϖ ^ m₁ * Polynomial.aeval x.1 (r j) ∈ B₀ :=
    Eventually.exists (f := atTop) (eventually_all.2 fun j ↦ hline (r j))
  obtain ⟨m₂, hm₂'⟩ : ∃ m₂, ∀ i, ϖ ^ m₂ * algebraMap E B (v i) ∈ B₀ :=
    Eventually.exists (f := atTop) (eventually_all.2 fun i ↦ eventually_pow_mul_mem ho hnil _)
  -- a small nonzero element `x` of the ideal, and the root near the point at distance `x`
  obtain ⟨z, hz, hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨m₃, hm₃⟩ := (eventually_pow_mul_mem ho hnil z).exists
  let x := ϖ ^ (m + 1 + l + m₁ + m₂) * (ϖ ^ m₃ * z)
  have hxK : x ∈ K := K.mul_mem_left _ (K.mul_mem_left _ hz)
  have hxB : x ∈ B₀ := B₀.mul_mem (B₀.pow_mem hϖ _) hm₃
  have hx₀ : x ≠ 0 := by
    simp only [x, ← mul_assoc, ← pow_add]
    exact fun h ↦ hz₀ ((hunit.pow _).mul_right_eq_zero.1 h)
  let y₀ : Fin n → B := fun i ↦ c i + x * algebraMap E B (v i)
  obtain ⟨s, hs, hroot⟩ := exists_newton_root γ f a ha q hq c m l
    (fun y hy ↦ ⟨fun i k ↦ hm₁ i k ⟨y, hy⟩, fun j k ↦ hm₂ j k ⟨y, hy⟩⟩) x y₀ ho hb hϖ hxB
    (fun i ↦ by
      have : y₀ i - c i =
          ϖ ^ (m + 1 + l + m₁) * (ϖ ^ m₃ * z) * (ϖ ^ m₂ * algebraMap E B (v i)) := by
        simp only [y₀, x]
        ring
      rw [this]
      exact B₀.mul_mem (B₀.mul_mem (B₀.pow_mem hϖ _) hm₃) (hm₂' i))
    (fun j ↦ by
      refine ⟨ϖ ^ m₂ * (ϖ ^ m₃ * z) * (ϖ ^ m₁ * Polynomial.aeval x (r j)),
        B₀.mul_mem (B₀.mul_mem (B₀.pow_mem hϖ _) hm₃) (hm₁' j ⟨x, hxB⟩), ?_⟩
      have h := hr j x
      change aeval y₀ (f j) = _ at h
      rw [h]
      simp only [x]
      ring)
  let y : Fin n → B := fun i ↦ y₀ i + x * ϖ ^ (l + 1) * s i
  have hy (i) : y i - c i = x * (algebraMap E B (v i) + ϖ ^ (l + 1) * s i) := by
    simp only [y, y₀]
    ring
  have hker : RingHom.ker π ≤ RingHom.ker (aeval y : MvPolynomial (Fin n) E →ₐ[E] B) := by
    rw [← hf, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hroot j
  have hφ (P) : π.liftOfSurjective hπ (aeval y) hker (π P) = aeval y P :=
    AlgHom.liftOfSurjective_apply _ _ _ _ _
  refine ⟨π.liftOfSurjective hπ (aeval y) hker, fun o ↦ ?_, π (X i₀), fun h ↦ ?_⟩
  · obtain ⟨P, rfl⟩ := hπ o
    rw [hφ]
    have hcongr : (Ideal.Quotient.mkₐ E K).comp (aeval y) = (Ideal.Quotient.mkₐ E K).comp
        ((Algebra.ofId E B).comp ((TrivSqZeroExt.fstHom E E E).comp (τ.comp π))) := by
      ext i
      simp only [AlgHom.comp_apply, aeval_X]
      apply Ideal.Quotient.eq.2
      change y i - c i ∈ K
      rw [hy]
      exact K.mul_mem_right _ hxK
    exact Ideal.Quotient.eq.1 (DFunLike.congr_fun hcongr P)
  · rw [hφ, aeval_X] at h
    have h₀ : x * (algebraMap E B (v i₀) + ϖ ^ (l + 1) * s i₀) = 0 := by
      rw [← hy, sub_eq_zero]
      exact h
    let t := -((ϖ ^ l * algebraMap E B (v i₀)⁻¹) * s i₀)
    have ht : t ∈ B₀ := B₀.neg_mem (B₀.mul_mem hl (hs i₀))
    have hinv : algebraMap E B (v i₀) * algebraMap E B (v i₀)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hi₀, map_one]
    have hxt : x = x * (ϖ * t) := by
      linear_combination algebraMap E B (v i₀)⁻¹ * h₀ - x * hinv
    have hpow (k : ℕ) : x = x * ϖ ^ (k + 0) * t ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        nth_rewrite 1 [ih, hxt]
        ring
    exact hx₀ (tendsto_nhds_unique tendsto_const_nhds
      ((tendsto_mul_pow_zero hϖ hb x 0 (fun k ↦ t ^ k) fun k ↦ B₀.pow_mem ht k).congr
        fun k ↦ (hpow k).symm))

/-- **Points near a rational point of a smooth algebra.** Let `O` be a smooth algebra over a field
`E` with connected spectrum, and let `ε : O → E` be an `E`-algebra map with nonzero kernel. Let `B`
be an `E`-algebra with a complete Hausdorff ring topology, an open subring `B₀` that is bounded
(for every neighbourhood `U` of `0` there is a neighbourhood `V` of `0` with `v * b ∈ U` for `v ∈ V`
and `b ∈ B₀`), and a topologically nilpotent unit `ϖ`. Then for every nonzero ideal `K` of `B` there
is an `E`-algebra map `O → B` that is congruent modulo `K` to the composite of `ε` with the
scalars `E → B`, but not equal to it. -/
theorem exists_algHom_ne_of_ideal_ne_bot [Algebra.Smooth E O] [PreconnectedSpace (PrimeSpectrum O)]
    (ho : IsOpen (B₀ : Set B))
    (hb : ∀ U ∈ 𝓝 (0 : B), ∃ V ∈ 𝓝 (0 : B), ∀ v ∈ V, ∀ b ∈ B₀, v * b ∈ U)
    (hunit : IsUnit ϖ) (hnil : IsTopologicallyNilpotent ϖ)
    (ε : O →ₐ[E] E) (hε : RingHom.ker ε ≠ ⊥) (K : Ideal B) (hK : K ≠ ⊥) :
    ∃ φ : O →ₐ[E] B, φ ≠ (Algebra.ofId E B).comp ε ∧ ∀ o, φ o - algebraMap E B (ε o) ∈ K := by
  obtain ⟨n, hn, hn₁⟩ :=
    ((hnil.eventually_mem (ho.mem_nhds B₀.zero_mem)).and (eventually_ge_atTop 1)).exists
  have hnil' : IsTopologicallyNilpotent (ϖ ^ n) :=
    (hnil.comp (tendsto_id.const_mul_atTop' hn₁)).congr fun k ↦ pow_mul _ _ _
  obtain ⟨τ, hτ, hτ'⟩ := exists_dualNumber ε hε
  obtain ⟨φ, hφ, o, ho'⟩ := exists_algHom_of_dualNumber ho (ϖ := ϖ ^ n)
    (fun U hU ↦ by
      obtain ⟨V, hV, hVU⟩ := hb U hU
      obtain ⟨k, hk⟩ := hnil'.exists_pow_mem_of_mem_nhds hV
      exact ⟨k, hVU _ hk⟩) hn (hunit.pow n) hnil' τ hτ' K hK
  refine ⟨φ, fun h ↦ ho' ?_, fun o ↦ hτ o ▸ hφ o⟩
  rw [h, hτ]
  rfl

end Points

end Algebra.Smooth
