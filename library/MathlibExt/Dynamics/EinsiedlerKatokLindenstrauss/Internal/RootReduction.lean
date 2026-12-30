/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.ChainCase
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.LowEntropy

/-!
# Exceptions to Littlewood's conjecture: reduction to pairs of roots

For a measure `μ` on the space of lattices, a root subgroup `U_{ij}` is *trivial* when, for some
conull set `X'`, no `u_{ij}(r)` with `r ≠ 0` carries a point of `X'` into `X'`.

For a diagonal-invariant probability measure carried by a compact diagonal-invariant set `K₀`, a
regular diagonal element, one with three distinct exponents, has zero entropy exactly when its
contracted root subgroups are trivial. Entropy is unchanged by inversion. Hence positive entropy of
a regular element gives a nontrivial chain `(i, j)`, `(j, k)` with three distinct indices or exactly
one opposite pair of nontrivial roots. If the measure is ergodic and `K₀ ⊆ K δ` for some `δ > 0`,
both alternatives are impossible (`false_of_entropy_pos`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy (ksEntropy)
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
open scoped ENNReal Matrix

/-- Root combinatorics: if for each ordering of the three indices a root that increases it can only
be in `N` together with one that decreases it, then `N` contains a chain or is a pair of opposite
roots, as soon as it contains a root. -/
private theorem chain_or_opposite (N : Fin 3 → Fin 3 → Prop)
    (h : ∀ v : Fin 3 → ℝ, Function.Injective v → v 0 + v 1 + v 2 = 0 →
      ∀ i j, i ≠ j → N i j → v i < v j → ∃ k l, k ≠ l ∧ N k l ∧ v l < v k)
    {a b : Fin 3} (hab : a ≠ b) (hN : N a b) :
    (∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ N i j ∧ N j k) ∨
      (N b a ∧ ∀ i j, i ≠ j → (i, j) ≠ (a, b) → (i, j) ≠ (b, a) → ¬ N i j) := by
  have hthird : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ d, d = a ∨ d = b ∨ d = c := by
    decide
  obtain ⟨c, hca, hcb, hall⟩ := hthird a b hab
  have hord : ∀ p q r : ℝ, p ≠ q → p ≠ r → q ≠ r → p + q + r = 0 → p < q →
      (N b a ∧ q > p) ∨ (N a c ∧ r < p) ∨ (N c a ∧ p < r) ∨ (N b c ∧ r < q) ∨ (N c b ∧ q < r) := by
    intro p q r hpq hpr hqr hsum hlt
    set v : Fin 3 → ℝ := fun d ↦ if d = a then p else if d = b then q else r with hv
    have va : v a = p := by simp [hv]
    have vb : v b = q := by simp [hv, hab.symm]
    have vc : v c = r := by simp [hv, hca, hcb]
    have hinj : Function.Injective v := by
      intro d e hde
      rcases hall d with rfl | rfl | rfl <;> rcases hall e with rfl | rfl | rfl <;>
        simp_all
    have hs : v 0 + v 1 + v 2 = 0 := by
      have hperm : ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b → ∀ v : Fin 3 → ℝ,
          v 0 + v 1 + v 2 = v a + v b + v c := by
        intro a b c h1 h2 h3 v
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl |
            (dsimp; ring)
      rw [hperm a b c hab hca hcb v, va, vb, vc, hsum]
    obtain ⟨k, l, hkl, hNkl, hvkl⟩ := h v hinj hs a b hab hN (by rw [va, vb]; exact hlt)
    rcases hall k with rfl | rfl | rfl <;> rcases hall l with rfl | rfl | rfl <;>
      simp only [va, vb, vc] at hvkl <;> first | exact absurd rfl hkl | (exfalso; linarith) | tauto
  by_cases hchain : ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ N i j ∧ N j k
  · exact Or.inl hchain
  have hno : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → N i j → ¬ N j k := fun i j k h1 h2 h3 h4 h5 ↦
    hchain ⟨i, j, k, h1, h2, h3, h4, h5⟩
  have nbc : ¬ N b c := hno a b c hab hcb.symm hca.symm hN
  have nca : ¬ N c a := fun h' ↦ hno c a b hca hab hcb h' hN
  have hba : N b a := by
    rcases hord (-1) 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) with h' | h' | h' | h' | h'
    · exact h'.1
    · linarith [h'.2]
    · exact absurd h'.1 nca
    · exact absurd h'.1 nbc
    · have h2 := hord (-1) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      rcases h2 with h2 | h2 | h2 | h2 | h2
      · exact h2.1
      · linarith [h2.2]
      · exact absurd h2.1 nca
      · exact absurd h2.1 nbc
      · linarith [h2.2]
  have nac : ¬ N a c := hno b a c hab.symm hca.symm hcb.symm hba
  have ncb : ¬ N c b := fun h' ↦ hno c b a hcb hab.symm hca h' hba
  refine Or.inr ⟨hba, fun i j hij h1 h2 ↦ ?_⟩
  rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | exact absurd rfl h1 | exact absurd rfl h2 | assumption

/-- For a diagonal-invariant probability measure, a diagonal element and its inverse have the same
entropy. -/
private theorem ksEntropy_neg (μ : Measure X) [IsProbabilityMeasure μ] (hinv : AInv μ) (s t : ℝ) :
    ksEntropy μ (fun x ↦ aG s t • x) = ksEntropy μ (fun x ↦ aG (-s) (-t) • x) := by
  refine (ksEntropy_eq_of_leftInverse (hinv s t) (hinv (-s) (-t)).measurable fun x ↦ ?_).symm
  rw [smul_smul, aG_neg_mul, one_smul]

private theorem ex_neg (s t : ℝ) (i : Fin 3) : ex (-s) (-t) i = -ex s t i := by
  fin_cases i <;> simp [ex]
  ring

/-- No regular diagonal element, that is, none with three distinct exponents, has positive entropy
for an ergodic diagonal-invariant probability measure carried by a compact diagonal-invariant set of
lattices without nonzero vectors shorter than some `δ > 0`. -/
theorem false_of_entropy_pos {δ : ℝ} (hδ : 0 < δ) (μ : Measure X) [IsProbabilityMeasure μ]
    (hinv : AInv μ) (herg : AErg μ) {K₀ : Set X} (hK₀ : IsCompact K₀) (hKδ : K₀ ⊆ K δ)
    (hμK : μ K₀ = 1)
    (hmaps : ∀ s t, ∀ x ∈ K₀, aG s t • x ∈ K₀) {s t : ℝ}
    (hreg : Function.Injective (ex s t)) (hpos : 0 < ksEntropy μ (fun x ↦ aG s t • x)) : False := by
  set N : Fin 3 → Fin 3 → Prop := fun i j ↦ ∃ h : i ≠ j, ¬ IsTrivialRoot μ h with hN
  have hex : ∀ s t : ℝ, Function.Injective (ex s t) → 0 < ksEntropy μ (fun x ↦ aG s t • x) →
      ∃ k l, k ≠ l ∧ N k l ∧ ex s t k < ex s t l := by
    intro s t hreg hpos
    by_contra! hno
    refine hpos.ne' (ksEntropy_eq_zero_of_isTrivialRoot μ hinv hK₀ hμK (hmaps s t) hreg
      fun i j hij hlt ↦ ?_)
    by_contra hnt
    exact absurd hlt (not_lt.2 (hno i j hij ⟨hij, hnt⟩))
  obtain ⟨a, b, hab, hNab, -⟩ := hex s t hreg hpos
  have hstep : ∀ v : Fin 3 → ℝ, Function.Injective v → v 0 + v 1 + v 2 = 0 →
      ∀ i j, i ≠ j → N i j → v i < v j → ∃ k l, k ≠ l ∧ N k l ∧ v l < v k := by
    intro v hv hsum i j hij ⟨_, hnt⟩ hlt
    have hvex : ∀ d, ex (v 1) (v 2) d = v d := by
      intro d
      fin_cases d <;> simp [ex]
      linarith
    have hpos' : 0 < ksEntropy μ (fun x ↦ aG (-v 1) (-v 2) • x) := by
      rw [← ksEntropy_neg μ hinv]
      refine pos_iff_ne_zero.2 fun h0 ↦ hnt ?_
      exact isTrivialRoot_of_ksEntropy_eq_zero μ hinv hK₀ hμK (hmaps _ _) h0 hij
        (by rw [hvex, hvex]; exact hlt)
    obtain ⟨k, l, hkl, hNkl, hlt'⟩ := hex _ _ (fun d e hde ↦ hv (by
      rw [ex_neg, ex_neg, hvex, hvex] at hde
      exact neg_injective hde)) hpos'
    rw [ex_neg, ex_neg, hvex, hvex] at hlt'
    exact ⟨k, l, hkl, hNkl, by linarith⟩
  rcases chain_or_opposite N hstep hab hNab with
    ⟨i, j, k, hij, hjk, hik, ⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨-, hrest⟩
  · exact false_of_chain hδ μ hinv herg hK₀ hKδ hμK hmaps hij hjk hik h1 h2
  · obtain ⟨_, hab'⟩ := hNab
    have hthird : ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b := by decide
    obtain ⟨c, hca, hcb⟩ := hthird a b
    have htriv : ∀ (i j : Fin 3) (hij : i ≠ j), (i, j) ≠ (a, b) → (i, j) ≠ (b, a) →
        IsTrivialRoot μ hij := fun i j hij h1 h2 ↦ by
      by_contra hnt
      exact hrest i j hij h1 h2 ⟨hij, hnt⟩
    exact hab' (isTrivialRoot_of_trivial hδ μ hinv herg hK₀ hKδ hμK hmaps hab hca.symm hcb
      (htriv a c hca.symm (by simp [hcb]) (by simp [hab])) (htriv c b hcb (by simp [hca])
        (by simp [hcb])))

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
