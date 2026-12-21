/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale separation of local excitatory–inhibitory eigenvalues

The local coupling matrix, similarity transform, and separated matrix describe disconnected
areas. The scale-separation theorem assumes at least one area (`0 < n`), that the inhibitory
diagonal `D_II` is strictly negative, uniformly bounded and bounded away from zero, that the
excitatory-to-inhibitory diagonal `D_IE` is uniformly bounded and bounded away from zero,
and that `D_EE` and `D_EI` are `O(ε)`.

The small parameter `ε` ranges over positive reals near `0` (`𝓝[>] 0`). Matrix orders are
taken entrywise because all blocks are diagonal.

Sources: S. Li and X.-J. Wang, "Hierarchical timescales in the neocortex: Mathematical
mechanism and biological insights", Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119,
Eqs. 1–5 and Proposition 1. https://doi.org/10.1073/pnas.2110274119
-/

@[expose] public section

namespace WantedExt.Biology.HierarchicalTimescalesWanted

open Filter Topology Asymptotics

/-- **Local coupling matrix.** The disconnected-areas coupling matrix
`D = ⟦D_EE, D_EI; D_IE, D_II⟧`, built from the diagonals `dEE`, `dEI`, `dIE`, `dII` of its
diagonal `n × n` blocks.

Source: S. Li and X.-J. Wang, *Hierarchical timescales in the neocortex: Mathematical mechanism
and biological insights*, Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119, Eqs. 1–5,
https://doi.org/10.1073/pnas.2110274119. -/
def localMatrix (n : ℕ) (dEE dEI dIE dII : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal dEE) (Matrix.diagonal dEI)
    (Matrix.diagonal dIE) (Matrix.diagonal dII)

/-- **Similarity transform matrix.** The similarity transform `P = ⟦I + AB, -A; -B, I⟧`, built
from the diagonals `A`, `B` of its diagonal `n × n` blocks.

Source: S. Li and X.-J. Wang, *Hierarchical timescales in the neocortex: Mathematical mechanism
and biological insights*, Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119, Proposition 1,
https://doi.org/10.1073/pnas.2110274119. -/
def simMatrix (n : ℕ) (A B : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (1 + Matrix.diagonal A * Matrix.diagonal B)
    (-Matrix.diagonal A) (-Matrix.diagonal B) 1

/-- **Scale-separated block matrix.** The block-diagonal matrix `Λ = ⟦Λ_U, 0; 0, Λ_L⟧`, built
from the diagonals `lamU`, `lamL` of its diagonal `n × n` blocks.

Source: S. Li and X.-J. Wang, *Hierarchical timescales in the neocortex: Mathematical mechanism
and biological insights*, Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119, Proposition 1,
https://doi.org/10.1073/pnas.2110274119. -/
def sepMatrix (n : ℕ) (lamU lamL : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal lamU) 0 0 (Matrix.diagonal lamL)

private theorem scalar_separation (a b c d : ℝ → ℝ)
    (hd : ∃ m M : ℝ, 0 < m ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      d ε < 0 ∧ m ≤ |d ε| ∧ |d ε| ≤ M)
    (hc : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |c ε| ≤ M)
    (ha : a =O[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hb : b =O[𝓝[>] (0 : ℝ)] fun ε => ε) :
    ∃ A B U L : ℝ → ℝ,
      (fun ε => A ε + b ε / d ε) =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 2) ∧
      (fun ε => B ε - c ε / d ε) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) ∧
      (fun ε => U ε - (a ε - b ε * c ε / d ε))
        =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 2) ∧
      (fun ε => L ε - (d ε + b ε * c ε / d ε))
        =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 2) ∧
      U =O[𝓝[>] (0 : ℝ)] (fun ε => ε) ∧
      L =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        b ε + (d ε - a ε) * A ε - c ε * A ε ^ 2 = 0 ∧
        c ε + (a ε - d ε + 2 * c ε * A ε) * B ε = 0 ∧
        U ε = a ε + c ε * A ε ∧ L ε = d ε - c ε * A ε := by
  obtain ⟨m, M, hm, hd⟩ := hd
  obtain ⟨C, hc⟩ := hc
  have hd0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), d ε ≠ 0 :=
    hd.mono fun _ h => ne_of_lt h.1
  have hdO : d =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound M
    filter_upwards [hd] with ε h
    simpa [Real.norm_eq_abs] using h.2.2
  have hiO : (fun ε => (d ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound m⁻¹
    filter_upwards [hd] with ε h
    simpa [Real.norm_eq_abs, abs_inv] using (inv_le_inv₀ (lt_of_lt_of_le hm h.2.1) hm).2 h.2.1
  have hcO : c =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound C
    filter_upwards [hc] with ε h
    simpa [Real.norm_eq_abs] using h
  let x := fun ε => a ε / d ε
  let y := fun ε => b ε * c ε / d ε ^ 2
  let q := fun ε => (1 - x ε) ^ 2 + 4 * y ε
  let r := fun ε => Real.sqrt (q ε)
  let z := fun ε => 1 - x ε + r ε
  let A := fun ε => -2 * (b ε / d ε) / z ε
  let B := fun ε => (c ε / d ε) / r ε
  let U := fun ε => a ε + c ε * A ε
  let L := fun ε => d ε - c ε * A ε
  have hxO : x =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    simpa [x, div_eq_mul_inv] using ha.mul hiO
  have hyO : y =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    simpa [y, div_eq_mul_inv] using (hb.mul hcO).mul (hiO.pow 2)
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 0) := hxO.trans_tendsto ht
  have hy : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 0) := hyO.trans_tendsto ht
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [q] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hx).pow 2).add (hy.const_mul 4)
  have hr : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [r] using hq.sqrt
  have hz : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    simpa [z, show (1 : ℝ) + 1 = 2 by norm_num] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hx).add hr
  have hr0 := hr.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
  have hz0 := hz.eventually_ne (by norm_num : (2 : ℝ) ≠ 0)
  have hq0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ q ε :=
    (hq.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))).mono
      fun _ h => le_of_lt h
  have hr2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ε ^ 2 = q ε :=
    hq0.mono fun _ h => Real.sq_sqrt h
  have hirO : (fun ε => (r ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    (hr.inv₀ (by norm_num)).isBigO_one ℝ
  have hizO : (fun ε => (z ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    (hz.inv₀ (by norm_num)).isBigO_one ℝ
  have hir1O : (fun ε => (1 + r ε)⁻¹)
      =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    ((tendsto_const_nhds.add hr).inv₀ (by norm_num)).isBigO_one ℝ
  have hx2O : (fun ε => x ε ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    simpa [pow_two] using hxO.mul (hx.isBigO_one ℝ)
  have hr1O : (fun ε => r ε - 1) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    have h := (((hxO.const_mul_left (-2)).add hx2O).add
      (hyO.const_mul_left 4)).mul hir1O
    apply h.congr' _ (Eventually.of_forall fun _ => mul_one _)
    filter_upwards [hr2, hr.eventually_ne (by norm_num : (1 : ℝ) ≠ -1)] with ε he hn
    dsimp only [q] at he
    have hn' : 1 + r ε ≠ 0 := by intro h; apply hn; linarith
    field_simp [hn']
    nlinarith only [he]
  have hz2O : (fun ε => z ε - 2) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    apply (hr1O.sub hxO).congr' _ (Eventually.of_forall fun _ => rfl)
    exact Eventually.of_forall fun ε => by dsimp [z]; ring
  have hbdO : (fun ε => b ε / d ε) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    simpa [div_eq_mul_inv] using hb.mul hiO
  have hcdO : (fun ε => c ε / d ε) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    simpa [div_eq_mul_inv] using hcO.mul hiO
  have hAO : A =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    simpa [A, div_eq_mul_inv] using (hbdO.const_mul_left (-2)).mul hizO
  have hA2O : (fun ε => A ε + b ε / d ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 2) := by
    have h := (hbdO.mul hz2O).mul hizO
    apply h.congr' _ (Eventually.of_forall fun ε => by simp [pow_two])
    filter_upwards [hz0] with ε hn
    dsimp [A]
    field_simp
    ring
  have hB1O : (fun ε => B ε - c ε / d ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    have h := (hcdO.mul hr1O.neg_left).mul hirO
    apply h.congr' _ (Eventually.of_forall fun _ => by simp)
    filter_upwards [hr0] with ε hn
    dsimp [B]
    field_simp
    ring
  have hUO : U =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    simpa [U] using ha.add (by simpa using hcO.mul hAO)
  have hLO : L =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    have hA1O := (hAO.trans_tendsto ht).isBigO_one ℝ
    simpa [L] using hdO.sub (by simpa using hcO.mul hA1O)
  refine ⟨A, B, U, L, hA2O, hB1O, ?_, ?_, hUO, hLO, ?_⟩
  · apply (hcO.mul hA2O).congr' _ (Eventually.of_forall fun _ => by simp)
    exact Eventually.of_forall fun ε => by dsimp [U]; ring
  · apply (hcO.mul hA2O).neg_left.congr' _ (Eventually.of_forall fun _ => by simp)
    exact Eventually.of_forall fun ε => by dsimp [L]; ring
  · filter_upwards [hd0, hr0, hz0, hr2] with ε hd hr hz he
    have hz' : d ε - a ε + d ε * r ε ≠ 0 := by
      have hh := mul_ne_zero hd hz
      convert hh using 1
      dsimp [z, x]
      field_simp [hd]
    have he' : d ε ^ 2 * r ε ^ 2 = (d ε - a ε) ^ 2 + 4 * b ε * c ε := by
      dsimp [q, x, y] at he
      field_simp [hd] at he
      nlinarith only [he]
    refine ⟨?_, ?_, rfl, rfl⟩
    · dsimp [A, z, x]
      field_simp [hd, hz']
      nlinarith only [he', congrArg (fun v => b ε * v) he']
    · dsimp [A, B, z, x]
      field_simp [hd, hr, hz']
      nlinarith only [he', congrArg (fun v => c ε * v) he']

private theorem simMatrix_det (n : ℕ) (A B : Fin n → ℝ) :
    (simMatrix n A B).det = 1 := by
  have h : simMatrix n A B =
      Matrix.fromBlocks 1 (-Matrix.diagonal A) 0 1 *
        Matrix.fromBlocks 1 0 (-Matrix.diagonal B) 1 := by
    simp [simMatrix, Matrix.fromBlocks_multiply]
  rw [h, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂]
  simp

private theorem column_eigenvalue {n : ℕ}
    (D P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) (hP : IsUnit P.det)
    (hDP : D * P = P * Matrix.diagonal v) (j : Fin n ⊕ Fin n) :
    Module.End.HasEigenvalue (Matrix.mulVecLin D) (v j) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := P.mulVec (Pi.single j 1))
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  constructor
  · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hDP]
    rw [← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single]
    simp
  · intro h
    have hh := congrArg (fun w => P⁻¹.mulVec w) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP] at hh
    have hhj := congrFun hh j
    simp at hhj

private theorem matrix_separation (n : ℕ) (a b c d A B U L : Fin n → ℝ)
    (hA : ∀ i, b i + (d i - a i) * A i - c i * A i ^ 2 = 0)
    (hB : ∀ i, c i + (a i - d i + 2 * c i * A i) * B i = 0)
    (hU : ∀ i, U i = a i + c i * A i)
    (hL : ∀ i, L i = d i - c i * A i) :
    IsUnit (simMatrix n A B).det ∧
      localMatrix n a b c d = simMatrix n A B * sepMatrix n U L *
        (simMatrix n A B)⁻¹ ∧
      (∀ i, Module.End.HasEigenvalue (Matrix.mulVecLin (localMatrix n a b c d)) (U i)) ∧
      (∀ i, Module.End.HasEigenvalue (Matrix.mulVecLin (localMatrix n a b c d)) (L i)) := by
  have hP : IsUnit (simMatrix n A B).det := by rw [simMatrix_det]; exact isUnit_one
  have hDP : localMatrix n a b c d * simMatrix n A B =
      simMatrix n A B * sepMatrix n U L := by
    simp only [localMatrix, simMatrix, sepMatrix, Matrix.fromBlocks_multiply,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero, add_zero]
    apply Matrix.fromBlocks_inj.mpr
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
      simp only [Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.neg_apply,
        Matrix.diagonal_apply] <;> split_ifs with h
    all_goals try simp
    all_goals subst j
    all_goals simp only [hU, hL]
    all_goals nlinarith only [hA i, hB i,
      congrArg (fun t => t * B i) (hA i), congrArg (fun t => t * A i) (hB i)]
  have hdiag : sepMatrix n U L = Matrix.diagonal (Sum.elim U L) := by
    ext i j
    cases i <;> cases j <;> simp [sepMatrix, Matrix.diagonal_apply]
  have hDP' := hDP
  rw [hdiag] at hDP'
  refine ⟨hP, ?_, ?_, ?_⟩
  · calc
      localMatrix n a b c d = localMatrix n a b c d *
          (simMatrix n A B * (simMatrix n A B)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
      _ = simMatrix n A B * sepMatrix n U L * (simMatrix n A B)⁻¹ := by
        rw [← Matrix.mul_assoc, hDP]
  · intro i
    exact column_eigenvalue (localMatrix n a b c d) (simMatrix n A B)
      (Sum.elim U L) hP hDP' (Sum.inl i)
  · intro i
    exact column_eigenvalue (localMatrix n a b c d) (simMatrix n A B)
      (Sum.elim U L) hP hDP' (Sum.inr i)

/-- **Scale separation of local excitatory–inhibitory eigenvalues** (Li and Wang 2022,
Proposition 1, disconnected areas). Assume `0 < n`. Let the diagonal blocks of `D` satisfy, for
small positive `ε`: `D_II` has strictly negative diagonal entries bounded and bounded away from `0`
uniformly in `ε` (`hII`); `D_IE` has diagonal entries bounded and bounded away from `0`
uniformly in `ε` (`hIE`); `D_EE = O(ε)` (`hEE`); `D_EI = O(ε)` (`hEI`). Then there are
diagonals `A`, `B`, `lamU`, `lamL` with `A = -D_EI D_II⁻¹ + O(ε²)`,
`B = D_IE D_II⁻¹ + O(ε)`, `Λ_U = D_EE - D_EI D_II⁻¹ D_IE + O(ε²) = O(ε)` and
`Λ_L = D_II + D_EI D_II⁻¹ D_IE + O(ε²) = O(1)`, such that for small positive `ε` the matrix
`P` is invertible, `D = PΛP⁻¹`, and `D` has the `n` eigenvalues `Λ_U` of order `O(ε)` and
the `n` eigenvalues `Λ_L` of order `O(1)`.

Source: Li and Wang (2022), Proposition 1. -/
public theorem eigenvalue_scale_separation {n : ℕ} (hn : 0 < n)
    (dEE dEI dIE dII : ℝ → Fin n → ℝ)
    (hII : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      dII ε i < 0 ∧ c ≤ |dII ε i| ∧ |dII ε i| ≤ C)
    (hIE : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      c ≤ |dIE ε i| ∧ |dIE ε i| ≤ C)
    (hEE : ∀ i, (fun ε => dEE ε i) =O[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hEI : ∀ i, (fun ε => dEI ε i) =O[𝓝[>] (0 : ℝ)] fun ε => ε) :
    ∃ A B lamU lamL : ℝ → Fin n → ℝ,
      (∀ i, (fun ε => A ε i + dEI ε i / dII ε i)
        =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2)
      ∧ (∀ i, (fun ε => B ε i - dIE ε i / dII ε i)
        =O[𝓝[>] (0 : ℝ)] fun ε => ε)
      ∧ (∀ i, (fun ε => lamU ε i - (dEE ε i - dEI ε i * dIE ε i / dII ε i))
        =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2)
      ∧ (∀ i, (fun ε => lamL ε i - (dII ε i + dEI ε i * dIE ε i / dII ε i))
        =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2)
      ∧ (∀ i, (fun ε => lamU ε i) =O[𝓝[>] (0 : ℝ)] fun ε => ε)
      ∧ (∀ i, (fun ε => lamL ε i) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ))
      ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (IsUnit (simMatrix n (A ε) (B ε)).det
          ∧ localMatrix n (dEE ε) (dEI ε) (dIE ε) (dII ε)
            = simMatrix n (A ε) (B ε) * sepMatrix n (lamU ε) (lamL ε)
              * (simMatrix n (A ε) (B ε))⁻¹
          ∧ (∀ i, Module.End.HasEigenvalue
              (Matrix.mulVecLin (localMatrix n (dEE ε) (dEI ε) (dIE ε) (dII ε)))
              (lamU ε i))
          ∧ (∀ i, Module.End.HasEigenvalue
              (Matrix.mulVecLin (localMatrix n (dEE ε) (dEI ε) (dIE ε) (dII ε)))
              (lamL ε i)))
    := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hs (i : Fin (k + 1)) := scalar_separation
    (fun ε => dEE ε i) (fun ε => dEI ε i) (fun ε => dIE ε i) (fun ε => dII ε i)
    (by
      obtain ⟨m, M, hm, hh⟩ := hII
      exact ⟨m, M, hm, hh.mono fun ε h => h i⟩)
    (by
      obtain ⟨m, M, hm, hh⟩ := hIE
      exact ⟨M, hh.mono fun ε h => (h i).2⟩) (hEE i) (hEI i)
  choose A B U L hA hB hU hL hUO hLO hEq using hs
  refine ⟨fun ε i => A i ε, fun ε i => B i ε,
    fun ε i => U i ε, fun ε i => L i ε, hA, hB, hU, hL, hUO, hLO, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hEq] with ε h
  exact matrix_separation (k + 1) _ _ _ _ _ _ _ _
    (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2.1) (fun i => (h i).2.2.2)

end WantedExt.Biology.HierarchicalTimescalesWanted
