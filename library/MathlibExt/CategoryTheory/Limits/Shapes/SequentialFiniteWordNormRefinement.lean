/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativePeriodNormMaps
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialActualPeriodTransport

/-!
# Actual repeated finite words and geometric relation factorization

For an original length-\(d>0\) word \(w\), repeat its actual cyclic letters in a
word of length \(dk\). The weighted block sum and geometric endomorphism-ring
identity prove
\[
\rho_{dk}=\rho_dN_{d,k}(t).
\]
This is an equation of the original pair-to-coefficient morphisms, not a
comparison square imposed as an input. The repeated word has the same actual
infinite cyclic extension, so original same-word period models remain available.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM uW

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **The actual repeated finite word.** Let \(M,N\) be \(R\)-modules,
\(d>0\), and \(w:\operatorname{Fin}(d)\to\operatorname{Hom}(N,M)\). For any
number of blocks \(k\), retain the original actual cyclic letters:
\[
w^{[k]}_i=w_{i\bmod d},\qquad i\in\operatorname{Fin}(dk).
\]
The same maps, rather than new representatives or assumed coefficient squares,
form the repeated word.

Source: derived here. -/
def repeatedWord {M N : ModuleCat.{vM} R} {d : ℕ} (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (k : ℕ) (i : Fin (d * k)) : N ⟶ M :=
  cyclicWord hd w i.val

private theorem range_sum_eq_fin_sum {W : Type uW} [AddCommMonoid W]
    (f : ℕ → W) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) = ∑ i : Fin n, f i.val := by
  symm
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.2 i.isLt
  · intro i hi j hj h
    exact Fin.ext h
  · intro i hi
    exact ⟨⟨i, Finset.mem_range.1 hi⟩, Finset.mem_univ _, rfl⟩
  · intro i hi
    rfl

/-- **The actual repeated finite-word weighted sum.** For \(M,N,t,d,w\)
with \(d>0\), the original repeated finite letters satisfy
\[
\sum_{i<dk}w^{[k]}_it^i=\left(\sum_{i<d}w_it^i\right)N_{d,k}(t).
\]
The ring and carrier universes are independent. This follows from the actual
periodic block-sum theorem applied to the native endomorphism module.

Source: derived here. -/
theorem repeatedWord_sum {M N : ModuleCat.{vM} R} (t : M ⟶ M)
    {d : ℕ} (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) :
    (∑ i : Fin (d * k), repeatedWord hd w k i ≫ ((End.of t) ^ i.val).asHom) =
      (∑ i : Fin d, w i ≫ ((End.of t) ^ i.val).asHom) ≫ normMap t d k := by
  have h := repeated_weighted_sum (End.of t) (cyclicWord hd w) d
    (cyclicWord_period hd w) k
  simp only [End.smul_right] at h
  rw [range_sum_eq_fin_sum _ (d * k), range_sum_eq_fin_sum _ d] at h
  simpa only [repeatedWord, cyclicWord_fin, normMap] using h

/-- **The actual finite-word relation factorization.** For \(M,N,t,d,w\)
with \(d>0\) and any \(k\in\mathbb N\),
\[
\rho_{dk}(w^{[k]})=\rho_d(w)N_{d,k}(t).
\]
Both sides are original morphisms \(M\times N\to M\). The proof combines the
actual repeated weighted sum with the native geometric endomorphism identity.
No factorization or outcome square is assumed.

Source: derived here. -/
theorem finiteRelation_repeatedWord (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) :
    finiteRelation M N t (d * k) (repeatedWord hd w k) =
      finiteRelation M N t d w ≫ normMap t d k := by
  rw [finiteRelation, finiteRelation, Preadditive.sub_comp, Category.assoc,
    one_sub_power_comp_norm, Category.assoc, ← repeatedWord_sum t hd w k]

/-- **The repeated finite word has the original infinite cyclic extension.**
For \(M,N,w\), \(d>0\), and \(k>0\),
\[
\operatorname{cyc}_{dk}(w^{[k]})(n)=\operatorname{cyc}_d(w)(n).
\]
The original actual period \(d\) gives period \(dk\); the equality follows
from the proved periodic remainder readout, not an assumed word equivalence.

Source: derived here. -/
theorem repeatedWord_cyclic {M N : ModuleCat.{vM} R} {d : ℕ}
    (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) (hk : 0 < k) (n : ℕ) :
    cyclicWord (Nat.mul_pos hd hk) (repeatedWord hd w k) n = cyclicWord hd w n := by
  change cyclicWord hd w (n % (d * k)) = cyclicWord hd w n
  exact (periodic_mod (cyclicWord hd w) (d * k) (Nat.mul_pos hd hk)
    (fun i => word_period_mul (cyclicWord hd w) d (cyclicWord_period hd w) k i) n).symm

/-- **The repeated relation is the original larger-period relation.**
For \(M,N,t,w\), \(d>0\), and \(k>0\),
\[
\rho_{dk}(w^{[k]})=\rho_{dk}(\operatorname{cyc}_d w).
\]
The right side is the original infinite-word fold relation at its proved
larger period; no new tower or output isomorphism is inserted.

Source: derived here. -/
theorem relation_repeatedWord (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) (hk : 0 < k) :
    relation M N t (cyclicWord hd w) (d * k) =
      finiteRelation M N t (d * k) (repeatedWord hd w k) := by
  have hw : cyclicWord (Nat.mul_pos hd hk) (repeatedWord hd w k) = cyclicWord hd w := by
    funext n
    exact repeatedWord_cyclic hd w k hk n
  simpa only [hw] using relation_cyclic M N t (d * k) (Nat.mul_pos hd hk)
    (repeatedWord hd w k)

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
