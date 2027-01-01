/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
-- Reuse the orbit, ordered restriction, and splicing lemmas from the convolution proof.
import all MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import Mathlib.RingTheory.PowerSeries.Exp
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Removing short cycles from the excedance generating function

The labels belonging to cycles of length at most the cutoff form a distinguished subset.
Choosing that subset becomes multiplication of exponential generating functions. Removing
the short-cycle factor amounts to substituting the negative of its exponent; at cutoff one,
the short-cycle permutations are just the identities.

The resulting formula is [Rakotoson and Rakotondrajao, Theorem 32, equation (32),
p. 17](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=17).
-/

namespace MetaMathlibExt.ShortCycleExclusion

open Finset Equiv Equiv.Perm PowerSeries

-- Split a permutation at the union of all its short cycles. Unlike choosing one
-- marked cycle, this cut is canonical even when one of the two sides is empty.
private lemma short_iff {n r : ℕ} (p : Perm (Fin n)) :
    IsRMinusAssociatedCyclePerm r n p ↔ ∀ x, (orbitFinset p x).card ≤ r := by
  rw [MetaMathlibExt.isRMinusAssociatedCyclePerm_iff_card_sameCycle_le]
  apply forall_congr'; intro x
  have e : orbitFinset p x = Finset.univ.filter (p.SameCycle x) := by
    ext y; simp [mem_orbitFinset]
  rw [e]

private noncomputable def shortLabels {n} (r : ℕ) (σ : Perm (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun x => (orbitFinset σ x).card ≤ r

private lemma mem_shortLabels {n r} (σ : Perm (Fin n)) (x) :
    x ∈ shortLabels r σ ↔ (orbitFinset σ x).card ≤ r := by classical simp [shortLabels]

private abbrev Short (r n : ℕ) := {p : Perm (Fin n) // IsRMinusAssociatedCyclePerm r n p}
private abbrev Long (r n : ℕ) := {p : Perm (Fin n) // IsRAssociatedCyclePerm r n p}
private abbrev Cut (r n : ℕ) := Σ S : Finset (Fin n), Short r S.card × Long r Sᶜ.card
private noncomputable def uncut {r n : ℕ} (z : Cut r n) :=
  spliceBlocks z.1 rfl rfl z.2.1.val z.2.2.val

private lemma labels_uncut {r n} (z : Cut r n) : shortLabels r (uncut z) = z.1 := by
  rcases z with ⟨S, ⟨p, hp⟩, ⟨q, hq⟩⟩
  ext x; rw [mem_shortLabels]; change (orbitFinset (spliceBlocks S rfl rfl p q) x).card ≤ r ↔ x ∈ S
  by_cases hx : x ∈ S
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hx
    rw [← spliceBlocks_orbit_left, Finset.card_map]
    exact iff_of_true ((short_iff p).mp hp y) hx
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by simpa using hx
    rw [← spliceBlocks_orbit_right, Finset.card_map]
    exact iff_of_false ((associated_iff_orbitFinset r _ q).mp hq y).not_ge hx

private lemma uncut_injective (r n : ℕ) : Function.Injective (uncut (r := r) (n := n)) := by
  rintro ⟨s, p, q⟩ ⟨t, u, v⟩ h
  have eq := congrArg (shortLabels r) h
  rw [labels_uncut, labels_uncut] at eq
  change s = t at eq; subst t
  have h' := @spliceBlocks_injective n s.card sᶜ.card s rfl rfl (p.val, q.val) (u.val, v.val) h
  have ep : p = u := Subtype.ext (congrArg Prod.fst h')
  have eq : q = v := Subtype.ext (congrArg Prod.snd h')
  cases ep; cases eq; rfl

private lemma uncut_surjective (r n : ℕ) : Function.Surjective (uncut (r := r) (n := n)) := by
  intro σ
  let S := shortLabels r σ
  have preserved (i) : σ i ∈ S ↔ i ∈ S := by
    have he : orbitFinset σ (σ i) = orbitFinset σ i := by
      ext x; simp only [mem_orbitFinset, sameCycle_apply_left]
    simp only [S, mem_shortLabels, he]
  let p := restrictBlock S rfl σ preserved
  let q := restrictBlock Sᶜ rfl σ (fun x =>
    by simpa only [Finset.mem_compl] using not_congr (preserved x))
  have he : spliceBlocks S rfl rfl p q = σ := spliceBlocks_restrictBlock S rfl rfl σ preserved
  have hp : IsRMinusAssociatedCyclePerm r S.card p := by
    apply (short_iff p).mpr; intro x
    have h : (orbitFinset σ (S.orderEmbOfFin rfl x)).card ≤ r :=
      (mem_shortLabels σ _).mp (S.orderEmbOfFin_mem rfl x)
    have eq := congrArg Finset.card (spliceBlocks_orbit_left S rfl rfl p q x)
    simp only [Finset.card_map, he] at eq; rwa [eq]
  have hq : IsRAssociatedCyclePerm r Sᶜ.card q := by
    apply (associated_iff_orbitFinset ..).mpr; intro x
    have h : r < (orbitFinset σ (Sᶜ.orderEmbOfFin rfl x)).card :=
      lt_of_not_ge ((mem_shortLabels σ _).not.mp (Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem rfl x)))
    have eq := congrArg Finset.card (spliceBlocks_orbit_right S rfl rfl p q x)
    simp only [Finset.card_map, he] at eq; rwa [eq]
  exact ⟨⟨S, ⟨p, hp⟩, ⟨q, hq⟩⟩, he⟩

-- Increasing relabeling on the two sides preserves their excedances.
private theorem sum_excedance_split_cycle_lengths {R : Type*} [Semiring R] (x : R) (r n : ℕ) :
    ∑ σ : Perm (Fin n), x ^ excedanceCount n σ =
      ∑ S : Finset (Fin n),
        (∑ p ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r S.card), x ^ excedanceCount _ p) *
        ∑ q ∈ Finset.univ.filter (IsRAssociatedCyclePerm r Sᶜ.card), x ^ excedanceCount _ q := by
  classical
  let e : Cut r n ≃ Perm (Fin n) := Equiv.ofBijective _ ⟨uncut_injective r n, uncut_surjective r n⟩
  rw [← e.sum_comp (fun σ => x ^ excedanceCount n σ), Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro S _
  let u := Finset.univ.filter (IsRMinusAssociatedCyclePerm r S.card)
  let v := Finset.univ.filter (IsRAssociatedCyclePerm r Sᶜ.card)
  rw [Fintype.sum_prod_type,
    Finset.sum_subtype (p := IsRMinusAssociatedCyclePerm r S.card) (F := inferInstance) u
      (fun p => by simp [u]),
    Finset.sum_subtype (p := IsRAssociatedCyclePerm r Sᶜ.card) (F := inferInstance) v
      (fun q => by simp [v]), Finset.sum_mul]
  apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  change x ^ excedanceCount n (spliceBlocks S rfl rfl p.val q.val) = _
  rw [spliceBlocks_excedances, pow_add]


private abbrev short {R : Type*} [CommRing R] (x : R) (r n : ℕ) :=
  ∑ p ∈ univ.filter (IsRMinusAssociatedCyclePerm r n), x ^ excedanceCount n p

private abbrev long {R : Type*} [CommRing R] (x : R) (r n : ℕ) :=
  ∑ p ∈ univ.filter (IsRAssociatedCyclePerm r n), x ^ excedanceCount n p

private lemma factorization {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (r : ℕ) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 *
        permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1 =
      permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  classical
  ext n
  have h := sum_excedance_split_cycle_lengths x r n
  change (∑ p : Perm (Fin n), x ^ excedanceCount n p) =
    ∑ S : Finset (Fin n), short x r S.card * long x r Sᶜ.card at h
  simp only [card_compl, Fintype.card_fin] at h
  have grouped := sum_powerset_apply_card (x := (univ : Finset (Fin n)))
    (fun k => short x r k * long x r (n - k))
  simp only [powerset_univ, card_univ, Fintype.card_fin] at grouped
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_permExcedanceCycleEGF, one_pow, mul_one, filter_true]
  rw [h.trans grouped, smul_sum]
  apply sum_congr rfl; intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  simpa only [nsmul_eq_mul, mul_assoc] using
    (MetaMathlibExt.inv_factorial_smul_mul_inv_factorial_sub_smul n k hk' (short x r k) (long x r (n-k)))

private lemma singleton_cycles {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 1) x 1 = exp R := by
  classical
  have singleton (n : ℕ) (σ : Perm (Fin n)) : IsRMinusAssociatedCyclePerm 1 n σ ↔ σ = 1 := by
    constructor
    · intro hs; apply Perm.cycleType_eq_zero.mp; apply Multiset.eq_zero_of_forall_notMem
      intro j hj; have := hs.2 j (Multiset.mem_toFinset.mpr hj)
      have := Perm.two_le_of_mem_cycleType hj; omega
    · rintro rfl; simp [IsRMinusAssociatedCyclePerm]
  ext n
  simp only [coeff_permExcedanceCycleEGF, singleton, filter_eq', mem_univ, ite_true, sum_singleton,
    one_pow, mul_one, coeff_exp, one_div, Algebra.smul_def]
  simp [excedanceCount]

private lemma inverse_exp {R : Type*} [CommRing R] [Algebra ℚ R] {B : PowerSeries R}
    (hb : constantCoeff B = 0) : subst B (exp R) * subst (-B) (exp R) = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' hb
  have h := congrArg (substAlgHom (R := R) hs) (exp_mul_exp_neg_eq_one (A := R))
  rw [map_mul, map_one, coe_substAlgHom, evalNegHom, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X' (R := R) (-1 : R)) hs,
    subst_smul hs, subst_X hs, neg_one_smul] at h
  exact h

end MetaMathlibExt.ShortCycleExclusion

namespace MetaMathlibExt

open ShortCycleExclusion PowerSeries in
/-- **Excedance generating function of permutations with all cycles longer than $r$.** Let $R$
be a commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 1$. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ let $\operatorname{exc}(\sigma)$ be the number of points $i$ with
$\sigma(i) > i$, let $A_n(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed over all
permutations of $\{0, \dots, n-1\}$, and let $A(x,u) = \sum_{n \ge 0} A_n(x) u^n/n!$. Let
$A^r(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$, the inner sum
over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed points counted
as cycles of length one) have length greater than $r$. Then, as formal power series in $u$
over $R$,
$$A^r(x,u) = A(x,u) \exp\left(-u - x \sum_{j=1}^{r-1} \frac{A_j(x)\, u^{j+1}}{(j+1)!}\right).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 32 (`jis-2025-25.5.7-thm-32`). -/
public theorem rAssociatedPermEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1 =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst
          (-(PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
            PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
              (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
              PowerSeries.X ^ (j + 1)))
          (PowerSeries.exp R) := by
  let B : PowerSeries R := X + ∑ j ∈ Finset.Icc 1 (r - 1),
    C ((((j + 1).factorial : ℚ)⁻¹) • (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
      X ^ (j + 1)
  have hb : constantCoeff B = 0 := by simp [B]
  have hs : permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 = subst B (exp R) := by
    rcases hr.eq_or_lt with h | h
    · subst r; simpa [B] using singleton_cycles x
    · exact rMinusAssociatedPermEGF_eq_exp x r h
  change _ = _ * subst (-B) (exp R)
  rw [← factorization x r, hs, mul_comm (subst B (exp R)), mul_assoc, inverse_exp hb, mul_one]

end MetaMathlibExt
