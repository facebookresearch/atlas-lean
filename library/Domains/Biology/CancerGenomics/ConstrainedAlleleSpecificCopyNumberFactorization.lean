/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FractionalCopyNumber
public import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Constrained allele-specific copy-number factorization (D-CACF)

For `m` segments (clusters of `ℓ s` genomic positions), `n` clones (clone `1` normal diploid)
and `k` samples, let `F^A` and `F^B` be the `m × k` allele-specific fractional copy-number
matrices, `A` and `B` non-negative integer `m × n` allele-specific copy-number matrices, and
`U` an `n × k` clone-proportion matrix with columns in the probability simplex. In exact form
the allele-specific copy-number factorization (ACF) problem asks for `A`, `B`, `U` with
`F^A = AU` and `F^B = BU`: entrywise, `FA s p = X.fractionalCopyNumberA s p` and
`FB s p = X.fractionalCopyNumberB s p` for the copy-number mixture
(`Domains.Biology.CancerGenomics.FractionalCopyNumber.CopyNumberMixture`) `X` with `X.a = A`,
`X.b = B` and clone proportions `(X.u p).weights`. The observed inputs `FA` and `FB` are the
allele-specific fractional copy numbers that
`CopyNumberMixture.fractionalCopyNumber_eq_of_readDepthRatio` identifies from read-depth ratios
and B-allele frequencies; as nonnegative weighted sums of copy counts they are entrywise
nonnegative (`hFA`, `hFB`).

**Problem D-CACF** (`dcacfSolution`): given `F^A`, `F^B`, `n`, a maximum total copy number
`cmax`, a minimum clone proportion `umin` and `θ ∈ {1, 2}` (`θ = 2` after a whole-genome
duplication), minimize `D = ‖F^A - AU‖ + ‖F^B - BU‖` (`dcacfObjective`), where
`‖F^A - AU‖ = ∑ s, ∑ p, (ℓ s : ℝ) * |f^A s p - ∑ i, a s i * u i p|`
(`dcacfAlleleDeviation`), subject to (`dcacfFeasible`):

* `a s i + b s i ≤ cmax` for all segments `s` and clones `i`;
* `u i p ≥ umin` or `u i p = 0` for every tumour clone `i` and sample `p`;
* for every segment `s`, either `a s i ≥ θ` for all tumour clones `i` or `a s i ≤ θ` for
  all tumour clones `i`, and the same for `b s i` (no allele is amplified in one tumour clone
  and deleted in another).

Clone `1` of the source is index `0` (`X.normal = 0`, with `n ≥ 1` via `NeZero n`, since the
source numbers `n` clones starting at clone `1`; `CopyNumberMixture.a_normal` and
`CopyNumberMixture.b_normal` make that clone diploid), and the columns of `U` in the
probability simplex are the mixture's `StdSimplex` weights. Segment and sample sets are
nonempty (`NeZero m`, `NeZero k`); segment lengths are positive counts of genomic positions
(`hℓ`), coerced to reals in the objective. The bound `2 ≤ cmax` (`hcmax`) is the source's
implicit condition from the diploid normal clone (whose total copy number is `2`; the source's
default is `cmax = 12`), and `θ ∈ {1, 2}` is an input condition (`hθ`): with these, the
all-diploid mixture concentrated on the normal clone is feasible, and a minimizer exists since
`A` and `B` range over finitely many choices while the admissible clone proportions form a
compact set on which the continuous objective attains its minimum.

## References

* S. Zaccaria and B. J. Raphael, "Accurate quantification of copy-number aberrations and
  whole-genome duplications in multi-sample tumor sequencing data", Nature Communications 11
  (2020), 4301, Methods, Problems 1–2 and Supplementary Methods 4–5,
  <https://doi.org/10.1038/s41467-020-17967-y> (open access: PMC7468132).
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.ConstrainedAlleleSpecificCopyNumberFactorizationWanted

open Domains.Biology.CancerGenomics.FractionalCopyNumber

/-- Length-weighted `ℓ¹` deviation `∑ s, ∑ p, (ℓ s : ℝ) * |F s p - fPred s p|` of observed
allele-specific fractional copy numbers `F` from predicted ones `fPred`, for `m` segments of
`ℓ s` genomic positions and `k` samples. With `fPred` a mixture's allele-specific fractional
copy numbers this is the source's `‖F - AU‖`. -/
def dcacfAlleleDeviation {m k : ℕ} (ℓ : Fin m → ℕ) (F : Matrix (Fin m) (Fin k) ℝ)
    (fPred : Fin m → Fin k → ℝ) : ℝ :=
  ∑ s, ∑ p, (ℓ s : ℝ) * |F s p - fPred s p|

/-- The D-CACF objective `D = ‖F^A - AU‖ + ‖F^B - BU‖` (`dcacfAlleleDeviation` on each allele)
of the copy-number mixture `X` against the observed allele-specific fractional copy-number
matrices `FA` and `FB`, for `m` segments of `ℓ s` genomic positions and `k` samples. The
predicted matrices are `X.fractionalCopyNumberA` and `X.fractionalCopyNumberB`, whose entries
are the `∑ i, a s i * u i p` and `∑ i, b s i * u i p` of the source. -/
def dcacfObjective {m n k : ℕ}
    (ℓ : Fin m → ℕ) (FA FB : Matrix (Fin m) (Fin k) ℝ)
    (X : CopyNumberMixture (Fin m) (Fin n) (Fin k)) : ℝ :=
  dcacfAlleleDeviation ℓ FA (fun s p => X.fractionalCopyNumberA s p) +
    dcacfAlleleDeviation ℓ FB (fun s p => X.fractionalCopyNumberB s p)

/-- Feasibility for Problem D-CACF: the normal clone is clone `1` (index `0`); every segment
`s` and clone `i` satisfy the maximum total copy number `a s i + b s i ≤ cmax`; every tumour
clone's proportion in every sample is `0` or at least `umin`; and on every segment each allele
is either `≥ θ` in all tumour clones or `≤ θ` in all tumour clones. -/
def dcacfFeasible {m n k : ℕ} [NeZero n]
    (X : CopyNumberMixture (Fin m) (Fin n) (Fin k))
    (cmax : ℕ) (umin : ℝ) (θ : ℕ) : Prop :=
  X.normal = 0 ∧
  (∀ s i, X.a s i + X.b s i ≤ cmax) ∧
  (∀ i ≠ X.normal, ∀ p, (X.u p).weights i = 0 ∨ umin ≤ (X.u p).weights i) ∧
  (∀ s, (∀ i ≠ X.normal, θ ≤ X.a s i) ∨ (∀ i ≠ X.normal, X.a s i ≤ θ)) ∧
  (∀ s, (∀ i ≠ X.normal, θ ≤ X.b s i) ∨ (∀ i ≠ X.normal, X.b s i ≤ θ))

/-! ### Existence of a D-CACF solution -/

section Existence

variable {m n k : ℕ}

-- Weight vectors of clone proportions: a point of the probability simplex for every sample, in
-- which every clone other than `0` has weight `0` or at least `umin`.
private def weightSet [NeZero n] (umin : ℝ) : Set (Fin k → Fin n → ℝ) :=
  {w | ∀ p, (∀ i, 0 ≤ w p i) ∧ ∑ i, w p i = 1 ∧ ∀ i, i = 0 ∨ w p i = 0 ∨ umin ≤ w p i}

-- Pairs of allele-specific copy-number matrices whose clone `0` is diploid and which satisfy the
-- maximum total copy number and the `θ` conditions of `dcacfFeasible`.
private def intSet [NeZero n] (cmax θ : ℕ) : Set ((Fin m → Fin n → ℕ) × (Fin m → Fin n → ℕ)) :=
  {q | (∀ s, q.1 s 0 = 1 ∧ q.2 s 0 = 1) ∧ (∀ s i, q.1 s i + q.2 s i ≤ cmax) ∧
    (∀ s, (∀ i ≠ 0, θ ≤ q.1 s i) ∨ (∀ i ≠ 0, q.1 s i ≤ θ)) ∧
    (∀ s, (∀ i ≠ 0, θ ≤ q.2 s i) ∨ (∀ i ≠ 0, q.2 s i ≤ θ))}

-- The D-CACF objective as a function of the copy-number matrices `q` and the weights `w`.
private def objAt (ℓ : Fin m → ℕ) (FA FB : Matrix (Fin m) (Fin k) ℝ)
    (q : (Fin m → Fin n → ℕ) × (Fin m → Fin n → ℕ)) (w : Fin k → Fin n → ℝ) : ℝ :=
  dcacfAlleleDeviation ℓ FA (fun s p => ∑ i, (q.1 s i : ℝ) * w p i) +
    dcacfAlleleDeviation ℓ FB (fun s p => ∑ i, (q.2 s i : ℝ) * w p i)

-- The copy-number mixture with matrices `q`, normal clone `0` and clone proportions `w`.
private def mixtureOf [NeZero n] (q : (Fin m → Fin n → ℕ) × (Fin m → Fin n → ℕ))
    (w : Fin k → Fin n → ℝ) (hq : ∀ s, q.1 s 0 = 1 ∧ q.2 s 0 = 1)
    (hw : ∀ p, (∀ i, 0 ≤ w p i) ∧ ∑ i, w p i = 1) :
    CopyNumberMixture (Fin m) (Fin n) (Fin k) where
  a := q.1
  b := q.2
  normal := 0
  a_normal s := (hq s).1
  b_normal s := (hq s).2
  u p :=
    { weights := Finsupp.equivFunOnFinite.symm (w p)
      nonneg := fun i => by simpa using (hw p).1 i
      total := by simpa [Finsupp.sum_fintype] using (hw p).2 }

private theorem mixtureOf_weights [NeZero n] (q : (Fin m → Fin n → ℕ) × (Fin m → Fin n → ℕ))
    (w : Fin k → Fin n → ℝ) (hq : ∀ s, q.1 s 0 = 1 ∧ q.2 s 0 = 1)
    (hw : ∀ p, (∀ i, 0 ≤ w p i) ∧ ∑ i, w p i = 1) (p : Fin k) (i : Fin n) :
    ((mixtureOf q w hq hw).u p).weights i = w p i :=
  rfl

private theorem dcacfObjective_eq_objAt (ℓ : Fin m → ℕ) (FA FB : Matrix (Fin m) (Fin k) ℝ)
    (X : CopyNumberMixture (Fin m) (Fin n) (Fin k)) :
    dcacfObjective ℓ FA FB X = objAt ℓ FA FB (X.a, X.b) (fun p i => (X.u p).weights i) :=
  rfl

private theorem dcacfObjective_mixtureOf [NeZero n] (ℓ : Fin m → ℕ)
    (FA FB : Matrix (Fin m) (Fin k) ℝ) (q : (Fin m → Fin n → ℕ) × (Fin m → Fin n → ℕ))
    (w : Fin k → Fin n → ℝ) (hq : ∀ s, q.1 s 0 = 1 ∧ q.2 s 0 = 1)
    (hw : ∀ p, (∀ i, 0 ≤ w p i) ∧ ∑ i, w p i = 1) :
    dcacfObjective ℓ FA FB (mixtureOf q w hq hw) = objAt ℓ FA FB q w :=
  rfl

private theorem continuous_objAt (ℓ : Fin m → ℕ) (FA FB : Matrix (Fin m) (Fin k) ℝ)
    (q : (Fin m → Fin n → ℕ) × (Fin m → Fin n → ℕ)) : Continuous (objAt ℓ FA FB q) := by
  unfold objAt dcacfAlleleDeviation
  fun_prop

private theorem isCompact_weightSet [NeZero n] (umin : ℝ) :
    IsCompact (weightSet (k := k) (n := n) umin) := by
  have hclosed : IsClosed (weightSet (k := k) (n := n) umin) := by
    have h : weightSet (k := k) (n := n) umin =
        ⋂ p, ((⋂ i, {w : Fin k → Fin n → ℝ | 0 ≤ w p i}) ∩ {w | ∑ i, w p i = 1} ∩
          ⋂ i, ({_w | i = 0} ∪ ({w | w p i = 0} ∪ {w | umin ≤ w p i}))) := by
      ext w
      simp only [weightSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_union,
        and_assoc]
    rw [h]
    refine isClosed_iInter fun p => ((isClosed_iInter fun i => ?_).inter ?_).inter
      (isClosed_iInter fun i => isClosed_const.union ((isClosed_eq ?_ continuous_const).union
        (isClosed_le continuous_const ?_)))
    · exact isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply p))
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact (continuous_apply i).comp (continuous_apply p)
    · exact (continuous_apply i).comp (continuous_apply p)
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
  intro w hw
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro p i
  obtain ⟨h0, h1, -⟩ := hw p
  exact ⟨h0 i, (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans h1.le⟩

private theorem intSet_finite [NeZero n] (cmax θ : ℕ) :
    (intSet (m := m) (n := n) cmax θ).Finite := by
  refine ((Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Iic cmax).prod
    (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Iic cmax)).subset ?_
  rintro ⟨A, B⟩ ⟨-, hc, -, -⟩
  exact ⟨fun s _ i _ => (Nat.le_add_right _ _).trans (hc s i),
    fun s _ i _ => (Nat.le_add_left _ _).trans (hc s i)⟩

private theorem exists_dcacfSolution [NeZero n] (ℓ : Fin m → ℕ)
    (FA FB : Matrix (Fin m) (Fin k) ℝ) (cmax : ℕ) (hcmax : 2 ≤ cmax) (umin : ℝ) (θ : ℕ)
    (hθ : θ = 1 ∨ θ = 2) :
    ∃ X : CopyNumberMixture (Fin m) (Fin n) (Fin k), dcacfFeasible X cmax umin θ ∧
      IsMinOn (fun X => dcacfObjective ℓ FA FB X) {Y | dcacfFeasible Y cmax umin θ} X := by
  classical
  -- All weight on the normal clone `0`.
  have hW : (fun (_ : Fin k) (i : Fin n) => if i = 0 then (1 : ℝ) else 0) ∈
      weightSet (k := k) (n := n) umin := by
    intro p
    refine ⟨fun i => ?_, by simp, fun i => ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · by_cases hi : i = 0
      · exact Or.inl hi
      · exact Or.inr (Or.inl (by simp [hi]))
  -- One copy of each allele in every clone.
  have hQ : ((fun _ _ => 1, fun _ _ => 1) : (Fin m → Fin n → ℕ) × (Fin m → Fin n → ℕ)) ∈
      intSet (m := m) (n := n) cmax θ := by
    have hθ1 : 1 ≤ θ := by rcases hθ with rfl | rfl <;> norm_num
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => hcmax, fun _ => Or.inr fun _ _ => hθ1,
      fun _ => Or.inr fun _ _ => hθ1⟩
  -- For each pair of copy-number matrices, weights minimizing the objective.
  have hmin : ∀ q, ∃ w ∈ weightSet (k := k) (n := n) umin,
      IsMinOn (objAt ℓ FA FB q) (weightSet (k := k) (n := n) umin) w := fun q =>
    (isCompact_weightSet umin).exists_isMinOn ⟨_, hW⟩ (continuous_objAt ℓ FA FB q).continuousOn
  choose wq hwq hwqmin using hmin
  -- A pair of copy-number matrices whose minimal objective is least.
  obtain ⟨q₀, hq₀, hq₀min⟩ := (intSet_finite (m := m) (n := n) cmax θ).toFinset.exists_min_image
    (fun q => objAt ℓ FA FB q (wq q)) ⟨_, (Set.Finite.mem_toFinset _).2 hQ⟩
  obtain ⟨hq₀n, hq₀c, hq₀a, hq₀b⟩ := (Set.Finite.mem_toFinset _).1 hq₀
  have hw₀ := hwq q₀
  refine ⟨mixtureOf q₀ (wq q₀) hq₀n (fun p => ⟨(hw₀ p).1, (hw₀ p).2.1⟩),
    ⟨rfl, hq₀c, fun i hi p => ((hw₀ p).2.2 i).resolve_left hi, hq₀a, hq₀b⟩, ?_⟩
  rw [isMinOn_iff]
  intro Y hY
  obtain ⟨hYn, hYc, hYu, hYa, hYb⟩ := hY
  have hYq : (Y.a, Y.b) ∈ intSet (m := m) (n := n) cmax θ := by
    refine ⟨fun s => ⟨?_, ?_⟩, hYc, fun s => ?_, fun s => ?_⟩
    · rw [← hYn]
      exact Y.a_normal s
    · rw [← hYn]
      exact Y.b_normal s
    · rw [← hYn]
      exact hYa s
    · rw [← hYn]
      exact hYb s
  have hYw : (fun p i => (Y.u p).weights i) ∈ weightSet (k := k) (n := n) umin := by
    intro p
    refine ⟨fun i => (Y.u p).weights_nonneg i, (Y.u p).total_of_fintype, fun i => ?_⟩
    by_cases hi : i = 0
    · exact Or.inl hi
    · exact Or.inr (hYu i (fun h => hi (h.trans hYn)) p)
  calc dcacfObjective ℓ FA FB (mixtureOf q₀ (wq q₀) hq₀n _)
      = objAt ℓ FA FB q₀ (wq q₀) := dcacfObjective_mixtureOf _ _ _ _ _ _ _
    _ ≤ objAt ℓ FA FB (Y.a, Y.b) (wq (Y.a, Y.b)) :=
      hq₀min _ ((Set.Finite.mem_toFinset _).2 hYq)
    _ ≤ objAt ℓ FA FB (Y.a, Y.b) (fun p i => (Y.u p).weights i) :=
      isMinOn_iff.1 (hwqmin _) _ hYw
    _ = dcacfObjective ℓ FA FB Y := (dcacfObjective_eq_objAt ℓ FA FB Y).symm

end Existence

end WantedExt.Biology.ConstrainedAlleleSpecificCopyNumberFactorizationWanted

end

-- The solution is chosen by choice from private lemmas, so its value is not exposed.
public noncomputable section

namespace WantedExt.Biology.ConstrainedAlleleSpecificCopyNumberFactorizationWanted

open Domains.Biology.CancerGenomics.FractionalCopyNumber

-- The hypotheses `hℓ`, `hFA` and `hFB` are kept from the wanted statement, which this definition
-- implements with the same name, type and docstring; the construction needs only `hcmax` and `hθ`.
set_option linter.unusedVariables false in
/-- **Distance-based constrained allele-specific copy-number factorization (D-CACF).** Given,
for `m ≥ 1` segments of `ℓ s` genomic positions (`hℓ`: each positive), `n ≥ 1` clones and
`k ≥ 1` samples, the observed allele-specific fractional copy-number matrices `FA`, `FB`
(`hFA`, `hFB`: entrywise nonnegative), a maximum total copy number `cmax` (`hcmax`: `2 ≤ cmax`,
the source's implicit condition from the diploid normal clone), a minimum clone proportion
`umin` and `θ ∈ {1, 2}` (`hθ`; `θ = 2` after a whole-genome duplication), a D-CACF solution
is a copy-number mixture `X`
(`Domains.Biology.CancerGenomics.FractionalCopyNumber.CopyNumberMixture` on `Fin m`, `Fin n`,
`Fin k`, so `X.a` and `X.b` are the integer allele-specific copy-number matrices `A` and `B`
and `(X.u p).weights` the clone proportions of sample `p`) that is feasible (`dcacfFeasible`:
clone `1` — index `0` — is the normal diploid clone; `a s i + b s i ≤ cmax`; each tumour
clone's proportion in each sample is `0` or at least `umin`; and on every segment each allele
is either `≥ θ` in all tumour clones or `≤ θ` in all tumour clones) and minimizes the objective
`D = ‖F^A - AU‖ + ‖F^B - BU‖` (`dcacfObjective`) over all feasible mixtures.

Source: S. Zaccaria and B. J. Raphael, "Accurate quantification of copy-number aberrations and
whole-genome duplications in multi-sample tumor sequencing data", Nature Communications 11
(2020), 4301, Methods, Problems 1–2, https://doi.org/10.1038/s41467-020-17967-y (open access:
PMC7468132). -/
@[nolint unusedArguments]
public def dcacfSolution {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    (ℓ : Fin m → ℕ) (hℓ : ∀ s, 0 < ℓ s)
    (FA FB : Matrix (Fin m) (Fin k) ℝ)
    (hFA : ∀ s p, 0 ≤ FA s p) (hFB : ∀ s p, 0 ≤ FB s p)
    (cmax : ℕ) (hcmax : 2 ≤ cmax) (umin : ℝ) (θ : ℕ) (hθ : θ = 1 ∨ θ = 2) :
    {X : CopyNumberMixture (Fin m) (Fin n) (Fin k) //
      dcacfFeasible X cmax umin θ ∧
      IsMinOn (fun X => dcacfObjective ℓ FA FB X)
        {Y | dcacfFeasible Y cmax umin θ} X} :=
  ⟨_, (exists_dcacfSolution ℓ FA FB cmax hcmax umin θ hθ).choose_spec⟩

end WantedExt.Biology.ConstrainedAlleleSpecificCopyNumberFactorizationWanted

end
