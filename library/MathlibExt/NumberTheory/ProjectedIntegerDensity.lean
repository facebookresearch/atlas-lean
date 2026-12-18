/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

/-!
# Archimedean approximation by algebraic integers away from one place

Rounding in the integral Minkowski lattice has a uniform error bound. A unit contracting
at every retained place lets us round after rescaling, and then scale the error back down.

## References

* Brian Conrad, Math 154, *Density for the ring of integers*, Theorem 0.1, p. 1,
  <https://math.stanford.edu/~conrad/154Page/handouts/intdensity.pdf>.
-/

namespace MathlibExt.NumberTheory

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Set
open scoped Topology

open scoped Classical in
private lemma coord_le {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K)
    (x : mixedSpace K) : normAtPlace w x ≤ ‖x‖ := by
  rcases w.isReal_or_isComplex with H|H
  · rw [normAtPlace_apply_of_isReal H]; exact (norm_le_pi_norm ..).trans (le_max_left ..)
  · rw [normAtPlace_apply_of_isComplex H]; exact (norm_le_pi_norm ..).trans (le_max_right ..)

/-- **Algebraic integers approximate simultaneously after one archimedean place is omitted.**
Let $K$ be a number field and omit any one archimedean place. Any prescribed values in the
remaining real and complex factors are approximated to arbitrary positive precision by a
single algebraic integer. A complex place stands for a conjugate pair. Equivalently the
image of the integer ring in this projected product is dense.

Source: Brian Conrad, Math 154, *Density for the ring of integers*, Theorem 0.1, p. 1,
<https://math.stanford.edu/~conrad/154Page/handouts/intdensity.pdf>. The use of a contracting
unit rather than a small nonzero integer from a convex body is derived here. -/
public theorem projected_integer_density (K : Type*) [Field K] [NumberField K]
    (v : InfinitePlace K) (x : mixedSpace K) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : 𝓞 K, ∀ w : InfinitePlace K, w ≠ v →
      normAtPlace w (x - mixedEmbedding K (a : K)) < ε := by
  classical
  let B := latticeBasis K
  obtain ⟨C,hC⟩ := (ZSpan.fundamentalDomain_isBounded B).exists_norm_le
  obtain ⟨u,hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K v
  let U : (mixedSpace K)ˣ := Units.map ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toMonoidHom u
  have valU (w : InfinitePlace K) : normAtPlace w (U.val)=w (u:K) := normAtPlace_apply ..
  have bound (w : InfinitePlace K) : ∀ᶠ n : ℕ in atTop, w ≠ v → (w (u:K))^n*C < ε := by
    by_cases eq : w=v
    · exact .of_forall (fun _ h ↦ False.elim (h eq))
    have pos : 0<w (u:K) := NumberField.Units.pos_at_place u w
    have lt : w (u:K)<1 := (Real.log_neg_iff pos).mp (hu w eq)
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt).mul_const C
    exact (h.eventually_lt_const (by simpa using hε)).mono (fun _ t _ ↦ t)
  obtain ⟨n,hn⟩ := (eventually_all.mpr bound).exists
  let y := ((U⁻¹ : (mixedSpace K)ˣ).val)^n*x
  let t := ZSpan.floor B y
  obtain ⟨b,hb⟩ := (mem_span_latticeBasis K).mp t.property
  change mixedEmbedding K (b:K)=t.val at hb
  refine ⟨(u.val)^n*b, fun w hw ↦ ?_⟩
  have eq : x - mixedEmbedding K (((u.val)^n*b : 𝓞 K) : K) = (U.val)^n * ZSpan.fract B y := by
    change x-mixedEmbedding K ((u:K)^n*(b:K)) = _
    rw [ZSpan.fract_apply,map_mul,map_pow,← hb]
    change x - U.val^n*mixedEmbedding K (b:K) = U.val^n*(_ - mixedEmbedding K (b:K))
    rw [mul_sub]; congr 1; dsimp only [y]; rw [← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]
  rw [eq,map_mul,map_pow,valU]; apply lt_of_le_of_lt _ (hn w hw)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (apply_nonneg w _) _)
  exact (coord_le w _).trans (hC _ (ZSpan.fract_mem_fundamentalDomain B y))

end MathlibExt.NumberTheory
