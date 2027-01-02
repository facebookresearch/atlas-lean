/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.Completion.FinitePlacesOverTensorProductEquiv
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic
import MathlibExt.RingTheory.Etale.TraceForm
import MathlibExt.RingTheory.NormTrace.BaseChange
import MathlibExt.RingTheory.NormTrace.Prod

@[expose] public section

/-!
# Global norm and trace as products and sums over finite-place completions

This file formalizes the number-field specialization of ATLAS `NumberTheoryI`
target N237, Corollary 11.24: for a finite extension `L / K` of number fields,
a finite place `v` of `K`, and `α : L`, the image of the global norm
`Algebra.norm K α` in the completion `K_v` is the product of the local norms
from each completion `L_w` above `v`, and the image of the global trace is the
sum of the local traces. Both local maps share the common base completion
`K_v` (the target YAML's local trace denominator `K_q` is a typographical
error; the primary Lean source uses the common base `K_p` throughout).

This is the number-field specialization of the source's general AKLB wording:
the source works over general Dedekind domains with fraction fields, while
here the base rings are specialized to `𝓞 K` and `𝓞 L`.

Scope: this module proves the full NumberTheoryI:237 target after the documented
number-field specialization; it is not a partial prerequisite stage.

## Source-to-API map

At atlas-lean revision `e8b31c5cb0bec89b487ce33fe525a2c0b0f8b9c6`, see
`targets.yaml` lines 1685--1693 and the primary Lean source
[`LocalGlobal.lean`, lines 1111--1435](https://github.com/facebookresearch/atlas-lean/blob/e8b31c5cb0bec89b487ce33fe525a2c0b0f8b9c6/v1/Atlas/NumberTheoryI/code/LocalGlobal.lean#L1111-L1435):

- `commKvAlgEquiv`, `norm_baseChange_eq`, `trace_baseChange_eq` (source lines
  1115--1165) are replaced by the shared `Algebra.norm_baseChange` and
  `Algebra.trace_baseChange`, whose base change has the completion as its left
  factor, so no tensor commutation is needed.
- `finSuccLinearEquiv'`, `norm_pi_fin'`, `Algebra.norm_pi_apply'`,
  `trace_single_comp_aux`, `pi_lmul_decomp_aux`, `Algebra.trace_pi_apply'`
  (source lines 1167--1328) are replaced by the private `norm_pi` below and the
  shared `Algebra.trace_pi`.
- `norm_pi_eq_prod`, `trace_pi_eq_sum` (source lines 1239--1382) are folded into
  the endpoint proofs; the identity wrapper `algEquiv_tmul_one_component`
  (source lines 1222--1237) becomes the private coordinate law
  `completionTensorProductAlgEquiv_includeRight`.
- `norm_eq_prod_localNorm`, `trace_eq_sum_localTrace` (source lines
  1384--1418) become `algebraMap_norm_eq_prod_adicCompletion` and
  `algebraMap_trace_eq_sum_adicCompletion`. The source's trivial conjunction
  alias `norm_trace_completion_decomposition` (source lines 1420--1435) is not
  reproduced; the two endpoint theorems jointly cover the statement.
- The source's existential tensor-product equivalence
  `theorem_13_5_finite_place_Kv` is replaced by the merged explicit
  `completionTensorProductAlgEquiv`, with the tensor factors swapped.
-/

namespace IsDedekindDomain.HeightOneSpectrum

open scoped NumberField
open scoped NumberField.LiesOver
open scoped IsDedekindDomain.HeightOneSpectrum.CompletionTensorProduct

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- The norm over a finite product of algebras is the product of the norms. -/
private theorem norm_pi {R : Type*} [CommRing R] : ∀ {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)] (f : ∀ i, A i),
    Algebra.norm R f = ∏ i, Algebra.norm R (f i) := by
  apply Fintype.induction_empty_option
  · intro α β _ e ih A _ _ _ _ f
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← Algebra.norm_eq_of_algEquiv (AlgEquiv.piCongrLeft R A e).symm f, ih]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  · intro A _ _ _ _ f
    simp [Algebra.norm_of_subsingleton]
  · intro α _ ih A _ _ _ _ f
    rw [← Algebra.norm_eq_of_algEquiv
        (AlgEquiv.ofRingEquiv (f := RingEquiv.piOptionEquivProd) fun _ => rfl) f,
      Algebra.norm_prod, Fintype.prod_option]
    exact congrArg _ (ih _)

/-- Each completion `L_w` above `v` is free over `K_v`; a local instance, as a direct instance
search is slow. -/
private lemma free_adicCompletion (v : HeightOneSpectrum (𝓞 K)) (w : v.placesOver L) :
    Module.Free (v.adicCompletion K) (w.val.adicCompletion L) :=
  Module.Free.of_divisionRing _ _

attribute [local instance] free_adicCompletion

/-- The `w`-coordinate of the image of `1 ⊗ α` in the product of completions is the image of `α`
in the completion at `w`. -/
private lemma completionTensorProductAlgEquiv_includeRight (v : HeightOneSpectrum (𝓞 K)) (α : L)
    (w : v.placesOver L) :
    completionTensorProductAlgEquiv (K := K) (L := L) v
      (Algebra.TensorProduct.includeRight α) w = algebraMap L (w.val.adicCompletion L) α := by
  rw [Algebra.TensorProduct.includeRight_apply, completionTensorProductAlgEquiv_tmul, map_one,
    one_mul]
  rfl

/-! ## Endpoint theorems -/

/-- **Global norm as a product of local norms.** Let $L/K$ be an extension of number fields, let
$v$ be a finite place of $K$, given as a height-one prime of the ring of integers $\mathcal{O}_K$,
and let $K_v$ be the completion of $K$ at $v$. For each of the finitely many finite places $w$ of
$L$ lying over $v$, regard the completion $L_w$ as a $K_v$-algebra through the continuous ring
homomorphism $K_v \to L_w$ extending $K \to L$. Then for every $\alpha \in L$, the image of the
norm $N_{L/K}(\alpha)$ in $K_v$ equals $\prod_{w \mid v} N_{L_w/K_v}(\alpha)$, where $\alpha$ is
viewed in $L_w$ and the product runs over the finite places $w$ of $L$ lying over $v$.

Source: Corollary 11.24, norm part. -/
theorem algebraMap_norm_eq_prod_adicCompletion
    (v : HeightOneSpectrum (𝓞 K)) [Fintype (v.placesOver L)] (α : L) :
    algebraMap K (v.adicCompletion K) (Algebra.norm K α) =
      ∏ w : v.placesOver L, Algebra.norm (v.adicCompletion K)
        (algebraMap L (w.val.adicCompletion L) α) := by
  rw [Algebra.norm_baseChange,
    ← Algebra.norm_eq_of_algEquiv (completionTensorProductAlgEquiv (K := K) (L := L) v),
    norm_pi]
  simp only [completionTensorProductAlgEquiv_includeRight]

/-- **Global trace as a sum of local traces.** Let $L/K$ be an extension of number fields, let
$v$ be a finite place of $K$, given as a height-one prime of the ring of integers $\mathcal{O}_K$,
and let $K_v$ be the completion of $K$ at $v$. For each of the finitely many finite places $w$ of
$L$ lying over $v$, regard the completion $L_w$ as a $K_v$-algebra through the continuous ring
homomorphism $K_v \to L_w$ extending $K \to L$. Then for every $\alpha \in L$, the image of the
trace $\operatorname{Tr}_{L/K}(\alpha)$ in $K_v$ equals
$\sum_{w \mid v} \operatorname{Tr}_{L_w/K_v}(\alpha)$, where $\alpha$ is viewed in $L_w$ and the
sum runs over the finite places $w$ of $L$ lying over $v$.

Source: Corollary 11.24, trace part. -/
theorem algebraMap_trace_eq_sum_adicCompletion
    (v : HeightOneSpectrum (𝓞 K)) [Fintype (v.placesOver L)] (α : L) :
    algebraMap K (v.adicCompletion K) (Algebra.trace K L α) =
      ∑ w : v.placesOver L, Algebra.trace (v.adicCompletion K)
        (w.val.adicCompletion L)
        (algebraMap L (w.val.adicCompletion L) α) := by
  rw [Algebra.trace_baseChange,
    ← Algebra.trace_eq_of_algEquiv (completionTensorProductAlgEquiv (K := K) (L := L) v),
    Algebra.trace_pi]
  simp only [completionTensorProductAlgEquiv_includeRight]

end HeightOneSpectrum

end IsDedekindDomain
