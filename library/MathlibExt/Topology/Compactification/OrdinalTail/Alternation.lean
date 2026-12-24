/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OrdinalTail.Extension
public import MathlibExt.Topology.Compactification.OrdinalTail.Ladder
import Mathlib.Tactic

/-!
# An alternating observation at countable cofinality
-/

public noncomputable section

open Set Function Filter Ordinal Order Topology Cardinal
open scoped Topology Cardinal Ordinal
namespace Topology.OrdinalTail

universe u v w
variable {o : Ordinal.{u}}

variable {K : Type*} [TopologicalSpace K]

/-- **A two-valued observation fails to extend over a countable-cofinality endpoint.**
If the endpoint has countably infinite cofinality and $K$ is nonempty, there is a continuous
Boolean function on $[0, \lambda)\times K$ that has no continuous extension to
$[0, \lambda]\times K$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem no_extension [Nonempty K] (cnt : o.cof = ℵ₀) :
    ∃ f : C(Iio o × K, Bool), ¬ ∃ F : C(Iic o × K, Bool), ∀ x, F (includeFace x) = f x := by
  classical
  obtain ⟨s, r, mono, cof, read⟩ := clopen_ladder cnt
  let k : K := Classical.arbitrary K
  let b (n : ℕ) := decide (n % 2 = 0)
  let f : C(Iio o × K, Bool) := ⟨_, (show Continuous b from continuous_of_discreteTopology).comp
    (r.continuous.comp continuous_fst)⟩
  refine ⟨f, ?_⟩; rintro ⟨F, extend⟩
  have lim : IsSuccLimit o := one_lt_cof_iff.mp (cnt ▸ one_lt_aleph0)
  have cv : Tendsto (fun n => includeFace (s n, k)) atTop (𝓝 (tip o, k)) :=
    ((approach lim).comp (ladder_tendsto mono.monotone cof)).prodMk_nhds tendsto_const_nhds
  have fb : Tendsto b atTop (𝓝 (F (tip o, k))) := (F.continuous.continuousAt.tendsto.comp cv).congr
    (fun n => (extend (s n, k)).trans (congrArg b (read n)))
  have ev := (tendsto_pure.mp (show Tendsto b atTop (pure (F (tip o, k))) by rwa [← nhds_discrete]))
  obtain ⟨N, e⟩ := eventually_atTop.mp ev
  have t := e (2*N) (by omega); have u := e (2*N+1) (by omega)
  have eq := t.trans u.symm; simp [b, Nat.add_mod] at eq

lemma cmp_not_homeo [CompactSpace K] [T2Space K] [Nonempty K] (cnt : o.cof = ℵ₀) :
    ¬ IsHomeomorph (comparison o K) := by
  rintro h; obtain ⟨f, bad⟩ := no_extension (K := K) cnt
  let F : C(Iic o × K, Bool) :=
    ⟨_, (continuous_stoneCechExtend f.continuous).comp h.homeomorph.symm.continuous⟩
  apply bad; refine ⟨F, fun p => ?_⟩
  change stoneCechExtend f.continuous (h.homeomorph.symm (includeFace p)) = f p
  rw [← cmp_unit]
  exact (congrArg (stoneCechExtend f.continuous) (h.homeomorph.symm_apply_apply _)).trans
    (stoneCechExtend_stoneCechUnit f.continuous p)

end Topology.OrdinalTail
