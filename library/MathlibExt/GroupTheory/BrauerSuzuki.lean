/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Brauer–Suzuki theorem (quaternion Sylow 2-subgroup)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.GroupTheory.BrauerSuzuki` — brauer_suzuki (manifest `manifests/problems/brauer_suzuki.toml`, rev 1, submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.GroupTheory.BrauerSuzukiWanted` namespace. Mathematical
statements are unchanged. Source: R. Brauer and M. Suzuki, On finite groups of even order whose 2-Sylow group is a quaternion group, Proc. Nat. Acad. Sci. U.S.A. 45 (1959), 1757-1759. https://doi.org/10.1073/pnas.45.12.1757

Further change: supplied the proof of the theorem.
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import MathlibExt.GroupTheory.BrauerSuzuki.CharacterMatrix
import MathlibExt.GroupTheory.BrauerSuzuki.GlobalTrace
import MathlibExt.GroupTheory.BrauerSuzuki.IntegerRows
import MathlibExt.GroupTheory.BrauerSuzuki.LocalTrace

namespace BrauerSuzuki

open BurnsidePaqb

private lemma section_impossible {G : Type} [Group G] [Fintype G] {t : G}
    (ht : Involutions G t) {e : ℕ} {f : G → ℂ} (h : SectionTrace t e f)
    (hs : ∀ S : Sylow 2 G, (∀ x : S, x ^ 4 = 1) → Nat.card S ≤ 8) : False := by
  classical
  obtain ⟨m⟩ := exists_moments ht
  obtain ⟨a⟩ := h.toTraceData.coefficients
  obtain ⟨tx, tp, h0, hv⟩ := h.toTraceData.triples m a
  obtain ⟨⟨k, hk, ho⟩, hp⟩ := h.consequences hv h0 hs
  obtain ⟨hxp, hsymm, hnorm, he, hmx, hmp⟩ := h.toTraceData.matrix_identities a hv
  obtain ⟨hxd, hxs, hxw, hpd, hps, hpw, hmd, hms, hmw⟩ := h.toTraceData.moment_identities a m
  have hxe : a.x (Irr.triv G) = 0 := Int.cast_eq_zero.mp ((a.hx _).symm.trans h.mean)
  have hpe : a.p (Irr.triv G) = 0 := Int.cast_eq_zero.mp ((a.hp _).symm.trans h0)
  refine no_signed_matrix (Irr.triv G) a.x a.p a.M m.d m.s m.w hxe hpe tx.card tp.card tx.sign
    tp.sign hxp hsymm hnorm he hmx hmp ?_ m.integral m.distinct m.square tx.ratios m.unit
    hxd hxs hxw hpd hps hpw hmd hms hmw
  intro i j hi hj hx hb
  by_contra hm
  have hclosed := closed_support f h.central hv h.inv hp k hk ho h.mean h0
    (fun l => ⟨_, _, a.hx l, a.hp l⟩) i (Or.inr (Or.inl (by rw [a.hx]; exact_mod_cast hi)))
    j (by rw [a.hm]; exact_mod_cast hm)
  simp [hj, a.hx, a.hp, hx, hb] at hclosed

private lemma sylow_small {G L : Type*} [Group G] [Group L] [Finite L]
    (φ : G →* L) (hφ : Function.Injective φ) (P : Sylow 2 L) {k : ℕ}
    (ψ : (P : Subgroup L) ≃* QuaternionGroup (2 ^ k)) (S : Sylow 2 G)
    (hs : ∀ x : S, x ^ 4 = 1) : Nat.card S ≤ 8 := by
  let ι := φ.comp (S : Subgroup G).subtype
  obtain ⟨a, ha⟩ := conjugate_into P ι S.isPGroup
  let j : S →* P := ((MulAut.conj a).toMonoidHom.comp ι).codRestrict (P : Subgroup L) ha
  let q := ψ.toMonoidHom.comp j
  have hi : Function.Injective q := fun x y h =>
    Subtype.ext (hφ ((MulAut.conj a).injective (congrArg Subtype.val (ψ.injective h))))
  have hr : Nat.card q.range = Nat.card S := by
    rw [← Subgroup.map_top, Subgroup.card_map_of_injective hi, Subgroup.card_top]
  rw [← hr]
  apply card_le_eight
  intro x
  obtain ⟨y, hy⟩ := x.property
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← hy, ← map_pow, hs, map_one]

end BrauerSuzuki

@[expose] public section

namespace MathlibExt.GroupTheory.BrauerSuzukiWanted
namespace GroupTheory
namespace Defs

/-- **Odd core of a group.** The odd core $O(G)$ of a group $G$ is the supremum, in the lattice of
subgroups of $G$, of all normal subgroups of $G$ whose order is finite and odd.

For a finite group this is the largest normal subgroup of odd order, classically denoted $O(G)$
(in older notation $O_{2'}(G)$): the join of two normal subgroups of odd order is again a normal
subgroup of odd order, so the supremum is itself one. For an infinite group the definition still
makes sense as a subgroup, though it need not be of odd order.
-/
def oddCore (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Odd (Nat.card N)}

/-- The odd core is normal: for all `g : G` and `n ∈ oddCore G`, `g * n * g⁻¹ ∈ oddCore G`.
Conjugation by `g` maps every normal subgroup in the family into itself, hence maps their supremum
into itself. -/
instance oddCore_normal (G : Type*) [Group G] : (oddCore G).Normal where
  conj_mem n hn g := by
    have hn' : n ∈ ⨆ N : {N : Subgroup G // N.Normal ∧ Odd (Nat.card N)},
        (N : Subgroup G) := by
      rwa [oddCore, sSup_eq_iSup'] at hn
    refine Subgroup.iSup_induction (C := fun y => g * y * g⁻¹ ∈ oddCore G)
      _ hn' (fun N x hxN => ?_) ?_ (fun x y hx hy => ?_)
    · -- `N.val` is a normal subgroup, so `g * x * g⁻¹ ∈ N.val ≤ oddCore G`
      have hN_norm : (N : Subgroup G).Normal := N.prop.1
      exact (le_sSup N.prop : (N : Subgroup G) ≤ oddCore G)
        (hN_norm.conj_mem x hxN g)
    · -- `g * 1 * g⁻¹ = 1 ∈ oddCore G`
      show g * 1 * g⁻¹ ∈ oddCore G
      simp
    · -- `g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹)`
      show g * (x * y) * g⁻¹ ∈ oddCore G
      have h_distr : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [h_distr]
      exact mul_mem hx hy

end Defs
end GroupTheory

namespace GroupTheory

open GroupTheory.Defs

/-!
# Brauer–Suzuki theorem on generalized quaternion Sylow 2-subgroups

Let `G` be a finite group whose Sylow 2-subgroups are generalized
quaternion: isomorphic to `Q_{2^n}` for some `n ≥ 3`, i.e., to Mathlib's
`QuaternionGroup (2^(n-2))` (since `QuaternionGroup m` has order `4m`,
giving `|Q_{2^n}| = 2^n` and `n = log₂|P|`). Let `t` be the unique
involution of any (equivalently, every) Sylow 2-subgroup. Then the
image of `t` in `G / O(G)` is central, where `O(G)` is the largest
normal subgroup of `G` of odd order.

R. Brauer and M. Suzuki, "On finite groups of even order whose 2-Sylow
group is a quaternion group", Proc. Nat. Acad. Sci. U.S.A. 45 (1959).
This was the precursor of Glauberman's Z*-theorem (1966) and the
historical seed of the local-analysis programme in CFSG.

The conclusion is phrased entirely in the quotient `G / O(G)`,
applied to the image of `t` under `QuotientGroup.mk`; the value of
`t : G` only enters via that map.

## Main declarations

* `GroupTheory.Defs.oddCore`: the odd core `O(G)`, the supremum of the normal subgroups of `G`
  whose order is finite and odd.
* `GroupTheory.Defs.oddCore_normal`: the instance stating that `oddCore G` is a normal subgroup.
* `GroupTheory.brauer_suzuki`: the theorem above.
-/

-- Keep the original binders: the proof also covers n < 3 and every involution of G.
/-- **Brauer–Suzuki theorem.** Let $G$ be a finite group, let $O(G)$, the odd core of $G$, be the
subgroup generated by all normal subgroups of $G$ of odd order, let $n \ge 3$, and let $P$ be a
Sylow $2$-subgroup of $G$ isomorphic to the generalized quaternion group $Q_{2^n}$ of order $2^n$.
If $t \in P$ has order $2$, then the image of $t$ in $G / O(G)$ lies in the center of $G / O(G)$.

Source: R. Brauer and M. Suzuki, On finite groups of even order whose 2-Sylow group is a quaternion
group, Proc. Nat. Acad. Sci. U.S.A. 45 (1959), 1757-1759. https://doi.org/10.1073/pnas.45.12.1757
Via leanprover/lean-eval@38361be, problem `brauer_suzuki`. -/
@[nolint unusedArguments]
public theorem brauer_suzuki {G : Type*} [Group G] [Finite G]
    (n : ℕ) (hn : 3 ≤ n)
    (P : Sylow 2 G)
    (hquat : Nonempty ((P : Subgroup G) ≃* QuaternionGroup (2 ^ (n - 2))))
    (t : G) (ht_mem : t ∈ (P : Subgroup G)) (ht_ord : orderOf t = 2) :
    (QuotientGroup.mk t : G ⧸ oddCore G) ∈
      Subgroup.center (G ⧸ oddCore G) := by
  classical
  obtain ⟨ψ⟩ := hquat
  have hsmall (H : Type) [Group H] [Finite H] (φ : H →* G) (hφ : Function.Injective φ)
      (u : H) (hu : BrauerSuzuki.Involutions H u) : False := by
    let := Fintype.ofFinite H
    obtain ⟨e, he⟩ := BrauerSuzuki.exists_twoExponent H
    obtain ⟨ρ, hf, hr, h1, h2, h4, ht⟩ := BrauerSuzuki.local_trace n P ⟨ψ⟩
    obtain ⟨f, h⟩ := BrauerSuzuki.global_trace hu φ hφ P ρ he hf hr h1 h2 h4 ht
    exact BrauerSuzuki.section_impossible hu h (BrauerSuzuki.sylow_small φ hφ P ψ)
  obtain ⟨K, hK, ho, hk⟩ := BrauerSuzuki.reduce_involutions P ψ t ht_ord hsmall
  have hle : K ≤ oddCore G := le_sSup (show K.Normal ∧ Odd (Nat.card K) from ⟨hK, ho⟩)
  rw [Subgroup.mem_center_iff]
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem,
    div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
  exact hle (hk g)

end GroupTheory

end MathlibExt.GroupTheory.BrauerSuzukiWanted
