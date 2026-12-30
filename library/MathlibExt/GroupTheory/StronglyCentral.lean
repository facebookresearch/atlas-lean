/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LowerCentralSeries

/-!
# Weights in the lower central series

We index filtrations from zero, so index `i` has weight `i + 1`. In the lower central series of any
group, the commutator of the terms of weights `v` and `w` lies in the term of weight `v + w`. The
derived subgroup at depth `r` lies in the term of weight `2 ^ r`.
-/

namespace MathlibExt.GroupTheory

variable {G : Type*} [Group G]

-- The weight estimate also holds for the lower central series of a normal subgroup, computed
-- in the ambient group. In the quotient by the desired bound the other two cyclically permuted
-- commutators vanish by induction.
public theorem Internal.commutator_lowerCentralSeries_le (N : Subgroup G) [N.Normal] (i j : ℕ) :
    ⁅N.lowerCentralSeries i, N.lowerCentralSeries j⁆ ≤ N.lowerCentralSeries (i + j + 1) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    let K := N.lowerCentralSeries (i + (j + 1) + 1)
    have h (A B C : Subgroup G) : ⁅⁅A, B⁆, C⁆ ≤ K ↔
        ⁅⁅A.map (QuotientGroup.mk' K), B.map (QuotientGroup.mk' K)⁆,
          C.map (QuotientGroup.mk' K)⁆ = ⊥ := by
      rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
    rw [Subgroup.commutator_comm, Subgroup.lowerCentralSeries_succ N j]
    apply (h _ _ _).mpr
    apply Subgroup.commutator_commutator_eq_bot_of_rotate
    · apply (h _ _ _).mp
      rw [Subgroup.commutator_comm N, ← Subgroup.lowerCentralSeries_succ]
      simpa only [K, Nat.succ_add, Nat.add_succ] using ih (i + 1)
    · exact (h _ _ _).mp (Subgroup.commutator_mono (ih i) le_rfl)

/-- **The lower central series is the smallest strongly central filtration.**
For any group $G$, put $\gamma_1=G$ and $\gamma_{i+1}=[G,\gamma_i]$. These subgroups descend
and satisfy $[\gamma_i,\gamma_j]\le\gamma_{i+j}$ for $i,j\ge 1$. If a descending sequence
$F_1=G,F_2,\ldots$ satisfies $[F_i,F_j]\le F_{i+j}$ for all positive $i,j$, then
$\gamma_k\le F_k$ for all $k\ge 1$. In Lean, `lowerCentralSeries G i` denotes $\gamma_{i+1}$,
and `F i` denotes $F_{i+1}$.

See also J. Darné, On the stable Andreadakis problem, Journal of Pure and Applied Algebra 223
(2019), 5484–5525; arXiv:1711.05991v2 (not read; unverified).
See also K. Habiro and G. Massuyeau, Generalized Johnson homomorphisms for extended N-series,
Journal of Algebra 510 (2018), 205–258; arXiv:1707.07428v2 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem lowerCentralSeries_isLeast_stronglyCentral (G : Type*) [Group G] :
    IsLeast {F : ℕ → Subgroup G | F 0 = ⊤ ∧ Antitone F ∧
      ∀ i j, ⁅F i, F j⁆ ≤ F (i + j + 1)} (lowerCentralSeries G) := by
  rw [show lowerCentralSeries G = (⊤ : Subgroup G).lowerCentralSeries from
    funext (lowerCentralSeries_eq G)]
  refine ⟨⟨rfl, Subgroup.lowerCentralSeries_antitone ⊤,
    Internal.commutator_lowerCentralSeries_le ⊤⟩, ?_⟩
  rintro F ⟨h₀, -, h⟩
  apply Subgroup.descending_central_series_ge_lower F
  refine ⟨h₀, fun x i hx g => h i 0 ?_⟩
  exact Subgroup.commutator_mem_commutator hx (h₀ ▸ Subgroup.mem_top g)

/-- **A derived subgroup at depth $r$ lies in lower central weight $2^r$.**
For every group $G$ and every integer $r\ge 0$, the derived series starting with $G^{(0)}=G$
satisfies $G^{(r)}\le\gamma_{2^r}(G)$. Here `lowerCentralSeries G i` denotes $\gamma_{i+1}(G)$.

See also K. Conrad, Subgroup series I, June 2025 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem derivedSeries_le_lowerCentralSeries_two_pow (G : Type*) [Group G] (r : ℕ) :
    Subgroup.derivedSeries G r ≤ lowerCentralSeries G (2 ^ r - 1) := by
  induction r with
  | zero => rw [lowerCentralSeries_eq]; exact le_rfl
  | succ r ih =>
    rw [Subgroup.derivedSeries_succ]
    refine (Subgroup.commutator_mono ih ih).trans ?_
    have h := (lowerCentralSeries_isLeast_stronglyCentral G).1.2.2 (2 ^ r - 1) (2 ^ r - 1)
    rwa [show 2 ^ r - 1 + (2 ^ r - 1) + 1 = 2 ^ (r + 1) - 1 by
      rw [pow_succ]; have : 0 < 2 ^ r := Nat.two_pow_pos r; omega] at h

end MathlibExt.GroupTheory
