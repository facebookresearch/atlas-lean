/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Element orders in extensions of `L_n(q)` (Kourovka Notebook Problem 14.60)

Kourovka Notebook, Archive of Solved Problems, Problem 14.60 (V. D. Mazurov): let `H` be a
non-trivial normal subgroup of a finite group `G` with `G / H ≅ L_n(q)`, `n ≥ 3`. Does `G` have an
element whose order is distinct from the order of every element of `G / H`?
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Even
import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Cover
import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Four

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrderKourovka14Problem60Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.60 (V. D.
Mazurov). UnsolvedMath record UM-00701045 (`KOU-14.60`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`L_n(q) = PSL_n(𝔽_q)` is `SL_n(𝔽_q)` modulo its centre, with `𝔽_q = GaloisField p k`, `p` prime,
`q = pᵏ`, `k ≥ 1`.

The result formalized here is due to A. V. Zavarnitsine for `n ≠ 4` (arXiv:0802.1094v1)
and to M. A. Grechkoseeva and S. V. Skresanov for `n = 4` (arXiv:2002.00648v1).
-/

/-- **Projective special linear group.** For a natural number $n$ and a field $F$,
$\mathrm{PSL}_n(F)$ is the quotient $\mathrm{SL}_n(F)/Z(\mathrm{SL}_n(F))$ of the special linear
group $\mathrm{SL}_n(F)$ of $n \times n$ matrices over $F$ with determinant $1$ by its centre. -/
abbrev PSL (n : ℕ) (F : Type) [Field F] : Type :=
  Matrix.SpecialLinearGroup (Fin n) F ⧸ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)

/-- **Kourovka 14.60: new element orders in extensions of projective special linear groups.**
The proposition that for every $n \ge 3$, every prime $p$ and every $k \ge 1$, with $q = p^k$ and
$\mathbb{F}_q$ the field with $q$ elements, the following holds: whenever $H$ is a nontrivial normal
subgroup of a finite group $G$ and $G/H$ is isomorphic to the projective special linear group
$\mathrm{PSL}_n(\mathbb{F}_q)$, some element of $G$ has an order that is not the order of any
element of $G/H$. -/
def extensionOfPSLHasNewElementOrder : Prop :=
  ∀ (n p k : ℕ) [Fact p.Prime], 3 ≤ n → 0 < k →
    ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal], H ≠ ⊥ →
      Nonempty (G ⧸ H ≃* PSL n (GaloisField p k)) →
      ∃ g : G, ∀ y : G ⧸ H, orderOf y ≠ orderOf g

open MathlibExt.GroupTheory.PSLExtensionNewElementOrder
open Flags Spectral SplitPower

private theorem prime_even {n p : ℕ} [Fact p.Prime] (hn : 4 ≤ n) (he : Even n) (hp : p ≠ 2) :
    NormTest (PSL n (GaloisField p 1)) p := by
  classical
  let F := GaloisField p 1
  let _ := Fintype.ofFinite F
  have hq : Nat.card F = p^1 := GaloisField.card p 1 one_ne_zero
  obtain ⟨b,hb⟩ := he
  obtain ⟨E,_,_,_,hE⟩ := field_extension p 1 (2*b) (by omega)
  apply norm_of_weights (by decide : 0 < 1) hq
  intro e he hs
  obtain ⟨hv,hw⟩ := obstruction hq (by decide) hp (show n = 2*b by omega) (by omega) hE e he hs
  exact hw (small_split _ _ (fun i _ => by simpa only [hq,pow_one] using he i) hv)

private theorem large_even {n p k : ℕ} [Fact p.Prime] (hn : 6 ≤ n) (hk : 2 ≤ k)
    (he : Even n) (hp : 5 ≤ p) : NormTest (PSL n (GaloisField p k)) p := by
  classical
  let F := GaloisField p k
  let _ := Fintype.ofFinite F
  have hq : Nat.card F = p^k := GaloisField.card p k (by omega)
  apply norm_of_weights (by omega : 0 < k) hq
  intro e hw hs
  let l : Fin n := ⟨n-1,by omega⟩
  have hl : l.val = n-1 := rfl
  let t := Function.update e l 0
  have ht (i : Fin n) : t i < p^k := by
    by_cases h : i = l
    · subst i; rw [show t l = 0 from Function.update_self _ _ _]; exact pow_pos (by omega) _
    exact (show t i = e i from Function.update_of_ne h _ _).trans_lt ((hw i).trans_eq hq)
  have ht' (i : Fin n) (hi : i.val+1=n) : t i = 0 := by
    rw [show i = l by omega]; exact Function.update_self _ _ _
  have hs' := erase_last hs l (by intro i; omega)
  exact TwoBlocks.no_light hp hk hn he ht (Border.light hp hk (by omega) he ht' ht hs') hs'

private theorem defining_even_odd {n p k : ℕ} [Fact p.Prime] (hn : 4 ≤ n) (hk : 0 < k)
    (he : Even n) (hp : p ≠ 2) : NormTest (PSL n (GaloisField p k)) p := by
  classical
  by_cases hk1 : k = 1
  · subst k; exact prime_even hn he hp
  by_cases hp3 : p = 3
  · subst p
    let F := GaloisField 3 k
    let _ := Fintype.ofFinite F
    have hq : Nat.card F = 3^k := GaloisField.card 3 k hk.ne'
    apply norm_of_weights hk hq
    intro e hw hs
    obtain ⟨b,hb⟩ := he
    obtain ⟨E,_,_,_,hE⟩ := field_extension 3 k (2*b) (by omega)
    obtain ⟨hv,hb'⟩ := obstruction hq hk hp (show n = 2*b by omega) (by omega) hE e hw hs
    exact three_nonsplit hn (by omega) ⟨b,hb⟩ e (fun i => (hw i).trans_eq hq) hv hb' hs
  have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ (Fact.out : p.Prime))
  have := (Fact.out : p.Prime).two_le
  have hp5 : 5 ≤ p := by omega
  by_cases hn' : 6 ≤ n
  · exact large_even hn' (by omega) he hp5
  have hn4 : n = 4 := by obtain ⟨b,hb⟩ := he; omega
  subst n
  let F := GaloisField p k
  let _ := Fintype.ofFinite F
  have hq : Nat.card F = p^k := GaloisField.card p k hk.ne'
  apply norm_of_weights hk hq
  intro e hw hs
  have hwp (i) := (hw i).trans_eq hq
  let t := Function.update e (3 : Fin 4) 0
  have ht (i : Fin 4) : t i < p^k := by
    by_cases h : i = 3
    · subst i; rw [show t 3 = 0 from Function.update_self _ _ _]; exact pow_pos (by omega) _
    exact (show t i = e i from Function.update_of_ne h _ _).trans_lt (hwp i)
  have hel : t 3 = 0 := Function.update_self _ _ _
  have he' (i : Fin 4) (h : i.val+1=4) : t i = 0 := by rw [show i = 3 by omega]; exact hel
  have hs' := erase_last hs 3 (by intro i; omega)
  exact Four.no_light (by omega) hp5 t ht (Border.light hp5 (by omega) (by decide) (by decide)
    he' ht hs') hs'

private theorem defining_odd_dimension {n p k : ℕ} [Fact p.Prime] (hn : 4 ≤ n) (hk : 0 < k)
    (ho : Odd n) (hp : p ≠ 2) : NormTest (PSL n (GaloisField p k)) p := by
  obtain ⟨b,hb⟩ := ho
  obtain ⟨E,_,_,_,hE⟩ := field_extension p k (2*b) (by omega)
  have hq := GaloisField.card p k hk.ne'
  have hq' : 2 < Nat.card (GaloisField p k) := by
    rw [hq]
    have := (Fact.out : p.Prime).two_le
    exact lt_of_lt_of_le (by omega : 2 < p) (Nat.le_self_pow hk.ne' p)
  exact Spectral.odd_test hq hk hq' hb (by omega) hE

private theorem defining_remaining {n p k : ℕ} [Fact p.Prime] (hn : 4 ≤ n) (hk : 0 < k)
    (hc : ¬ Covered n p k) : NormTest (PSL n (GaloisField p k)) p := by
  by_cases h : p = 2
  · subst p; exact Alt.defining_two hn hk hc
  rcases Nat.even_or_odd n with he | ho
  · exact defining_even_odd hn hk he h
  exact defining_odd_dimension hn hk ho h

/--
Resolved true: the Kourovka Archive answers 14.60 "Yes, it is true": Zavarnitsine proved it for `n ≠
4` and Grechkoseeva and Skresanov for `n = 4` (the editors note that an earlier claim of failure for
`n = 4` was erroneous). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 14.60 (V. D. Mazurov); resolution: A. V. Zavarnitsine, Siberian Math. J. 49 (2008), 246-256
(n ≠ 4); M. A. Grechkoseeva and S. V. Skresanov, Siberian Electron. Math. Rep. 17 (2020), 585-589 (n
= 4), Kourovka Archive, Problem 14.60 (answer: Yes, it is true; the editors note that an earlier
claim of failure for n = 4 was erroneous).
-/
public theorem extensionOfPSLHasNewElementOrder_holds : extensionOfPSLHasNewElementOrder := by
  intro n p k hp hn hk G _ _ H _ hH he
  by_cases hc : Covered n p k
  · exact extension_covered hn hk G H hH he (Or.inr hc)
  have hn4 : 4 ≤ n := by
    have : n ≠ 3 := fun h => hc (Or.inl h)
    omega
  apply extension_reduction hn hk G H hH he
  intro _
  exact defining_remaining hn4 hk hc

end MathlibExt.GroupTheory.PSLExtensionNewElementOrderKourovka14Problem60Wanted
