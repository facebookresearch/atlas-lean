/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Bucket retention under modular resizing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan analyzes
collision probabilities of static addresses. This model uses one integer ticket for both moduli,
not independent freshly sampled addresses.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ModularResizeRetentionCount
open Finset

/-- **Common-period ticket for a specified pair of residues.** For natural numbers
$m,n,a,b$, `cell m n a b` is the set of natural tickets $t<\operatorname{lcm}(m,n)$ with
$t\bmod m=a$ and $t\bmod n=b$; it is empty when $m=0$ or $n=0$. It models a modular table
that reuses one integer hash value across a resize from $m$ to $n$ buckets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan studies a
static hash address. The correlated old and new tables here are determined by one ticket and two
positive moduli. -/
def cell (m n a b : ℕ) := (range (m.lcm n)).filter (fun t ↦ t%m=a ∧ t%n=b)

/-- **Each compatible address pair occurs exactly once.** For positive $m,n$ and residues
$a<m$, $b<n$, `cell m n a b` has exactly one element if $a\equiv b\pmod{\gcd(m,n)}$ and none
otherwise. So when $\gcd(m,n)>1$ some pairs never occur, while for coprime sizes every pair
occurs once. For a ticket drawn uniformly from $\{0,\dots,\operatorname{lcm}(m,n)-1\}$, the
pair of residues is therefore uniform on the compatible pairs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. The source defines
pairwise uniform hash values for distinct keys. This calculation instead relates the two bucket
addresses of a single key across a resize. -/
theorem pair (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (a : Fin m) (b : Fin n) :
    (cell m n a b).card=if a.val ≡ b.val [MOD m.gcd n] then 1 else 0 := by
  classical
  have ml := Nat.dvd_lcm_left m n; have nl := Nat.dvd_lcm_right m n
  by_cases h : a.val ≡ b.val [MOD m.gcd n]
  · rw [ite_eq_left h]; let z := Nat.chineseRemainder' h; let r := z.val%(m.lcm n)
    have key : r ∈ cell m n a b := by
      obtain ⟨p,q⟩ := z.property
      apply mem_filter.mpr; refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.lcm_pos hm hn)),?_,?_⟩
      · dsimp [r]; rw [Nat.mod_mod_of_dvd _ ml]; exact Eq.trans p (Nat.mod_eq_of_lt a.isLt)
      · dsimp [r]; rw [Nat.mod_mod_of_dvd _ nl]; exact Eq.trans q (Nat.mod_eq_of_lt b.isLt)
    apply card_eq_one.mpr; refine ⟨r,?_⟩; ext t; rw [mem_singleton]; constructor
    · intro hit; have ht := (mem_filter.mp hit).2; have hr := (mem_filter.mp key).2
      have eq : t ≡ r [MOD m.lcm n] :=
        Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨ht.1.trans hr.1.symm,ht.2.trans hr.2.symm⟩
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hit).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp key).1)] using eq
    · rintro rfl; exact key
  · rw [ite_eq_right h,card_eq_zero,cell,filter_eq_empty_iff]; intro t _ eq; apply h
    have u : t ≡ a.val [MOD m] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt a.isLt] using eq.1
    have v : t ≡ b.val [MOD n] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt b.isLt] using eq.2
    exact (u.of_dvd (Nat.gcd_dvd_left ..)).symm.trans (v.of_dvd (Nat.gcd_dvd_right ..))

/-- **Best retention when growing the table.** Let $0<m\le n$ and let $f$ be an injection
from old buckets $\{0,\dots,m-1\}$ into new buckets $\{0,\dots,n-1\}$. Call a ticket
$t<\operatorname{lcm}(m,n)$ retained when $f(t\bmod m)=t\bmod n$. Then the number of retained
tickets equals the number of old labels $i$ with $i\equiv f(i)\pmod{\gcd(m,n)}$, hence is at
most $m$; the inclusion $i\mapsto i$ retains exactly $m$ tickets; and $f$ retains $m$ tickets
iff $i\equiv f(i)\pmod{\gcd(m,n)}$ for every $i$. For a uniform ticket over that period the
retained fraction is this count divided by $\operatorname{lcm}(m,n)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan's
dictionary example assumes a fixed range. This optimal retention and its equality criterion
concern modular resizing. -/
theorem retention (m n : ℕ) (hm : 0 < m) (grow : m ≤ n) (f : Fin m ↪ Fin n) :
    let keep := fun g : Fin m → Fin n ↦ (range (m.lcm n)).filter (fun t ↦
      (g ⟨t%m,Nat.mod_lt _ hm⟩).val=t%n)
    (keep f).card= #{i : Fin m | i.val ≡ (f i).val [MOD m.gcd n]} ∧
      (keep (Fin.castLE grow)).card=m ∧
      ((keep f).card=m ↔ ∀ i,i.val ≡ (f i).val [MOD m.gcd n]) := by
  classical
  intro keep; have hn := hm.trans_le grow
  have count (g : Fin m → Fin n) :
      (keep g).card= #{i : Fin m | i.val ≡ (g i).val [MOD m.gcd n]} := by
    rw [card_filter]; rw [← sum_fiberwise_of_maps_to (s := range (m.lcm n))
      (t := (univ : Finset (Fin m)))
      (g := fun t ↦ (⟨t%m,Nat.mod_lt _ hm⟩ : Fin m)) (fun t _ ↦ mem_univ _)]; rw [card_filter]
    apply sum_congr rfl; intro i _; rw [← pair m n hm hn i (g i),← card_filter]; congr 1
    ext t; simp only [cell,mem_filter]; constructor
    · rintro ⟨⟨ht,e⟩,h₂⟩; exact ⟨ht,congrArg Fin.val e,e ▸ h₂.symm⟩
    · rintro ⟨ht,h₁,h₂⟩; have e : (⟨t%m,Nat.mod_lt _ hm⟩ : Fin m)=i := Fin.ext h₁
      exact ⟨⟨ht,e⟩,e.symm ▸ h₂.symm⟩
  refine ⟨count _,by rw [count]; simp [Nat.ModEq],?_⟩; rw [count]
  have sz : (univ : Finset (Fin m)).card=m := by simp
  conv_lhs => rhs; rw [← sz]
  constructor
  · intro eq i; have all := eq_of_subset_of_card_le (filter_subset ..) eq.ge
    have hi : i ∈ univ.filter (fun k : Fin m ↦ k.val ≡ (f k).val [MOD m.gcd n]) := by
      rw [all]; exact mem_univ _
    exact (mem_filter.mp hi).2
  · intro h; simp [h]

end MathlibExt.Combinatorics.ModularResizeRetentionCount
