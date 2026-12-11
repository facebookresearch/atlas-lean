/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ShannonBounds/BaseC7Data.lean` (shannon-capacity-lean,
https://github.com/spectra-research/shannon-capacity-lean, revision
aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65): the 367-word base list `Ilist`, the auxiliary list
`Xlist` and the eight private pairs `pairs`, used here as `baseWords`, `auxWords` and `ports`.
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/

module

public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyOneConstruction

/-!
# The Buys–Polak–Zuiddam lower bound for the capacity of the seven-cycle

This file defines the Buys–Polak–Zuiddam seven-cycle profiles `bpzC7Pi1`, `bpzC7Pi2`,
`bpzC7Pi3`, `bpzC7Pi5`, `bpzC7Pi10`, `bpzC7Pi20` and `bpzC7Pi40`, and proves
`bpz2026CycleSevenConstruction`: if $c$ is the code coordinate of `bpzC7Pi40`, there is an
independent code for the $7$-cycle of length $200$ with exactly $\max(c, 0)$ words. Its
consequence `bpz2026CycleSevenLowerBound` says that $\max(c, 0)^{1/200}$ is at most the Shannon
capacity of the $7$-cycle.

The proof builds an independent code in the $200$-th strong power of the seven-cycle with
exactly $\max(c, 0)$ words. A tuple in dimension $n$ is a finite family of items, each with a
role: a code word, a port (a code word with one endpoint for each of the two labels), an
auxiliary vertex that is neutral or carries one label, or an unused item. Code words are
separated from all code words and ports, ports are separated from each other within each
label, auxiliary vertices are separated from each other, and an auxiliary vertex confusable
with an endpoint of some label carries that label. Counting the items of each role gives the
four coordinates of a BPZ profile.

The product of two tuples is indexed by all pairs of items; the role of a pair is given by
the valid-tuple product table, and its words are concatenations, in which a labelled
auxiliary vertex fixes the label of the endpoint it is paired with. Its profile is the BPZ
product of the two profiles. The dimension-five starting tuple with profile
`(367, 8, 367, 322)` is formed from the 367-word Polak–Schrijver code, eight ports and a
367-word auxiliary set, all checked by kernel computation. The product is then iterated
along the schedule $\pi_2 = \pi_1 \star \pi_1$, $\pi_3 = \pi_1 \star \pi_2$,
$\pi_5 = \pi_2 \star \pi_3$, $\pi_{10} = \pi_5 \star \pi_5$,
$\pi_{20} = \pi_{10} \star \pi_{10}$ and $\pi_{40} = \pi_{20} \star \pi_{20}$, and the code
of the final tuple consists of its code words together with the endpoints of label `false`
of its ports.

## References

* Pjotr Buys, Sven Polak and Jeroen Zuiddam, *Lean-verified lower bounds for the Shannon
  capacity of odd cycles*, arXiv:2607.29681v1 (2026), the exact dimension-200 root rate; the
  authors credit ChatGPT 5.6 Sol Pro and Claude Opus 5 for finding the improved bounds. See
  also the authors' accompanying data, `ShannonBounds/BaseC7Data.lean` in
  https://github.com/spectra-research/shannon-capacity-lean at
  `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`.
* Polak--Schrijver, arXiv:1808.07438, for the 367-word code in the fifth strong power of the
  seven-cycle.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- **Buys–Polak–Zuiddam one-block profile for the 7-cycle.** This is the Buys–Polak–Zuiddam
(BPZ) profile whose code, pairs, auxiliary and neutral coordinates are $367$, $8$, $367$ and $322$.

Only these four integers are recorded, not BPZ's five-dimensional construction behind them.

Source: BPZ, arXiv:2607.29681, seven-cycle construction. -/
def bpzC7Pi1 : BPZProfile := ⟨367, 8, 367, 322⟩
/-- **Buys–Polak–Zuiddam two-block profile for the 7-cycle.** This is $p_1 \star p_1$, where $p_1$
is the one-block 7-cycle profile, whose code, pairs, auxiliary and neutral coordinates are $367$,
$8$, $367$ and $322$, and $\star$ is the Buys–Polak–Zuiddam (BPZ) profile product.

Source: BPZ, arXiv:2607.29681, seven-cycle construction. -/
def bpzC7Pi2 : BPZProfile := bpzC7Pi1.star bpzC7Pi1
/-- **Three-block BPZ seven-cycle profile.** A BPZ profile is a quadruple of integers
(code, pairs, auxiliary, neutral), and $\star$ denotes the BPZ profile product. The three-block
seven-cycle profile of Buys–Polak–Zuiddam is $\pi_3 = \pi_1 \star \pi_2$, where
$\pi_1 = (367, 8, 367, 322)$ is the one-block profile and $\pi_2 = \pi_1 \star \pi_1$ is the
two-block profile.

Source: BPZ, arXiv:2607.29681, seven-cycle construction. -/
def bpzC7Pi3 : BPZProfile := bpzC7Pi1.star bpzC7Pi2
/-- **Five-block BPZ seven-cycle profile.** A BPZ profile is a quadruple of integers
(code, pairs, auxiliary, neutral), and $\star$ denotes the BPZ profile product. The five-block
seven-cycle profile of Buys–Polak–Zuiddam is $\pi_5 = \pi_2 \star \pi_3$, where
$\pi_1 = (367, 8, 367, 322)$, $\pi_2 = \pi_1 \star \pi_1$ and $\pi_3 = \pi_1 \star \pi_2$ are
the one-, two- and three-block profiles.

Source: BPZ, arXiv:2607.29681, seven-cycle construction. -/
def bpzC7Pi5 : BPZProfile := bpzC7Pi2.star bpzC7Pi3
/-- **Buys–Polak–Zuiddam ten-block profile for the 7-cycle.** This is $p_5 \star p_5$, where $p_5$
is the five-block 7-cycle profile and $\star$ is the Buys–Polak–Zuiddam (BPZ) profile product.

Source: BPZ, arXiv:2607.29681, seven-cycle construction. -/
def bpzC7Pi10 : BPZProfile := bpzC7Pi5.star bpzC7Pi5
/-- **Buys–Polak–Zuiddam twenty-block profile for the 7-cycle.** This is $p_{10} \star p_{10}$,
where $p_{10}$ is the ten-block 7-cycle profile and $\star$ is the Buys–Polak–Zuiddam (BPZ)
profile product.

Source: BPZ, arXiv:2607.29681, seven-cycle construction. -/
def bpzC7Pi20 : BPZProfile := bpzC7Pi10.star bpzC7Pi10
/-- **Forty-block BPZ seven-cycle profile.** A BPZ profile is a quadruple of integers
(code, pairs, auxiliary, neutral), and $\star$ denotes the BPZ profile product. The final
forty-block seven-cycle profile of Buys–Polak–Zuiddam is $\pi_{40} = \pi_{20} \star \pi_{20}$,
where $\pi_1 = (367, 8, 367, 322)$, $\pi_2 = \pi_1 \star \pi_1$, $\pi_3 = \pi_1 \star \pi_2$,
$\pi_5 = \pi_2 \star \pi_3$, $\pi_{10} = \pi_5 \star \pi_5$ and
$\pi_{20} = \pi_{10} \star \pi_{10}$.

Source: BPZ, arXiv:2607.29681, seven-cycle construction. -/
def bpzC7Pi40 : BPZProfile := bpzC7Pi20.star bpzC7Pi20

/-! ### Small differences -/

/-- A difference of two words is small when every coordinate is `-1`, `0` or `1`, that is,
when the two words are equal or adjacent in the strong power of the seven-cycle. -/
private def Small {n : ℕ} (x : Fin n → ZMod 7) : Prop :=
  ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1

private theorem small_sub_self {n : ℕ} (a : Fin n → ZMod 7) : Small (a - a) :=
  fun _ => Or.inr (Or.inl (by simp))

private theorem small_sub_comm {n : ℕ} {a b : Fin n → ZMod 7} (h : Small (a - b)) :
    Small (b - a) := by
  intro i
  have hi : (b - a) i = -((a - b) i) := by simp
  rw [hi]
  rcases h i with h' | h' | h' <;> simp [h']

private theorem small_append_sub {m n : ℕ} (a a' : Fin m → ZMod 7) (b b' : Fin n → ZMod 7) :
    Small (Fin.append a b - Fin.append a' b') ↔ Small (a - a') ∧ Small (b - b') := by
  simp only [Small, Pi.sub_apply]
  exact Fin.forall_fin_add _ |>.trans (by simp only [Fin.append_left, Fin.append_right])

/-! ### Roles and their product table -/

/-- The role of an item of a tuple. -/
private inductive Role
  | core
  | port
  | aux (l : Option Bool)
  | dead
  deriving DecidableEq

namespace Role

/-- The valid-tuple product table on roles. -/
private def mul : Role → Role → Role
  | core, core => core
  | aux (some _), port => core
  | port, aux (some _) => core
  | aux none, port => port
  | port, aux none => port
  | aux (some _), aux (some _) => aux none
  | aux none, aux l => aux l
  | aux l, aux none => aux l
  | _, _ => dead

/-- The label of the right-hand endpoint fixed by the left-hand role. -/
private def label : Role → Bool → Bool
  | aux (some a), _ => a
  | _, c => c

/-- The label of the left-hand endpoint fixed by the right-hand role. -/
private def coLabel : Role → Bool → Bool
  | aux (some b), _ => !b
  | _, c => c

private def nb : Role → ℤ
  | core => 1
  | _ => 0

private def np : Role → ℤ
  | port => 1
  | _ => 0

private def nz : Role → ℤ
  | aux none => 1
  | _ => 0

private def na : Role → ℤ
  | aux (some _) => 1
  | _ => 0

private theorem nb_mul (x y : Role) :
    nb (mul x y) = nb x * nb y + na x * np y + np x * na y := by
  rcases x with _ | _ | (_ | _ | _) | _ <;> rcases y with _ | _ | (_ | _ | _) | _ <;> rfl

private theorem np_mul (x y : Role) : np (mul x y) = nz x * np y + np x * nz y := by
  rcases x with _ | _ | (_ | _ | _) | _ <;> rcases y with _ | _ | (_ | _ | _) | _ <;> rfl

private theorem nz_mul (x y : Role) : nz (mul x y) = nz x * nz y + na x * na y := by
  rcases x with _ | _ | (_ | _ | _) | _ <;> rcases y with _ | _ | (_ | _ | _) | _ <;> rfl

private theorem na_mul (x y : Role) : na (mul x y) = nz x * na y + na x * nz y := by
  rcases x with _ | _ | (_ | _ | _) | _ <;> rcases y with _ | _ | (_ | _ | _) | _ <;> rfl

private theorem mul_eq_core {x y : Role} (h : mul x y = core) :
    (x = core ∧ y = core) ∨ (∃ a, x = aux (some a) ∧ y = port) ∨
      (∃ b, x = port ∧ y = aux (some b)) := by
  rcases x with _ | _ | (_ | _ | _) | _ <;> rcases y with _ | _ | (_ | _ | _) | _ <;>
    simp_all [mul]

private theorem mul_eq_port {x y : Role} (h : mul x y = port) :
    (x = aux none ∧ y = port) ∨ (x = port ∧ y = aux none) := by
  rcases x with _ | _ | (_ | _ | _) | _ <;> rcases y with _ | _ | (_ | _ | _) | _ <;>
    simp_all [mul]

private theorem mul_eq_aux {x y : Role} {l : Option Bool} (h : mul x y = aux l) :
    ∃ l₁ l₂, x = aux l₁ ∧ y = aux l₂ := by
  rcases x with _ | _ | (_ | _ | _) | _ <;> rcases y with _ | _ | (_ | _ | _) | _ <;>
    simp_all [mul]

end Role

open Role

/-! ### Tuples -/

/-- A tuple in dimension `n`: a finite family of items with roles and words, where the word
of an item may depend on a label (this matters for ports only). -/
private structure Tuple (n : ℕ) where
  ι : Type
  fin : Fintype ι
  role : ι → Role
  pt : ι → Bool → Fin n → ZMod 7
  core_sep : ∀ i j c d, role i = core → (role j = core ∨ role j = port) →
    Small (pt i c - pt j d) → i = j
  port_sep : ∀ i j c, role i = port → role j = port → Small (pt i c - pt j c) → i = j
  aux_sep : ∀ i j l l' c d, role i = aux l → role j = aux l' → Small (pt i c - pt j d) → i = j
  aux_port : ∀ i j l c d, role i = aux l → role j = port → Small (pt i d - pt j c) → l = some c

namespace Tuple

attribute [local instance] Tuple.fin

variable {m n : ℕ}

private def stat (T : Tuple n) (w : Role → ℤ) : ℤ := ∑ i, w (T.role i)

/-- The BPZ profile of a tuple, counting its code words, ports and auxiliary vertices. -/
private def toProfile (T : Tuple n) : BPZProfile :=
  ⟨T.stat nb + T.stat np, T.stat np, T.stat nz + T.stat na, T.stat nz⟩

private theorem code_sep (T : Tuple n) {i j : T.ι} (hi : T.role i = core ∨ T.role i = port)
    (hj : T.role j = core ∨ T.role j = port) (h : Small (T.pt i false - T.pt j false)) :
    i = j := by
  rcases hi with hi | hi
  · exact T.core_sep i j _ _ hi hj h
  rcases hj with hj | hj
  · exact (T.core_sep j i _ _ hj (Or.inr hi) (small_sub_comm h)).symm
  · exact T.port_sep i j _ hi hj h

/-- The product of two tuples, on all pairs of items. -/
private def prod (T : Tuple m) (U : Tuple n) : Tuple (m + n) where
  ι := T.ι × U.ι
  fin := inferInstance
  role ij := mul (T.role ij.1) (U.role ij.2)
  pt ij c := Fin.append (T.pt ij.1 ((U.role ij.2).coLabel c)) (U.pt ij.2 ((T.role ij.1).label c))
  core_sep := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ c d hP hQ h
    obtain ⟨h₁, h₂⟩ := (small_append_sub _ _ _ _).mp h
    have hQ' : (T.role i' = core ∧ U.role j' = core) ∨
        (∃ a, T.role i' = aux (some a) ∧ U.role j' = port) ∨
        (∃ b, T.role i' = port ∧ U.role j' = aux (some b)) ∨
        (T.role i' = aux none ∧ U.role j' = port) ∨
        (T.role i' = port ∧ U.role j' = aux none) := by
      rcases hQ with hQ | hQ
      · rcases mul_eq_core hQ with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases mul_eq_port hQ with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    rcases mul_eq_core hP with ⟨hi, hj⟩ | ⟨a, hi, hj⟩ | ⟨b, hi, hj⟩ <;>
      rcases hQ' with ⟨hi', hj'⟩ | ⟨a', hi', hj'⟩ | ⟨b', hi', hj'⟩ | ⟨hi', hj'⟩ | ⟨hi', hj'⟩ <;>
      simp only [hi, hj, hi', hj', label, coLabel] at h₁ h₂
    · rw [T.core_sep i i' _ _ hi (Or.inl hi') h₁, U.core_sep j j' _ _ hj (Or.inl hj') h₂]
    · obtain rfl := U.core_sep j j' _ _ hj (Or.inr hj') h₂
      simp [hj] at hj'
    · obtain rfl := T.core_sep i i' _ _ hi (Or.inr hi') h₁
      simp [hi] at hi'
    · obtain rfl := U.core_sep j j' _ _ hj (Or.inr hj') h₂
      simp [hj] at hj'
    · obtain rfl := T.core_sep i i' _ _ hi (Or.inr hi') h₁
      simp [hi] at hi'
    · obtain rfl := U.core_sep j' j _ _ hj' (Or.inr hj) (small_sub_comm h₂)
      simp [hj] at hj'
    · obtain rfl := T.aux_sep i i' _ _ _ _ hi hi' h₁
      obtain rfl : a = a' := by simpa [hi] using hi'
      rw [U.port_sep j j' a hj hj' h₂]
    · have e₁ := U.aux_port j' j _ _ _ hj' hj (small_sub_comm h₂)
      have e₂ := T.aux_port i i' _ _ _ hi hi' h₁
      simp only [Option.some.injEq] at e₁ e₂
      subst e₁
      cases b' <;> simp at e₂
    · obtain rfl := T.aux_sep i i' _ _ _ _ hi hi' h₁
      simp [hi] at hi'
    · simpa using U.aux_port j' j _ _ _ hj' hj (small_sub_comm h₂)
    · obtain rfl := T.core_sep i' i _ _ hi' (Or.inr hi) (small_sub_comm h₁)
      simp [hi] at hi'
    · have e₁ := T.aux_port i' i _ _ _ hi' hi (small_sub_comm h₁)
      have e₂ := U.aux_port j j' _ _ _ hj hj' h₂
      simp only [Option.some.injEq] at e₁ e₂
      subst e₁
      cases b <;> simp at e₂
    · obtain rfl := U.aux_sep j j' _ _ _ _ hj hj' h₂
      obtain rfl : b = b' := by simpa [hj] using hj'
      rw [T.port_sep i i' _ hi hi' h₁]
    · simpa using T.aux_port i' i _ _ _ hi' hi (small_sub_comm h₁)
    · obtain rfl := U.aux_sep j j' _ _ _ _ hj hj' h₂
      simp [hj] at hj'
  port_sep := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ c hP hQ h
    obtain ⟨h₁, h₂⟩ := (small_append_sub _ _ _ _).mp h
    rcases mul_eq_port hP with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
      rcases mul_eq_port hQ with ⟨hi', hj'⟩ | ⟨hi', hj'⟩ <;>
      simp only [hi, hj, hi', hj', label, coLabel] at h₁ h₂
    · obtain rfl := T.aux_sep i i' _ _ _ _ hi hi' h₁
      rw [U.port_sep j j' c hj hj' h₂]
    · simpa using T.aux_port i i' _ _ _ hi hi' h₁
    · simpa using T.aux_port i' i _ _ _ hi' hi (small_sub_comm h₁)
    · obtain rfl := U.aux_sep j j' _ _ _ _ hj hj' h₂
      rw [T.port_sep i i' c hi hi' h₁]
  aux_sep := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ l l' c d hP hQ h
    obtain ⟨h₁, h₂⟩ := (small_append_sub _ _ _ _).mp h
    obtain ⟨l₁, l₂, hi, hj⟩ := mul_eq_aux hP
    obtain ⟨l₁', l₂', hi', hj'⟩ := mul_eq_aux hQ
    rw [T.aux_sep i i' _ _ _ _ hi hi' h₁, U.aux_sep j j' _ _ _ _ hj hj' h₂]
  aux_port := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ l c d hP hQ h
    obtain ⟨h₁, h₂⟩ := (small_append_sub _ _ _ _).mp h
    obtain ⟨l₁, l₂, hi, hj⟩ := mul_eq_aux hP
    dsimp only at hP
    rw [hi, hj] at hP
    rcases mul_eq_port hQ with ⟨hi', hj'⟩ | ⟨hi', hj'⟩ <;>
      simp only [hi, hj, hi', hj', label, coLabel] at h₁ h₂
    · obtain rfl := T.aux_sep i i' _ _ _ _ hi hi' h₁
      obtain rfl : l₁ = none := by simpa [hi] using hi'
      obtain rfl := U.aux_port j j' _ _ _ hj hj' h₂
      simpa [mul] using hP.symm
    · obtain rfl := U.aux_sep j j' _ _ _ _ hj hj' h₂
      obtain rfl : l₂ = none := by simpa [hj] using hj'
      obtain rfl := T.aux_port i i' _ _ _ hi hi' h₁
      simpa [mul] using hP.symm

private theorem stat_prod (T : Tuple m) (U : Tuple n) (w : Role → ℤ) :
    (T.prod U).stat w = ∑ i, ∑ j, w (mul (T.role i) (U.role j)) :=
  Fintype.sum_prod_type _

private theorem sum_sum_mul (T : Tuple m) (U : Tuple n) (f g : Role → ℤ) :
    ∑ i, ∑ j, f (T.role i) * g (U.role j) = T.stat f * U.stat g :=
  (Finset.sum_mul_sum _ _ _ _).symm

private theorem toProfile_prod (T : Tuple m) (U : Tuple n) :
    (T.prod U).toProfile = T.toProfile.star U.toProfile := by
  simp only [toProfile, stat_prod, nb_mul, np_mul, nz_mul, na_mul, Finset.sum_add_distrib,
    sum_sum_mul, BPZProfile.star, BPZProfile.mk.injEq]
  exact ⟨by ring, trivial, by ring, by ring⟩

/-- Every tuple in dimension `n` gives an independent code in the `n`-th strong power of the
seven-cycle whose size is the truncated code coordinate of its profile. The proof takes the
code words of the tuple together with the endpoints of label `false` of its ports. -/
private theorem exists_code (T : Tuple n) :
    ∃ C : Finset (Fin n → ZMod 7), IsCycleCode 7 C ∧ C.card = T.toProfile.code.toNat := by
  classical
  let S : Finset T.ι := Finset.univ.filter fun i => T.role i = core ∨ T.role i = port
  have hinj : Set.InjOn (fun i => T.pt i false) S := by
    intro i hi j hj e
    refine T.code_sep (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 ?_
    have e' : T.pt i false = T.pt j false := e
    rw [e']
    exact small_sub_self _
  refine ⟨S.image fun i => T.pt i false, ?_, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩ h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rw [T.code_sep (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h, sub_self]
  · rw [Finset.card_image_of_injOn hinj]
    have hS : (S.card : ℤ) = T.stat nb + T.stat np := by
      simp only [S, Finset.card_filter, Nat.cast_sum, stat, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases T.role i with _ | _ | (_ | _ | _) | _ <;> simp [nb, np]
    simp only [toProfile, ← hS, Int.toNat_natCast]

end Tuple

/-- A BPZ profile is realized in dimension `n` when some tuple in dimension `n` has it. -/
private def Realized (n : ℕ) (p : BPZProfile) : Prop := ∃ T : Tuple n, T.toProfile = p

private theorem Realized.star {m n : ℕ} {p q : BPZProfile} (hp : Realized m p)
    (hq : Realized n q) : Realized (m + n) (p.star q) := by
  obtain ⟨T, rfl⟩ := hp
  obtain ⟨U, rfl⟩ := hq
  exact ⟨T.prod U, T.toProfile_prod U⟩

/-! ### The dimension-five starting tuple -/

/-- The 367-word Polak–Schrijver code in the fifth strong power of the seven-cycle. A word
$(a_0, \ldots, a_4)$ is encoded as $a_0 + 7a_1 + 49a_2 + 343a_3 + 2401a_4$. -/
private def baseWords : List ℕ :=
  [
    700, 5208, 9716, 14567, 4669, 9177, 13692, 1393, 5852, 10360, 15211, 2912, 7420, 11054, 3557,
    8065, 12573, 617, 5132, 11698, 16549, 4250, 8758, 1261, 5769, 10284, 14792, 2493, 9402, 13910,
    1954, 6462, 15730, 3088, 7596, 12104, 148, 7057, 11565, 16423, 3781, 8240, 12748, 792, 5300,
    9808, 14659, 4768, 8933, 13441, 1485, 5944, 10452, 15303, 3004, 7519, 14085, 2129, 6637,
    11145, 15996, 3648, 373, 4881, 11790, 16641, 4342, 8850, 1360, 5525, 10033, 14884, 2585, 9494,
    14002, 2053, 6218, 10677, 15528, 3229, 7737, 12245, 289, 7156, 11321, 16172, 3873, 8332,
    12840, 884, 5392, 9907, 14415, 4517, 9025, 13533, 1577, 6036, 15402, 2760, 7268, 14177, 2221,
    6729, 11237, 3747, 7912, 12420, 464, 4972, 11881, 16732, 1109, 5617, 10125, 14976, 2677, 9593,
    13758, 1802, 6310, 10769, 15620, 3321, 7829, 12344, 45, 6954, 11462, 16313, 4014, 8473, 983,
    5148, 9656, 14507, 4609, 9117, 13625, 6135, 10300, 15151, 2852, 7360, 14269, 2313, 6828,
    10993, 3496, 8004, 12512, 556, 5064, 11980, 16488, 4189, 8697, 13156, 1200, 5708, 15075, 2433,
    9342, 13850, 1894, 6402, 10861, 15712, 3420, 7585, 12093, 137, 7046, 11554, 16405, 8572,
    12737, 781, 5289, 9797, 14648, 4750, 9216, 13381, 5884, 10392, 15243, 2944, 7452, 14368, 2069,
    6577, 11085, 3588, 8096, 12604, 655, 4820, 11729, 16580, 4281, 8789, 13248, 5807, 9972, 14823,
    2524, 9433, 13941, 1985, 10960, 15468, 3169, 7677, 12185, 229, 7138, 11653, 16161, 3862, 8321,
    12829, 873, 5381, 9889, 14747, 4506, 9014, 13522, 6025, 10533, 15384, 3043, 7208, 14117, 2161,
    6669, 11177, 8195, 12360, 404, 4912, 11821, 4373, 8888, 13347, 1048, 5556, 10064, 14040,
    10708, 6012, 10520, 15371, 3079, 7244, 2197, 6705, 11213, 16064, 8231, 440, 4948, 11857,
    16708, 4409, 8875, 13677, 1035, 5543, 10051, 14902, 2603, 9512, 1728, 6236, 10695, 15546,
    3247, 7755, 314, 6880, 11388, 16239, 3940, 8399, 951, 5466, 9631, 14482, 4584, 9092, 13600,
    1644, 6110, 15120, 2821, 7329, 2282, 6790, 11305, 3465, 7973, 525, 5033, 11942, 16800, 4158,
    8666, 1169, 5677, 10185, 15036, 2695, 9261, 13769, 1813, 6321, 10780, 15631, 7847, 56, 6965,
    11473, 16324, 4025, 12999, 3332, 12012, 8491, 14329, 6545, 14238, 10612, 2380, 15813, 12824,
    10879, 15905, 13266, 10551, 12672, 4440, 15795, 13065, 8606, 12981, 1376, 15887, 1292, 10217,
    4106, 3680, 16329, 215, 9525, 1741, 6249, 859, 5367, 1566, 12263, 12907, 11402, 1553, 12095,
    12739
  ]

/-- The 367-word auxiliary set of the starting tuple, in the encoding of `baseWords`. -/
private def auxWords : List ℕ :=
  [
    700, 5152, 9604, 16464, 4158, 8610, 13068, 720, 5515, 9967, 14426, 4472, 8924, 10029, 2476,
    9329, 13781, 1433, 5884, 10385, 14844, 2489, 9342, 1789, 6241, 10692, 15151, 2796, 7297,
    14150, 1802, 6254, 15507, 3152, 7604, 12056, 2109, 6610, 11062, 15520, 3165, 7960, 12412, 64,
    6917, 11369, 15828, 3521, 7973, 12425, 77, 4872, 11725, 16184, 3829, 8287, 12788, 440, 4892,
    11745, 16204, 4192, 796, 5248, 9749, 16609, 4254, 8706, 1152, 5604, 10056, 14515, 4561, 9062,
    13514, 1165, 5617, 10412, 14871, 2516, 9369, 13821, 1473, 5973, 10425, 14884, 2529, 7324,
    14177, 1829, 6281, 10732, 15191, 2885, 7337, 14190, 1842, 6637, 15547, 3192, 7644, 12145,
    2198, 6650, 11102, 3555, 8007, 12459, 111, 6964, 11465, 15924, 516, 4968, 11821, 16280, 3925,
    8425, 12877, 529, 4981, 9776, 16636, 4281, 8733, 13184, 836, 5337, 9789, 16649, 4294, 9089,
    1192, 5644, 10096, 14555, 4650, 9102, 13554, 6000, 10452, 14911, 2556, 9409, 13910, 1562,
    6013, 10465, 2912, 7364, 14217, 1869, 6321, 10828, 15287, 2932, 7384, 12179, 2232, 6684,
    15643, 3288, 7789, 12241, 2294, 6746, 11541, 16000, 3644, 8096, 12548, 200, 7102, 11554,
    16013, 8452, 12904, 556, 5008, 11861, 16320, 4014, 8465, 12917, 5364, 9816, 16676, 4321, 8773,
    13273, 925, 5377, 9829, 4677, 9129, 13581, 1232, 5684, 10185, 14644, 4690, 9142, 13937, 6047,
    10499, 14958, 2603, 9505, 13957, 1609, 10904, 15363, 3008, 7460, 14313, 1965, 6466, 10917,
    15376, 3021, 7816, 12268, 2321, 6773, 11225, 15683, 3377, 7829, 12281, 7129, 11581, 16040,
    3684, 8136, 12637, 289, 7142, 11594, 8492, 12944, 596, 5048, 11950, 4054, 8505, 13300, 952,
    5404, 9856, 13320, 10219, 7180, 11632, 16091, 3735, 8187, 340, 7193, 11645, 16104, 8543, 647,
    5099, 12001, 16460, 4105, 8556, 13364, 1003, 5455, 9907, 16767, 4412, 8913, 1016, 5468, 10263,
    14722, 4768, 9220, 1323, 5824, 10276, 14735, 4781, 9576, 1680, 6138, 10590, 15049, 2743, 9596,
    14048, 1700, 4092, 15111, 2756, 7208, 1762, 6214, 10665, 3112, 7564, 2069, 6521, 11022, 15480,
    3125, 7577, 24, 6877, 11329, 15788, 3432, 7933, 12385, 37, 6890, 11685, 16144, 8240, 344,
    4845, 11698, 16157, 3802, 13048, 3789, 12692, 8596, 13425, 5528, 14110, 10652, 1076, 15124,
    12023, 11048, 14488, 13794, 11088, 13144, 3568, 15267, 12864, 8069, 13541, 912, 14631, 1589,
    11185, 3658, 4041, 16402, 1960, 8862, 972, 5424, 2323, 6775, 2334, 13672, 14028, 10281, 2385,
    12646, 13002
  ]

/-- The eight ports of the starting tuple, as the pairs of their endpoints of labels `false`
and `true`, in the encoding of `baseWords`. One endpoint of each port lies in `baseWords`. -/
private def ports : List (ℕ × ℕ) :=
  [(16046, 15996), (13065, 13358), (10708, 13158), (15075, 14733), (13677, 14027),
    (12277, 14329), (15910, 1553), (6110, 3716)]

/-- The word of length five with base-7 digits read off from `a`, least significant first. -/
private def decode (a : ℕ) (i : Fin 5) : ZMod 7 := (a / 7 ^ (i : ℕ) : ℕ)

/-- Kernel-friendly test for `Small (decode a - decode b)`: each pair of digits differs by at
most one modulo seven. -/
private def near (a b : ℕ) : Bool :=
  (List.finRange 5).all fun i =>
    decide ((a / 7 ^ (i : ℕ) % 7 + 8 - b / 7 ^ (i : ℕ) % 7) % 7 ≤ 2)

private theorem near_iff (a b : ℕ) : near a b = true ↔ Small (decode a - decode b) := by
  have key : ∀ u : ℕ, u < 7 → ∀ v : ℕ, v < 7 → (decide ((u + 8 - v) % 7 ≤ 2) = true ↔
      ((u : ZMod 7) - v = -1 ∨ (u : ZMod 7) - v = 0 ∨ (u : ZMod 7) - v = 1)) := by
    decide
  simp only [near, List.all_eq_true, List.mem_finRange, true_implies, Small, Pi.sub_apply,
    decode]
  refine forall_congr' fun i => ?_
  rw [← ZMod.natCast_mod (a / _) 7, ← ZMod.natCast_mod (b / _) 7]
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

private theorem near_self (a : ℕ) : near a a = true :=
  (near_iff a a).mpr (small_sub_self _)

private theorem near_comm (a b : ℕ) : near a b = near b a :=
  Bool.eq_iff_iff.mpr ⟨fun h => (near_iff _ _).mpr (small_sub_comm ((near_iff _ _).mp h)),
    fun h => (near_iff _ _).mpr (small_sub_comm ((near_iff _ _).mp h))⟩

/-- In a list whose entries are pairwise related by a symmetric relation that no element bears
to itself, two positions holding unrelated entries are equal. -/
private theorem index_eq {α : Type} {R : α → α → Prop} [Std.Symm R] {l : List α}
    (hl : l.Pairwise R) (hirr : ∀ a, ¬ R a a) {i j : Fin l.length} (h : ¬ R l[i] l[j]) :
    i = j := by
  have hnd : l.Nodup :=
    hl.imp (S := fun a b => a ≠ b) fun {a b} (hab : R a b) (e : a = b) => hirr b (e ▸ hab)
  refine Fin.ext ((hnd.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp ?_)
  by_contra hne
  exact h (hl.forall (List.getElem_mem _) (List.getElem_mem _) hne)

private def portEnd (c : Bool) (p : ℕ × ℕ) : ℕ := if c then p.2 else p.1

/-- Whether `x` is confusable with an endpoint of label `c` of some port. -/
private def hits (c : Bool) (x : ℕ) : Bool := ports.any fun p => near x (portEnd c p)

/-- The label carried by an auxiliary word. -/
private def auxLabel (x : ℕ) : Option Bool :=
  if hits false x then some false else if hits true x then some true else none

private def coreWords : List ℕ :=
  baseWords.filter fun x => !(ports.any fun p => p.1 == x || p.2 == x)

private abbrev Sep (a b : ℕ) : Prop := near a b = false

private instance : Std.Symm Sep := ⟨fun a b h => by rw [Sep, near_comm]; exact h⟩

private abbrev PortSep (p q : ℕ × ℕ) : Prop := ∀ c, near (portEnd c p) (portEnd c q) = false

private instance : Std.Symm PortSep := ⟨fun _ _ h c => by rw [near_comm]; exact h c⟩

private theorem coreWords_sep : coreWords.Pairwise Sep := by
  decide +kernel

private theorem auxWords_sep : auxWords.Pairwise Sep := by
  decide +kernel

private theorem ports_sep : ports.Pairwise PortSep := by
  decide +kernel

private theorem core_ports_sep :
    ∀ x ∈ coreWords, ∀ p ∈ ports, ∀ c, near x (portEnd c p) = false := by
  decide +kernel

private theorem aux_hits : ∀ x ∈ auxWords, (hits false x && hits true x) = false := by
  decide +kernel

private abbrev BaseItem (xs : List ℕ) := Fin coreWords.length ⊕ Fin ports.length ⊕ Fin xs.length

private def baseRole (xs : List ℕ) : BaseItem xs → Role
  | .inl _ => core
  | .inr (.inl _) => port
  | .inr (.inr k) => aux (auxLabel xs[k])

private def basePt (xs : List ℕ) : BaseItem xs → Bool → Fin 5 → ZMod 7
  | .inl i, _ => decode coreWords[i]
  | .inr (.inl p), c => decode (portEnd c ports[p])
  | .inr (.inr k), _ => decode xs[k]

private theorem auxLabel_of_near {x : ℕ} (hx : (hits false x && hits true x) = false)
    {c : Bool} {p : ℕ × ℕ} (hp : p ∈ ports) (h : near x (portEnd c p) = true) :
    auxLabel x = some c := by
  have hc : hits c x = true := List.any_eq_true.mpr ⟨p, hp, h⟩
  cases c
  · simp [auxLabel, hc]
  · simp_all [auxLabel]

-- The same core words and ports work with different certified auxiliary sets.
private def baseWithAux (xs : List ℕ) (xs_sep : xs.Pairwise Sep)
    (hx : ∀ x ∈ xs, (hits false x && hits true x) = false) : Tuple 5 where
  ι := BaseItem xs
  fin := inferInstance
  role := baseRole xs
  pt := basePt xs
  core_sep := by
    rintro (i | p | k) (j | q | k') c d hi hj h <;> simp only [baseRole, reduceCtorEq,
      or_self, or_false, false_or] at hi hj
    · have h' : near coreWords[i] coreWords[j] = true := (near_iff _ _).mpr h
      exact congrArg Sum.inl (index_eq coreWords_sep (R := Sep)
        (fun a => by simp [Sep, near_self]) fun e => Bool.false_ne_true (e.symm.trans h'))
    · have h' : near coreWords[i] (portEnd d ports[q]) = true := (near_iff _ _).mpr h
      exact (Bool.false_ne_true
        ((core_ports_sep _ (List.getElem_mem _) _ (List.getElem_mem _) d).symm.trans h')).elim
  port_sep := by
    rintro (i | p | k) (j | q | k') c hi hj h <;> simp only [baseRole, reduceCtorEq] at hi hj
    refine congrArg (Sum.inr ∘ Sum.inl) (index_eq ports_sep (R := PortSep)
      (fun a ha => by simpa [near_self] using ha true) fun hs => ?_)
    have h' : near (portEnd c ports[p]) (portEnd c ports[q]) = true := (near_iff _ _).mpr h
    exact Bool.false_ne_true ((hs c).symm.trans h')
  aux_sep := by
    rintro (i | p | k) (j | q | k') l l' c d hi hj h <;> simp only [baseRole, reduceCtorEq] at hi hj
    have h' : near xs[k] xs[k'] = true := (near_iff _ _).mpr h
    exact congrArg (Sum.inr ∘ Sum.inr) (index_eq xs_sep (R := Sep)
      (fun a => by simp [Sep, near_self]) fun e => Bool.false_ne_true (e.symm.trans h'))
  aux_port := by
    rintro (i | p | k) (j | q | k') l c d hi hj h <;> simp only [baseRole, reduceCtorEq,
      Role.aux.injEq] at hi hj
    subst hi
    exact auxLabel_of_near (hx _ (List.getElem_mem _)) (List.getElem_mem _) ((near_iff _ _).mpr h)

private theorem c7Realized1 : Realized 5 bpzC7Pi1 :=
  ⟨baseWithAux auxWords auxWords_sep aux_hits, by decide +kernel⟩

-- Both seven-cycle constructions use this product tree on forty five-dimensional blocks.
private def fortyBlockProfile (p : BPZProfile) : BPZProfile :=
  let p₂ := p.star p
  let p₃ := p.star p₂
  let p₅ := p₂.star p₃
  bpzProfileSquareIter 3 p₅

private theorem realizedForty {p : BPZProfile} (h : Realized 5 p) :
    Realized 200 (fortyBlockProfile p) := by
  have h₂ := h.star h
  have h₃ := h.star h₂
  have h₅ := h₂.star h₃
  have h₁₀ := h₅.star h₅
  have h₂₀ := h₁₀.star h₁₀
  exact h₂₀.star h₂₀

private theorem c7Realized40 : Realized 200 bpzC7Pi40 := realizedForty c7Realized1

/-- **Buys–Polak–Zuiddam code for the 7-cycle in length 200.** Let $c$ be the code coordinate
of BPZ's final forty-block seven-cycle profile, and let $M = \max(c, 0)$. There is a finite set
of words of length $200$ over $\mathbb{Z}/7\mathbb{Z}$ that is an independent code for the
$7$-cycle and has exactly $M$ elements.

Source: BPZ, arXiv:2607.29681, the exact forty-block dimension-200 construction. -/
theorem bpz2026CycleSevenConstruction :
  ∃ A : Finset (Fin 200 → ZMod 7), IsCycleCode 7 A ∧ A.card = bpzC7Pi40.code.toNat := by
  obtain ⟨T, hT⟩ := c7Realized40
  obtain ⟨C, hC, hcard⟩ := T.exists_code
  exact ⟨C, hC, hcard.trans (by rw [hT])⟩

/-- **Buys–Polak–Zuiddam lower bound for the capacity of the 7-cycle.** Let $c$ be the code
coordinate of BPZ's final forty-block seven-cycle profile, and let $M = \max(c, 0)$. Then
$M^{1/200}$ is at most the Shannon capacity of the $7$-cycle, as an inequality in $[0, \infty]$.

Source: BPZ, arXiv:2607.29681, the exact dimension-200 root rate. -/
theorem bpz2026CycleSevenLowerBound :
  ENNReal.rpow (bpzC7Pi40.code.toNat : ENNReal) ((200 : ℝ)⁻¹) ≤ shannonCapacityCycle 7
    :=
  cycleConstruction_implies_lowerBound 7 200 _ (by decide) bpz2026CycleSevenConstruction

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
