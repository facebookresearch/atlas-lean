/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Group

/-!
# Isolated bi-orders of free groups (Kourovka Notebook Problem 12.51)

Kourovka Problem 12.51 asks whether some free group `F` of finite rank at least two has a finite
subset `S` such that exactly one bi-invariant total order of `F` makes all elements of `S` positive,
or equivalently whether its free representable `l`-group has a basic element.
`freeGroupHasIsolatedBiOrder_refuted` gives a negative answer for every such rank.

The total orders are bi-invariant (two-sided) orders, as the equivalent formulation with the free
representable `l`-group shows: strict total orders `r` with `r a b → r (c a d) (c b d)`. Rank 1 is
excluded as in the problem (`ℤ` has two bi-orders and `S = {x}` singles one out). The refuted
statement is existential in the rank `n ≥ 2`, so its negation is stronger than a negative answer for
one rank.

## The proof

Let `P` be the set of positive elements of a bi-order of the free group `F`, and let `S ⊆ P` be
finite. It suffices to find a function `σ` from `F` to the signs `-1`, `0` and `1` that is odd and
invariant under conjugation, satisfies `σ (u v) = max (σ u) (σ v)` whenever `σ u ≥ 0` and
`σ v ≥ 0`, is `1` on `S`, and vanishes at some `g ≠ 1`. The elements with `σ = 0` can then be
ordered by `P` or by its inverse, which gives two bi-orders (`IsPositiveCone.lex`).

* An archimedean ordered group is commutative by Hölder's argument. So some elements other than `1`
  are infinitely small relative to all conjugates `q s q⁻¹`, where `s ∈ S` and `q` is a final
  segment of the word of `s`. They form, with `1`, a convex subgroup `U ≠ 1` that contains none of
  these conjugates (`exists_small`). If `U` is normal, let `σ` be the sign in the given order
  outside `U` and `0` on `U` (`exists_sign_of_normal`).
* Otherwise some letter `b`, a generator or its inverse, satisfies `U < b U b⁻¹`. The conjugates of
  `U` form a chain. Read the letters of a word from right to left and let them conjugate a member
  `K` of the chain, its *height*. The letter `b` *crosses* when it is read at height `U`, and `b⁻¹`
  when it brings the height back to `U`. A crossing changes the *level*, an integer, by one. All
  other letters are recorded, separately for each level (`walk`). So `g` and `K` determine a change
  of level and a word for each level, and every recorded word is shorter than the word of `g` if
  there is a crossing.
* If `b` or `b⁻¹` occurs in the word of `g`, there is a largest `K` in the chain from which the walk
  crosses. If `g ∉ K`, or if there is no such `K`, then `σ g` is the sign of `g` in the given order.
  Otherwise `σ g` is the sign of the change of level or, if the level does not change, the value of
  `σ` at the word recorded at the highest level where this value is not `0` (and `0` if there is no
  such level). This is a recursion on the length of the word (`newSign`).
* The same rule computes `σ g` from every larger member of the chain. So the words of `u`, `v` and
  `u v` can be read from a common height, and the first three properties of `σ` follow by induction
  on the length (`newSign_mul`, `newSign_inv`, `newSign_conj`). The choice of `U` gives `σ = 1` on
  `S` (`newSign_eq_one`).
* Read from height `U`, some word crosses exactly twice, first up and last down, and records a
  nontrivial word in between, while another nontrivial word never crosses. Both return to height
  `U`, and they are recorded at different levels. So `σ` vanishes at their commutator, which is not
  `1` because commuting elements of a free group are powers of a common element
  (`exists_newSign_eq_zero`).

The proof uses standard facts on ordered groups: Hölder's theorem, the chain of convex subgroups,
the convex subgroup of infinitesimals, and re-ordering a convex subgroup to get a second order,
which is standard in work on spaces of orders.

Source: Kourovka Notebook, Problem 12.51. UnsolvedMath record UM-00700870 (`KOU-12.51`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0. The theorem's docstring credits the known resolution; the
formal proof is written here.
-/

namespace MathlibExt.GroupTheory.FreeGroupIsolatedBiOrderKourovka12Problem51Wanted

@[expose] public section

/-- **Bi-invariant strict total orders on a group.** A relation $r$ on a group $G$ is a bi-invariant
order if $r$ is a strict total order on $G$ (irreflexive, transitive and trichotomous) and
$r(a, b)$ implies $r(cad, cbd)$ for all $a, b, c, d \in G$. -/
def IsBiOrder {G : Type*} [Group G] (r : G → G → Prop) : Prop :=
  IsStrictTotalOrder G r ∧ ∀ a b c d : G, r a b → r (c * a * d) (c * b * d)

/-- **Kourovka Problem 12.51 (isolated bi-orders of free groups).** The statement that for some
natural number $n \ge 2$ there is a finite subset $S$ of the free group $F_n$ on $n$ generators
such that exactly one bi-invariant strict total order $<$ on $F_n$ (a strict total order such that
$a < b$ implies $cad < cbd$ for all $a, b, c, d \in F_n$) makes every element of $S$ positive, that
is, satisfies $1 < s$ for all $s \in S$. Such an order is an isolated point of the space of
bi-orders of $F_n$. -/
def freeGroupHasIsolatedBiOrder : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ S : Finset (FreeGroup (Fin n)),
    ∃! r : FreeGroup (Fin n) → FreeGroup (Fin n) → Prop, IsBiOrder r ∧ ∀ s ∈ S, r 1 s

end

open FreeGroup (mk of norm Red norm_mul_le norm_mk_le)
open scoped Pointwise

/-! ### Positive cones and convex subgroups -/

section Cone

variable {G : Type*} [Group G] {P : G → Prop}

/- The set of positive elements of a bi-invariant strict total order. -/
private structure IsPositiveCone (P : G → Prop) : Prop where
  one : ¬ P 1
  mul : ∀ {a b}, P a → P b → P (a * b)
  conj : ∀ {a} (g : G), P a → P (g * a * g⁻¹)
  tri : ∀ a, a = 1 ∨ P a ∨ P a⁻¹

private lemma IsBiOrder.isPositiveCone {r : G → G → Prop} (h : IsBiOrder r) :
    IsPositiveCone (r 1) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.irrefl 1, fun {a b} ha hb ↦ ?_, fun {a} g ha ↦ by simpa using h2 1 a g g⁻¹ ha,
    fun a ↦ ?_⟩
  · exact h1.trans _ _ _ ha (by simpa using h2 1 b a 1 hb)
  · by_cases h : r 1 a
    · exact .inr (.inl h)
    by_cases h' : r a 1
    · exact .inr (.inr (by simpa using h2 a 1 a⁻¹ 1 h'))
    · exact .inl (h1.trichotomous 1 a h h').symm

namespace IsPositiveCone

private lemma not_inv (hP : IsPositiveCone P) {a : G} (h : P a) : ¬ P a⁻¹ :=
  fun h' ↦ hP.one (by simpa using hP.mul h h')

private lemma ne_one (hP : IsPositiveCone P) {a : G} (h : P a) : a ≠ 1 := by
  rintro rfl
  exact hP.one h

private lemma conj' (hP : IsPositiveCone P) {a : G} (g : G) (h : P a) : P (g⁻¹ * a * g) := by
  simpa using hP.conj g⁻¹ h

private lemma lt_or (hP : IsPositiveCone P) {a b : G} (h : a ≠ b) :
    P (a⁻¹ * b) ∨ P (b⁻¹ * a) := by
  rcases hP.tri (a⁻¹ * b) with h' | h' | h'
  · exact absurd (inv_mul_eq_one.mp h') h
  · exact .inl h'
  · exact .inr (by simpa using h')

private lemma isStrictTotalOrder (hP : IsPositiveCone P) :
    IsStrictTotalOrder G fun a b ↦ P (a⁻¹ * b) where
  irrefl a h := hP.one (by simpa using h)
  trans a b c h1 h2 := by simpa [mul_assoc] using hP.mul h1 h2
  trichotomous a b h1 h2 := by
    by_contra hne
    exact (hP.lt_or hne).elim h1 h2

private lemma isBiOrder (hP : IsPositiveCone P) : IsBiOrder fun a b ↦ P (a⁻¹ * b) :=
  ⟨hP.isStrictTotalOrder, fun a b c d h ↦ by simpa [mul_assoc] using hP.conj' d h⟩

/- The reversed order. -/
private lemma op (hP : IsPositiveCone P) : IsPositiveCone fun g ↦ P g⁻¹ where
  one := by simpa using hP.one
  mul ha hb := by
    rw [mul_inv_rev]
    exact hP.mul hb ha
  conj g ha := by simpa [mul_assoc] using hP.conj g ha
  tri a := by simpa using (hP.tri a).imp_right Or.symm

/- The lexicographic combination of a sign function with an order on its zeros. -/
private lemma lex (hP : IsPositiveCone P) {σ : G → SignType} (hinv : ∀ g, σ g⁻¹ = -σ g)
    (hconj : ∀ g h, σ (h * g * h⁻¹) = σ g)
    (hmul : ∀ u v, 0 ≤ σ u → 0 ≤ σ v → σ (u * v) = max (σ u) (σ v)) :
    IsPositiveCone fun g ↦ σ g = 1 ∨ σ g = 0 ∧ P g := by
  have h1 : σ 1 = 0 := by
    have h := hinv 1
    rw [inv_one] at h
    revert h
    generalize σ 1 = s
    revert s
    decide
  refine ⟨?_, fun {a b} ha hb ↦ ?_, fun {a} g ha ↦ ?_, fun a ↦ ?_⟩
  · simpa [h1] using hP.one
  · have ha' : 0 ≤ σ a := by rcases ha with h | ⟨h, _⟩ <;> simp [h]
    have hb' : 0 ≤ σ b := by rcases hb with h | ⟨h, _⟩ <;> simp [h]
    rw [hmul a b ha' hb']
    rcases ha with h | ⟨h, ha⟩
    · rcases hb with h' | ⟨h', hb⟩ <;> simp [h, h']
    · rcases hb with h' | ⟨h', hb⟩
      · simp [h, h']
      · exact .inr ⟨by simp [h, h'], hP.mul ha hb⟩
  · rw [hconj]
    exact ha.imp_right fun h ↦ ⟨h.1, hP.conj g h.2⟩
  · rw [hinv]
    rcases SignType.trichotomy (σ a) with h | h | h
    · exact .inr (.inr (.inl (by rw [h, neg_neg])))
    · rcases hP.tri a with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl (.inr ⟨h, h'⟩))
      · exact .inr (.inr (.inr ⟨by rw [h, neg_zero], h'⟩))
    · exact .inr (.inl (.inl h))

end IsPositiveCone

/- Convexity of a subgroup, stated with positive elements. -/
private def IsConvex (P : G → Prop) (K : Subgroup G) : Prop :=
  ∀ a b, P a → P b → a * b ∈ K → a ∈ K

namespace IsConvex

private lemma right {K : Subgroup G} (h : IsConvex P K) {a b : G} (ha : P a) (hb : P b)
    (hab : a * b ∈ K) : b ∈ K :=
  (K.mul_mem_cancel_left (h a b ha hb hab)).mp hab

private lemma total {K L : Subgroup G} (hK : IsConvex P K) (hP : IsPositiveCone P)
    (hL : IsConvex P L) : K ≤ L ∨ L ≤ K := by
  have pos : ∀ K L : Subgroup G, ¬ K ≤ L → ∃ a, P a ∧ a ∈ K ∧ a ∉ L := fun K L h ↦ by
    obtain ⟨a, ha, haL⟩ := Set.not_subset.mp h
    rcases (hP.tri a).resolve_left (by rintro rfl; exact haL L.one_mem) with h | h
    · exact ⟨a, h, ha, haL⟩
    · exact ⟨a⁻¹, h, K.inv_mem ha, fun h' ↦ haL (inv_mem_iff.mp h')⟩
  by_contra! hc
  obtain ⟨a, pa, haK, haL⟩ := pos K L hc.1
  obtain ⟨b, pb, hbL, hbK⟩ := pos L K hc.2
  rcases hP.lt_or (by rintro rfl; exact haL hbL : a ≠ b) with h | h
  · exact haL (hL a _ pa h (by simpa using hbL))
  · exact hbK (hK b _ pb h (by simpa using haK))

private lemma smul {K : Subgroup G} (h : IsConvex P K) (hP : IsPositiveCone P) (g : G) :
    IsConvex P (MulAut.conj g • K) := by
  intro a b pa pb hab
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def] at hab ⊢
  rw [map_mul] at hab
  exact h _ _ (by simpa using hP.conj' g pa) (by simpa using hP.conj' g pb) hab

/- A factor in a convex subgroup does not change the sign of an element outside it. -/
private lemma pos_mul_of_mem_left {K : Subgroup G} (h : IsConvex P K) (hP : IsPositiveCone P)
    {u v : G} (hu : u ∈ K) (hv : v ∉ K) (pv : P v) : P (u * v) := by
  rcases hP.tri (u * v) with h' | h' | h'
  · exact absurd ((K.mul_mem_cancel_left hu).mp (h' ▸ K.one_mem)) hv
  · exact h'
  · exact absurd (h v (u * v)⁻¹ pv h' (by simpa using hu)) hv

private lemma pos_mul_of_mem_right {K : Subgroup G} (h : IsConvex P K) (hP : IsPositiveCone P)
    {u v : G} (hu : u ∉ K) (hv : v ∈ K) (pu : P u) : P (u * v) := by
  rcases hP.tri (u * v) with h' | h' | h'
  · exact absurd ((K.mul_mem_cancel_right hv).mp (h' ▸ K.one_mem)) hu
  · exact h'
  · exact absurd (h.right h' pu (by simpa using hv)) hu

end IsConvex

open Classical in
/- The sign of an element in the given order. -/
private noncomputable def orderSign (P : G → Prop) (g : G) : SignType :=
  if g = 1 then 0 else if P g then 1 else -1

@[simp] private lemma orderSign_one : orderSign P 1 = 0 := by simp [orderSign]

private lemma orderSign_of_pos (hP : IsPositiveCone P) {g : G} (h : P g) : orderSign P g = 1 := by
  simp [orderSign, hP.ne_one h, h]

private lemma orderSign_of_inv_pos (hP : IsPositiveCone P) {g : G} (h : P g⁻¹) :
    orderSign P g = -1 := by
  have h1 : g ≠ 1 := by simpa using hP.ne_one h
  have h2 : ¬ P g := fun h' ↦ hP.not_inv h' h
  simp [orderSign, h1, h2]

private lemma orderSign_inv (hP : IsPositiveCone P) (g : G) :
    orderSign P g⁻¹ = -orderSign P g := by
  rcases hP.tri g with rfl | h | h
  · simp
  · rw [orderSign_of_pos hP h, orderSign_of_inv_pos hP (by simpa using h)]
  · rw [orderSign_of_pos hP h, orderSign_of_inv_pos hP h, neg_neg]

private lemma orderSign_conj (hP : IsPositiveCone P) (g h : G) :
    orderSign P (h * g * h⁻¹) = orderSign P g := by
  rcases hP.tri g with rfl | h' | h'
  · simp
  · rw [orderSign_of_pos hP h', orderSign_of_pos hP (hP.conj h h')]
  · rw [orderSign_of_inv_pos hP h', orderSign_of_inv_pos hP]
    simpa [mul_assoc] using hP.conj h h'

private lemma eq_one_or_pos (hP : IsPositiveCone P) {g : G} (h : 0 ≤ orderSign P g) :
    g = 1 ∨ P g := by
  refine (hP.tri g).imp_right fun h' ↦ h'.resolve_right fun h' ↦ ?_
  rw [orderSign_of_inv_pos hP h'] at h
  exact absurd h (by decide)

private lemma pos_of_notMem (hP : IsPositiveCone P) {K : Subgroup G} {g : G} (hg : g ∉ K)
    (h : 0 ≤ orderSign P g) : P g :=
  (eq_one_or_pos hP h).resolve_left (by rintro rfl; exact hg K.one_mem)

private lemma orderSign_mul (hP : IsPositiveCone P) {u v : G} (hu : 0 ≤ orderSign P u)
    (hv : 0 ≤ orderSign P v) : orderSign P (u * v) = max (orderSign P u) (orderSign P v) := by
  rcases eq_one_or_pos hP hu with rfl | hu'
  · simp [hv]
  rcases eq_one_or_pos hP hv with rfl | hv'
  · simp [hu]
  rw [orderSign_of_pos hP hu', orderSign_of_pos hP hv', orderSign_of_pos hP (hP.mul hu' hv'),
    max_self]

/- The sign in the order on the quotient by a nontrivial normal convex subgroup `U`. It vanishes on
`U`. -/
private lemma exists_sign_of_normal (hP : IsPositiveCone P) {U : Subgroup G} [hn : U.Normal]
    (hU : IsConvex P U) (hne : U ≠ ⊥) :
    ∃ σ : G → SignType, (∀ g, σ g⁻¹ = -σ g) ∧ (∀ g h, σ (h * g * h⁻¹) = σ g) ∧
      (∀ u v, 0 ≤ σ u → 0 ≤ σ v → σ (u * v) = max (σ u) (σ v)) ∧ (∀ s, P s → s ∉ U → σ s = 1) ∧
        ∃ g, g ≠ 1 ∧ σ g = 0 := by
  classical
  refine ⟨fun g ↦ if g ∈ U then 0 else orderSign P g, fun g ↦ ?_, fun g h ↦ ?_,
    fun u v hu hv ↦ ?_, fun s hs hsU ↦ by simp [hsU, orderSign_of_pos hP hs], ?_⟩
  · by_cases hg : g ∈ U <;> simp [hg, orderSign_inv hP]
  · have h1 : h * g * h⁻¹ ∈ U ↔ g ∈ U :=
      ⟨fun h' ↦ by simpa [mul_assoc] using hn.conj_mem _ h' h⁻¹, fun h' ↦ hn.conj_mem _ h' h⟩
    simp only [h1, orderSign_conj hP]
  · by_cases huU : u ∈ U
    · by_cases hvU : v ∈ U
      · simp [huU, hvU, U.mul_mem huU hvU]
      · have huv : u * v ∉ U := fun h ↦ hvU ((U.mul_mem_cancel_left huU).mp h)
        simp only [huU, hvU, huv, ite_true, ite_false] at hu hv ⊢
        have hv' := pos_of_notMem hP hvU hv
        rw [orderSign_of_pos hP hv',
          orderSign_of_pos hP (hU.pos_mul_of_mem_left hP huU hvU hv')]
        rfl
    · by_cases hvU : v ∈ U
      · have huv : u * v ∉ U := fun h ↦ huU ((U.mul_mem_cancel_right hvU).mp h)
        simp only [huU, hvU, huv, ite_true, ite_false] at hu hv ⊢
        have hu' := pos_of_notMem hP huU hu
        rw [orderSign_of_pos hP hu',
          orderSign_of_pos hP (hU.pos_mul_of_mem_right hP huU hvU hu')]
        rfl
      · simp only [huU, hvU, ite_false] at hu hv ⊢
        have huv : u * v ∉ U := fun h ↦
          huU (hU u v (pos_of_notMem hP huU hu) (pos_of_notMem hP hvU hv) h)
        rw [ite_eq_right huv, orderSign_mul hP hu hv]
  · obtain ⟨⟨g, hg⟩, hg1⟩ := U.ne_bot_iff_exists_ne_one.mp hne
    exact ⟨g, fun h ↦ hg1 (Subtype.ext h), by simp [hg]⟩

end Cone

/-! ### Infinitely small elements -/

section Small

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

omit [MulLeftMono G] [MulRightMono G] in
private lemma exists_pow_le_lt {a g : G} (ha : 1 < a) (h : ∃ n : ℕ, a < g ^ n) :
    ∃ m : ℕ, g ^ m ≤ a ∧ a < g ^ (m + 1) := by
  classical
  have h1 := Nat.find_spec h
  obtain ⟨m, hm⟩ : ∃ m, Nat.find h = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero] at h1
    exact absurd ha h1.not_gt
  rw [hm] at h1
  exact ⟨m, not_lt.mp (Nat.find_min h (by omega)), h1⟩

/- Hölder's argument: two positive elements commute if the powers of every positive element
eventually exceed both of them. -/
private lemma mul_comm_of_exists_lt_pow {a b : G} (ha : 1 < a) (hb : 1 < b)
    (ha' : ∀ g : G, 1 < g → ∃ n : ℕ, a < g ^ n) (hb' : ∀ g : G, 1 < g → ∃ n : ℕ, b < g ^ n) :
    a * b = b * a := by
  by_contra hne
  wlog h : b * a < a * b generalizing a b
  · exact this hb ha hb' ha' (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp h) hne)
  obtain ⟨c, hc⟩ : ∃ c, c * (b * a) = a * b := ⟨a * b * (b * a)⁻¹, by group⟩
  have hc1 : 1 < c := by rwa [← hc, lt_mul_iff_one_lt_left'] at h
  -- the square of every positive element exceeds `c`
  have step1 : ∀ g : G, 1 < g → c < g * g := fun g hg ↦ by
    obtain ⟨m, hm1, hm2⟩ := exists_pow_le_lt ha (ha' g hg)
    obtain ⟨k, hk1, hk2⟩ := exists_pow_le_lt hb (hb' g hg)
    refine lt_of_mul_lt_mul_right' (a := b * a) ?_
    calc c * (b * a) = a * b := hc
      _ < g ^ (m + 1) * g ^ (k + 1) := mul_lt_mul_of_lt_of_lt hm2 hk2
      _ = g * g * (g ^ k * g ^ m) := by
        rw [← pow_add, ← pow_add, ← pow_two, ← pow_add]
        congr 1
        omega
      _ ≤ g * g * (b * a) := mul_le_mul_right (mul_le_mul' hk1 hm1) _
  -- so `c` is the least positive element
  have step2 : ∀ g : G, 1 < g → c ≤ g := fun g hg ↦ by
    by_contra! hlt
    have h1 : 1 < g⁻¹ * c := by rwa [lt_inv_mul_iff_mul_lt, mul_one]
    have h2 : g * (g⁻¹ * c) = c := mul_inv_cancel_left g c
    rcases le_total g (g⁻¹ * c) with h3 | h3
    · exact absurd (step1 g hg) (not_lt.mpr ((mul_le_mul_right h3 g).trans_eq h2))
    · exact absurd (step1 _ h1) (not_lt.mpr ((mul_le_mul_left h3 _).trans_eq h2))
  -- and `a` and `b` are powers of `c`
  have step3 : ∀ x : G, 1 < x → (∃ n : ℕ, x < c ^ n) → ∃ m : ℕ, x = c ^ m := fun x hx hn ↦ by
    obtain ⟨m, hm1, hm2⟩ := exists_pow_le_lt hx hn
    refine ⟨m, by_contra fun hne ↦ hm2.not_ge ?_⟩
    have h1 := step2 ((c ^ m)⁻¹ * x) (by
      rw [lt_inv_mul_iff_mul_lt, mul_one]
      exact lt_of_le_of_ne hm1 (Ne.symm hne))
    rwa [le_inv_mul_iff_mul_le, ← pow_succ] at h1
  obtain ⟨m, rfl⟩ := step3 a ha (ha' c hc1)
  obtain ⟨k, rfl⟩ := step3 b hb (hb' c hc1)
  exact hne (by rw [← pow_add, ← pow_add, add_comm])

/- The elements all of whose powers stay below `e`. -/
private def small {e : G} (he : 1 < e) : Subgroup G where
  carrier := {g | ∀ n : ℤ, g ^ n < e}
  one_mem' n := by simpa using he
  inv_mem' {g} hg n := by simpa [← zpow_neg] using hg (-n)
  mul_mem' {g h} hg hh n := by
    have key : ∀ g h : G, (∀ n : ℤ, g ^ n < e) → (∀ n : ℤ, h ^ n < e) → ∀ n : ℕ,
        (g * h) ^ n < e := fun g h hg hh n ↦ by
      rcases le_total g h with hgh | hgh
      · refine (pow_le_pow_left' (mul_le_mul_left hgh h) n).trans_lt ?_
        simpa [pow_two, zpow_mul] using hh (2 * n)
      · refine (pow_le_pow_left' (mul_le_mul_right hgh g) n).trans_lt ?_
        simpa [pow_two, zpow_mul] using hg (2 * n)
    rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
    · simpa using key g h hg hh m
    · have := key h⁻¹ g⁻¹ (fun n ↦ by simpa [← zpow_neg] using hh (-n))
        (fun n ↦ by simpa [← zpow_neg] using hg (-n)) m
      rwa [zpow_neg, zpow_natCast, ← inv_pow, mul_inv_rev]

private lemma small_convex {e : G} (he : 1 < e) {a b : G} (ha : 1 < a) (hb : 1 < b)
    (hab : a * b ∈ small he) : a ∈ small he := by
  intro n
  rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · have := hab m
    rw [zpow_natCast] at this ⊢
    exact (pow_le_pow_left' (le_mul_of_one_le_right' hb.le) m).trans_lt this
  · rw [zpow_neg, zpow_natCast]
    exact (inv_le_one'.mpr (one_le_pow_of_one_le' ha.le m)).trans_lt he

private lemma notMem_small {e g : G} (he : 1 < e) (hg : e ≤ g) : g ∉ small he := fun h ↦
  hg.not_gt (by simpa using h 1)

/- If no element is infinitely small relative to `e`, then `e` commutes with its conjugates. -/
private lemma commute_conj_of_small_eq_bot {e : G} (he : 1 < e) (h : small he = ⊥) (f : G) :
    Commute e (f * e * f⁻¹) := by
  have key : ∀ g : G, 1 < g → ∃ n : ℕ, e < g ^ n := fun g hg ↦ by
    have h1 : g ∉ small he := by
      rw [h, Subgroup.mem_bot]
      exact hg.ne'
    obtain ⟨n, hn⟩ : ∃ n : ℤ, e ≤ g ^ n := by simpa [small] using h1
    rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
    · refine ⟨m + 1, ?_⟩
      rw [zpow_natCast] at hn
      rw [pow_succ]
      exact hn.trans_lt (lt_mul_of_one_lt_right' _ hg)
    · rw [zpow_neg, zpow_natCast] at hn
      exact absurd (hn.trans (inv_le_one'.mpr (one_le_pow_of_one_le' hg.le m))) he.not_ge
  have conj_lt : ∀ {x y : G} (f : G), x < y → f * x * f⁻¹ < f * y * f⁻¹ := fun f h ↦
    mul_lt_mul_left (mul_lt_mul_right h f) f⁻¹
  refine mul_comm_of_exists_lt_pow he (by simpa using conj_lt f he) key fun g hg ↦ ?_
  obtain ⟨n, hn⟩ := key (f⁻¹ * g * f) (by simpa using conj_lt f⁻¹ hg)
  refine ⟨n, ?_⟩
  have := conj_lt f hn
  rwa [← conj_pow, show f * (f⁻¹ * g * f) * f⁻¹ = g by group] at this

end Small

section FreeGroup

variable {α : Type*} [Nontrivial α] {P : FreeGroup α → Prop}

/- In a bi-ordered free group of rank at least two, a nontrivial element does not commute with all
its conjugates: a generator of its centralizer would be central. -/
private lemma exists_not_commute_conj (hP : IsPositiveCone P) {e : FreeGroup α} (he : e ≠ 1) :
    ∃ f, ¬ Commute e (f * e * f⁻¹) := by
  by_contra! hc
  obtain ⟨⟨r, hr⟩, hgen⟩ := IsFreeGroup.isCyclic_centralizer he
  have hre : Commute r e := Subgroup.mem_centralizer_singleton_iff.mp hr
  have hgen' : ∀ x, Commute x e → ∃ m : ℤ, r ^ m = x := fun x hx ↦ by
    obtain ⟨m, hm⟩ := hgen ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr hx.eq⟩
    exact ⟨m, by simpa using congrArg Subtype.val hm⟩
  have hr1 : r ≠ 1 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hgen' e rfl
    exact he (by simpa using hm.symm)
  have hconj : ∀ f, ∃ m : ℤ, r ^ m = f * r * f⁻¹ := fun f ↦ by
    refine hgen' _ (IsFreeGroup.commute_trans (b := f * e * f⁻¹) ?_ (hc f).symm (by simpa using he))
    have := congrArg (fun x ↦ f * x * f⁻¹) hre.eq
    simpa [Commute, SemiconjBy, mul_assoc] using this
  have hcen : r ∈ Subgroup.center (FreeGroup α) := by
    rw [Subgroup.mem_center_iff]
    intro f
    obtain ⟨m, hm⟩ := hconj f
    obtain ⟨k, hk⟩ := hconj f⁻¹
    have h1 : r ^ (m * k - 1) = 1 := by
      rw [zpow_sub, zpow_mul, hm, conj_zpow, hk]
      group
    have h2 := sub_eq_zero.mp ((IsMulTorsionFree.zpow_eq_one_iff_right hr1).mp h1)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with rfl | rfl
    · rw [zpow_one] at hm
      conv_rhs => rw [hm]
      group
    · rw [zpow_neg, zpow_one] at hm
      rcases (hP.tri r).resolve_left hr1 with h | h
      · exact absurd (hm ▸ hP.conj f h) (hP.not_inv h)
      · refine absurd ?_ (hP.not_inv h)
        rw [hm, show f * r * f⁻¹ = (f * r⁻¹ * f⁻¹)⁻¹ by group, inv_inv]
        exact hP.conj f h
  rw [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at hcen
  exact hr1 hcen

/- Finitely many nontrivial elements of a bi-ordered free group of rank at least two lie outside
some nontrivial convex subgroup. -/
private lemma exists_small (hP : IsPositiveCone P) (E : Finset (FreeGroup α))
    (hE : ∀ e ∈ E, e ≠ 1) :
    ∃ U : Subgroup (FreeGroup α), IsConvex P U ∧ U ≠ ⊥ ∧ ∀ e ∈ E, e ∉ U := by
  classical
  have := hP.isStrictTotalOrder
  let : LinearOrder (FreeGroup α) := linearOrderOfSTO fun a b : FreeGroup α ↦ P (a⁻¹ * b)
  have lt_iff : ∀ a b : FreeGroup α, a < b ↔ P (a⁻¹ * b) := fun a b ↦ Iff.rfl
  have one_lt : ∀ a : FreeGroup α, 1 < a ↔ P a := fun a ↦ by rw [lt_iff]; simp
  have mono : ∀ f : FreeGroup α → FreeGroup α, (∀ a b, a < b → f a < f b) → ∀ a b, a ≤ b →
      f a ≤ f b := fun f hf a b h ↦ h.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hf a b h).le
  have : MulLeftMono (FreeGroup α) := ⟨fun c a b ↦ mono (c * ·) (fun a b h ↦ by
    rw [lt_iff] at h ⊢
    simpa [mul_assoc] using h) a b⟩
  have : MulRightMono (FreeGroup α) := ⟨fun c a b ↦ mono (· * c) (fun a b h ↦ by
    rw [lt_iff] at h ⊢
    simpa [mul_assoc] using hP.conj' c h) a b⟩
  -- replace each element by its positive power `e` or `e⁻¹`
  let p : FreeGroup α → FreeGroup α := fun e ↦ if P e then e else e⁻¹
  have hp : ∀ e, e ≠ 1 → 1 < p e := fun e he ↦ by
    rw [one_lt]
    simp only [p]
    split_ifs with h
    · exact h
    · exact ((hP.tri e).resolve_left he).resolve_left h
  obtain ⟨a⟩ : Nonempty α := inferInstance
  let E' := (insert (of a) E).image p
  have hne : E'.Nonempty := ⟨p (of a), Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
  have h1 : 1 < E'.min' hne := by
    obtain ⟨x, hx, h⟩ := Finset.mem_image.mp (E'.min'_mem hne)
    rw [← h]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp _ (FreeGroup.of_ne_one a)
    · exact hp _ (hE x hx)
  refine ⟨small h1, fun a b ha hb hab ↦ small_convex h1 ((one_lt a).mpr ha) ((one_lt b).mpr hb) hab,
    fun hbot ↦ ?_, fun e he hmem ↦ ?_⟩
  · obtain ⟨f, hf⟩ := exists_not_commute_conj hP h1.ne'
    exact hf (commute_conj_of_small_eq_bot h1 hbot f)
  · refine notMem_small h1
      (E'.min'_le _ (Finset.mem_image_of_mem p (Finset.mem_insert_of_mem he))) ?_
    simp only [p]
    split_ifs
    · exact hmem
    · exact inv_mem hmem

end FreeGroup

/-! ### The sign at the highest level -/

section Top

open Classical in
/- The value at the largest index where the function does not vanish, and `0` if there is none. -/
private noncomputable def topSign (φ : ℤ → SignType) : SignType :=
  if h : ∃ m, φ m ≠ 0 ∧ ∀ i > m, φ i = 0 then φ h.choose else 0

private lemma topSign_eq {φ : ℤ → SignType} {m : ℤ} (h1 : φ m ≠ 0) (h2 : ∀ i > m, φ i = 0) :
    topSign φ = φ m := by
  have h : ∃ m, φ m ≠ 0 ∧ ∀ i > m, φ i = 0 := ⟨m, h1, h2⟩
  rw [topSign, dite_eq_left h]
  obtain ⟨h3, h4⟩ := h.choose_spec
  rcases lt_trichotomy h.choose m with h5 | h5 | h5
  · exact absurd (h4 m h5) h1
  · rw [h5]
  · exact absurd (h2 _ h5) h3

private lemma topSign_zero {φ : ℤ → SignType} (h : ∀ m, φ m = 0) : topSign φ = 0 := by
  rw [topSign, dite_eq_right]
  rintro ⟨m, h1, _⟩
  exact h1 (h m)

private lemma eq_zero_or_exists_top {φ : ℤ → SignType} (hf : {m | φ m ≠ 0}.Finite) :
    (∀ m, φ m = 0) ∨ ∃ m, φ m ≠ 0 ∧ ∀ i > m, φ i = 0 := by
  by_cases! h : ∀ m, φ m = 0
  · exact .inl h
  · obtain ⟨n, hn, hmax⟩ := hf.exists_maximal h
    exact .inr ⟨n, hn, fun i hi ↦ by_contra fun hc ↦ (hmax hc hi.le).not_gt hi⟩

private lemma topSign_single (s : SignType) : topSign (fun m ↦ if m = 0 then s else 0) = s := by
  by_cases h : s = 0
  · exact (topSign_zero (by simp [h])).trans h.symm
  · rw [topSign_eq (m := 0) (by simpa using h) fun i hi ↦ by simp [ne_of_gt hi]]
    simp

private lemma topSign_shift {φ ψ : ℤ → SignType} (hf : {m | φ m ≠ 0}.Finite) (d : ℤ)
    (h : ∀ i, ψ (i - d) = φ i) : topSign ψ = topSign φ := by
  have h' (i) : ψ i = φ (i + d) := by simpa using h (i + d)
  rcases eq_zero_or_exists_top hf with h0 | ⟨m, h1, h2⟩
  · rw [topSign_zero h0, topSign_zero fun m ↦ by rw [h', h0]]
  · rw [topSign_eq h1 h2, topSign_eq (m := m - d) (by rwa [h m]) fun i hi ↦ ?_, h m]
    rw [h', h2 _ (by omega)]

private lemma topSign_neg {φ ψ : ℤ → SignType} (hf : {m | φ m ≠ 0}.Finite)
    (h : ∀ i, ψ i = -φ i) : topSign ψ = -topSign φ := by
  have neg_ne : ∀ s : SignType, s ≠ 0 → -s ≠ 0 := by decide
  rcases eq_zero_or_exists_top hf with h0 | ⟨m, h1, h2⟩
  · rw [topSign_zero h0, topSign_zero fun m ↦ by rw [h, h0, neg_zero], neg_zero]
  · rw [topSign_eq h1 h2, topSign_eq (m := m) (by rw [h]; exact neg_ne _ h1) fun i hi ↦ ?_, h]
    rw [h, h2 _ hi, neg_zero]

/- At the larger of the two top indices the maximum is nonzero, and it vanishes above. -/
private lemma topSign_max {φ ψ χ : ℤ → SignType} (hφ : {m | φ m ≠ 0}.Finite)
    (hψ : {m | ψ m ≠ 0}.Finite) (h : ∀ m, 0 ≤ φ m → 0 ≤ ψ m → χ m = max (φ m) (ψ m))
    (h1 : 0 ≤ topSign φ) (h2 : 0 ≤ topSign ψ) :
    topSign χ = max (topSign φ) (topSign ψ) := by
  have one_of : ∀ s : SignType, s ≠ 0 → 0 ≤ s → s = 1 := by decide
  -- the case where the top index `m` of one function is at least that of the other
  have key : ∀ {φ ψ : ℤ → SignType} {m : ℤ}, φ m ≠ 0 → (∀ i > m, φ i = 0) → 0 ≤ topSign φ →
      0 ≤ ψ m → (∀ i > m, ψ i = 0) → (∀ i, 0 ≤ φ i → 0 ≤ ψ i → χ i = max (φ i) (ψ i)) →
      topSign χ = 1 ∧ topSign φ = 1 := by
    intro φ ψ m hm hm' h1 h2 hψ h
    rw [topSign_eq hm hm'] at h1 ⊢
    have h3 : χ m = 1 := by
      rw [h m h1 h2, one_of _ hm h1]
      exact max_eq_left (SignType.le_one _)
    refine ⟨?_, one_of _ hm h1⟩
    rw [topSign_eq (m := m) (by rw [h3]; decide) fun i hi ↦ ?_, h3]
    rw [h i (hm' i hi).ge (hψ i hi).ge, hm' i hi, hψ i hi, max_self]
  have h' : ∀ m, 0 ≤ ψ m → 0 ≤ φ m → χ m = max (ψ m) (φ m) := fun m h1 h2 ↦ by
    rw [h m h2 h1, max_comm]
  rcases eq_zero_or_exists_top hφ with h0 | ⟨m, hm, hm'⟩
  · rcases eq_zero_or_exists_top hψ with h0' | ⟨n, hn, hn'⟩
    · rw [topSign_zero h0, topSign_zero h0', max_self,
        topSign_zero fun m ↦ by rw [h m (h0 m).ge (h0' m).ge, h0, h0', max_self]]
    · obtain ⟨h3, h4⟩ := key hn hn' h2 (h0 n).ge (fun i _ ↦ h0 i) h'
      rw [h3, h4, topSign_zero h0]
      rfl
  · rcases eq_zero_or_exists_top hψ with h0' | ⟨n, hn, hn'⟩
    · obtain ⟨h3, h4⟩ := key hm hm' h1 (h0' m).ge (fun i _ ↦ h0' i) h
      rw [h3, h4, topSign_zero h0']
      rfl
    · rcases lt_trichotomy m n with hmn | rfl | hmn
      · obtain ⟨h3, h4⟩ := key hn hn' h2 (hm' n hmn).ge (fun i hi ↦ hm' i (hmn.trans hi)) h'
        rw [h3, h4]
        exact (max_eq_right (SignType.le_one _)).symm
      · obtain ⟨h3, h4⟩ := key hm hm' h1 (by rwa [topSign_eq hn hn'] at h2) hn' h
        rw [h3, h4]
        exact (max_eq_left (SignType.le_one _)).symm
      · obtain ⟨h3, h4⟩ := key hm hm' h1 (hn' m hmn).ge (fun i hi ↦ hn' i (hmn.trans hi)) h
        rw [h3, h4]
        exact (max_eq_left (SignType.le_one _)).symm

/- The two sign rules of the recursion: the sign of an integer comes first. -/
private lemma levelSign_add {x y : ℤ} {a b c : SignType} (hx : 0 ≤ if x = 0 then a else .sign x)
    (hy : 0 ≤ if y = 0 then b else .sign y)
    (h : x = 0 → y = 0 → 0 ≤ a → 0 ≤ b → c = max a b) :
    (if y + x = 0 then c else .sign (y + x)) =
      max (if x = 0 then a else .sign x) (if y = 0 then b else .sign y) := by
  have pos : ∀ z : ℤ, z ≠ 0 → 0 ≤ SignType.sign z → 0 < z := fun z hz h ↦
    lt_of_le_of_ne (sign_nonneg_iff.mp h) hz.symm
  have le_one : ∀ s : SignType, s ≤ 1 := SignType.le_one
  by_cases hx0 : x = 0
  · by_cases hy0 : y = 0
    · simp only [hx0, hy0, add_zero, ite_true] at hx hy ⊢
      exact h hx0 hy0 hx hy
    · simp only [hx0, hy0, add_zero, ite_true, ite_false] at hy ⊢
      rw [sign_pos (pos y hy0 hy), max_eq_right (le_one _)]
  · simp only [hx0, ite_false] at hx
    have hx' := pos x hx0 hx
    by_cases hy0 : y = 0
    · simp only [hy0, hx0, zero_add, ite_true, ite_false]
      rw [sign_pos hx', max_eq_left (le_one _)]
    · simp only [hy0, ite_false] at hy
      have hy' := pos y hy0 hy
      simp only [hx0, hy0, show y + x ≠ 0 by omega, ite_false]
      rw [sign_pos hx', sign_pos hy', sign_pos (by omega), max_self]

end Top

/-! ### The walk of a word through the conjugates of a subgroup -/

section Walk

variable {α : Type*}

/- The inverse letter. -/
private def letterInv (l : α × Bool) : α × Bool := (l.1, !l.2)

@[simp] private lemma letterInv_letterInv (l : α × Bool) : letterInv (letterInv l) = l := by
  simp [letterInv]

private lemma letterInv_ne (l : α × Bool) : letterInv l ≠ l := fun h ↦ by
  simpa [letterInv] using congrArg Prod.snd h

/- The group element of a letter. -/
private abbrev ofLetter (l : α × Bool) : FreeGroup α := mk [l]

private lemma ofLetter_letterInv (l : α × Bool) : ofLetter (letterInv l) = (ofLetter l)⁻¹ := by
  simp [letterInv, FreeGroup.inv_mk, FreeGroup.invRev]

private lemma mk_cons (l : α × Bool) (L : List (α × Bool)) : mk (l :: L) = ofLetter l * mk L := by
  simp [FreeGroup.mul_mk]

private lemma mk_nil : (mk [] : FreeGroup α) = 1 := rfl

private lemma invRev_cons (l : α × Bool) (L : List (α × Bool)) :
    FreeGroup.invRev (l :: L) = FreeGroup.invRev L ++ [letterInv l] :=
  FreeGroup.invRev_cons

/- Induction on the letters of a word, starting from its right end. -/
private lemma letter_induction {p : FreeGroup α → Prop} (one : p 1)
    (cons : ∀ l g, p g → p (ofLetter l * g)) (g : FreeGroup α) : p g := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep g
  change p (mk L)
  induction L with
  | nil => exact one
  | cons l L ih => rw [mk_cons]; exact cons l _ ih

/- The record with the single word `g` at level `0`. -/
private def single (g : FreeGroup α) (i : ℤ) : FreeGroup α := if i = 0 then g else 1

@[simp] private lemma single_zero (g : FreeGroup α) : single g 0 = g := by simp [single]

private lemma single_ne (g : FreeGroup α) {i : ℤ} (h : i ≠ 0) : single g i = 1 := by
  simp [single, h]

/- The letters `b` and `b⁻¹`, which cross the edge between the heights `U` and `b U b⁻¹`. -/
private def Marked (b l : α × Bool) : Prop := l = b ∨ l = letterInv b

private lemma marked_letterInv {b l : α × Bool} : Marked b (letterInv l) ↔ Marked b l := by
  unfold Marked
  constructor
  · rintro (h | h)
    · exact .inr (by rw [← h, letterInv_letterInv])
    · exact .inl (by simpa using congrArg letterInv h)
  · rintro (rfl | rfl)
    · exact .inr rfl
    · exact .inl (letterInv_letterInv _)

variable [DecidableEq α] (U : Subgroup (FreeGroup α)) (b : α × Bool)

/- The height at which a marked letter crosses. -/
private noncomputable def crossHeight (l : α × Bool) : Subgroup (FreeGroup α) :=
  if l = b then U else MulAut.conj (ofLetter b) • U

private lemma crossHeight_self : crossHeight U b b = U := by simp [crossHeight]

variable {b} in
private lemma smul_crossHeight {l : α × Bool} (h : Marked b l) :
    MulAut.conj (ofLetter l) • crossHeight U b l = crossHeight U b (letterInv l) := by
  rcases h with rfl | rfl
  · simp [crossHeight, letterInv_ne]
  · rw [letterInv_letterInv]
    simp only [crossHeight, letterInv_ne, ite_false, ite_true, ofLetter_letterInv, map_inv,
      inv_smul_smul]

variable {b} in
private lemma smul_eq_crossHeight_iff {l : α × Bool} (h : Marked b l)
    {K : Subgroup (FreeGroup α)} :
    MulAut.conj (ofLetter l) • K = crossHeight U b (letterInv l) ↔ K = crossHeight U b l := by
  rw [← smul_crossHeight U h, smul_left_cancel_iff]

/- The state of the walk: height, level, and the word recorded at each level. -/
private abbrev State (α : Type*) := Subgroup (FreeGroup α) × ℤ × (ℤ → FreeGroup α)

open Classical in
/- One step of the walk. -/
private noncomputable def step (l : α × Bool) (s : State α) : State α :=
  if Marked b l ∧ s.1 = crossHeight U b l then
    (MulAut.conj (ofLetter l) • s.1, s.2.1 + (if l = b then 1 else -1), s.2.2)
  else (MulAut.conj (ofLetter l) • s.1, s.2.1,
    Function.update s.2.2 s.2.1 (ofLetter l * s.2.2 s.2.1))

private lemma step_letterInv_step (l : α × Bool) (s : State α) :
    step U b (letterInv l) (step U b l s) = s := by
  obtain ⟨K, m, φ⟩ := s
  by_cases h : Marked b l ∧ K = crossHeight U b l
  · obtain ⟨h, rfl⟩ := h
    have h1 : step U b l (crossHeight U b l, m, φ) =
        (crossHeight U b (letterInv l), m + (if l = b then 1 else -1), φ) := by
      rw [step, ite_eq_left ⟨h, rfl⟩, smul_crossHeight U h]
    have h2 : step U b (letterInv l) (crossHeight U b (letterInv l),
        m + (if l = b then 1 else -1), φ) = (crossHeight U b l,
          m + (if l = b then 1 else -1) + (if letterInv l = b then 1 else -1), φ) := by
      rw [step, ite_eq_left ⟨marked_letterInv.mpr h, rfl⟩,
        smul_crossHeight U (marked_letterInv.mpr h), letterInv_letterInv]
    have h3 : m + (if l = b then 1 else -1) + (if letterInv l = b then 1 else -1) = m := by
      rcases h with rfl | rfl <;> simp [letterInv_ne]
    rw [h1, h2, h3]
  · have h' : ¬ (Marked b (letterInv l) ∧
        MulAut.conj (ofLetter l) • K = crossHeight U b (letterInv l)) := fun h' ↦
      have h1 := marked_letterInv.mp h'.1
      h ⟨h1, (smul_eq_crossHeight_iff U h1).mp h'.2⟩
    rw [step, step, ite_eq_right h, ite_eq_right h']
    simp only [ofLetter_letterInv, map_inv, inv_smul_smul, Function.update_self,
      inv_mul_cancel_left, Function.update_idem, Function.update_eq_self]

/- The walk as an action of the free group on the states. -/
private noncomputable def walk : FreeGroup α →* Equiv.Perm (State α) :=
  FreeGroup.lift fun a ↦
    { toFun := step U b (a, true)
      invFun := step U b (a, false)
      left_inv := step_letterInv_step U b (a, true)
      right_inv := step_letterInv_step U b (a, false) }

private lemma walk_ofLetter (l : α × Bool) (s : State α) :
    walk U b (ofLetter l) s = step U b l s := by
  obtain ⟨a, _ | _⟩ := l
  · rw [show ofLetter (a, false) = (of a)⁻¹ from ofLetter_letterInv (a, true), map_inv, walk,
      FreeGroup.lift_apply_of]
    rfl
  · rw [show ofLetter (a, true) = of a from rfl, walk, FreeGroup.lift_apply_of]
    rfl

/- The change of level when the word of `g` is read from height `K`. -/
private noncomputable def level (K : Subgroup (FreeGroup α)) (g : FreeGroup α) : ℤ :=
  (walk U b g (K, 0, 1)).2.1

/- The words recorded when the word of `g` is read from height `K` and level `0`. -/
private noncomputable def record (K : Subgroup (FreeGroup α)) (g : FreeGroup α) :
    ℤ → FreeGroup α :=
  (walk U b g (K, 0, 1)).2.2

private lemma walk_eq (g : FreeGroup α) (K : Subgroup (FreeGroup α)) (m : ℤ)
    (φ : ℤ → FreeGroup α) :
    walk U b g (K, m, φ) =
      (MulAut.conj g • K, m + level U b K g, fun i ↦ record U b K g (i - m) * φ i) := by
  induction g using letter_induction generalizing K m φ with
  | one => simp [level, record]
  | cons l g ih =>
    have e (m φ) : walk U b (ofLetter l * g) (K, m, φ) = step U b l (walk U b g (K, m, φ)) := by
      rw [map_mul, Equiv.Perm.mul_apply, walk_ofLetter]
    rw [level, record, e m φ, e 0 1, ih K m φ, ih K 0 1]
    by_cases h : Marked b l ∧ MulAut.conj g • K = crossHeight U b l
    · rw [step, step, ite_eq_left h, ite_eq_left h]
      simp [mul_smul, add_assoc]
    · rw [step, step, ite_eq_right h, ite_eq_right h]
      simp only [map_mul, mul_smul, Prod.mk.injEq, true_and, zero_add, sub_zero, Pi.one_apply,
        mul_one]
      funext i
      by_cases hi : i = m + level U b K g
      · subst hi
        simp [mul_assoc]
      · have hi' : i - m ≠ level U b K g := fun h ↦ hi (by omega)
        simp [Function.update_of_ne hi, Function.update_of_ne hi']

private lemma walk_zero (g : FreeGroup α) (K : Subgroup (FreeGroup α)) :
    walk U b g (K, 0, 1) = (MulAut.conj g • K, level U b K g, record U b K g) := by
  rw [walk_eq]; simp

@[simp] private lemma level_one (K : Subgroup (FreeGroup α)) : level U b K 1 = 0 := by
  simp [level]

@[simp] private lemma record_one (K : Subgroup (FreeGroup α)) : record U b K 1 = 1 := by
  simp [record]

private lemma level_mul (K : Subgroup (FreeGroup α)) (g h : FreeGroup α) :
    level U b K (g * h) = level U b K h + level U b (MulAut.conj h • K) g := by
  rw [level, map_mul, Equiv.Perm.mul_apply, walk_zero, walk_eq]

private lemma record_mul (K : Subgroup (FreeGroup α)) (g h : FreeGroup α) (i : ℤ) :
    record U b K (g * h) i =
      record U b (MulAut.conj h • K) g (i - level U b K h) * record U b K h i := by
  rw [record, map_mul, Equiv.Perm.mul_apply, walk_zero, walk_eq]

private lemma level_add_level_inv (K : Subgroup (FreeGroup α)) (g : FreeGroup α) :
    level U b K g + level U b (MulAut.conj g • K) g⁻¹ = 0 := by
  rw [← level_mul, inv_mul_cancel, level_one]

private lemma record_inv (K : Subgroup (FreeGroup α)) (g : FreeGroup α) (i : ℤ) :
    record U b (MulAut.conj g • K) g⁻¹ (i - level U b K g) = (record U b K g i)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← record_mul, inv_mul_cancel, record_one]
  rfl

variable {b} in
private lemma level_ofLetter {K : Subgroup (FreeGroup α)} {l : α × Bool}
    (h : ¬ (Marked b l ∧ K = crossHeight U b l)) : level U b K (ofLetter l) = 0 := by
  rw [level, walk_ofLetter, step, ite_eq_right h]

variable {b} in
private lemma record_ofLetter {K : Subgroup (FreeGroup α)} {l : α × Bool}
    (h : ¬ (Marked b l ∧ K = crossHeight U b l)) :
    record U b K (ofLetter l) = single (ofLetter l) := by
  rw [record, walk_ofLetter, step, ite_eq_right h]
  funext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [single_ne _ hi, Function.update_of_ne hi]

variable {b} in
private lemma record_ofLetter_of_cross {K : Subgroup (FreeGroup α)} {l : α × Bool}
    (h : Marked b l ∧ K = crossHeight U b l) : record U b K (ofLetter l) = 1 := by
  rw [record, walk_ofLetter, step, ite_eq_left h]

/- On the walk from height `K` every marked letter is read at least at its crossing height. -/
private def Bounded (K : Subgroup (FreeGroup α)) : List (α × Bool) → Prop
  | [] => True
  | l :: L => Bounded K L ∧ (Marked b l → crossHeight U b l ≤ MulAut.conj (mk L) • K)

/- The walk from height `K` crosses the marked edge. -/
private def Crosses (K : Subgroup (FreeGroup α)) : List (α × Bool) → Prop
  | [] => False
  | l :: L => Crosses K L ∨ (Marked b l ∧ MulAut.conj (mk L) • K = crossHeight U b l)

variable {U b}

private lemma bounded_append {K : Subgroup (FreeGroup α)} {L₁ L₂ : List (α × Bool)} :
    Bounded U b K (L₁ ++ L₂) ↔ Bounded U b K L₂ ∧ Bounded U b (MulAut.conj (mk L₂) • K) L₁ := by
  induction L₁ with
  | nil => simp [Bounded]
  | cons l L₁ ih =>
    simp only [List.cons_append, Bounded, ih, ← FreeGroup.mul_mk, map_mul, mul_smul, and_assoc]

private lemma Bounded.red {K : Subgroup (FreeGroup α)} {L L' : List (α × Bool)}
    (hL : Bounded U b K L) (h : Red L L') : Bounded U b K L' := by
  induction h with
  | refl => exact hL
  | tail _ h ih =>
    obtain @⟨L₁, L₂, x, c⟩ := h
    rw [bounded_append] at ih ⊢
    obtain ⟨⟨⟨h1, _⟩, _⟩, h2⟩ := ih
    rw [show mk ((x, c) :: (x, !c) :: L₂) = mk L₂ from Quot.sound Red.Step.cons_not] at h2
    exact ⟨h1, h2⟩

private lemma Bounded.mono {K K' : Subgroup (FreeGroup α)} {L : List (α × Bool)}
    (hL : Bounded U b K L) (h : K ≤ K') : Bounded U b K' L := by
  induction L with
  | nil => trivial
  | cons l L ih =>
    exact ⟨ih hL.1, fun hl ↦ (hL.2 hl).trans (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h)⟩

private lemma Bounded.not_crosses {K K' : Subgroup (FreeGroup α)} {L : List (α × Bool)}
    (hL : Bounded U b K L) (h : K < K') : ¬ Crosses U b K' L := by
  induction L with
  | nil => exact id
  | cons l L ih =>
    rintro (h' | ⟨hl, h'⟩)
    · exact ih hL.1 h'
    · have := hL.2 hl
      rw [← h'] at this
      exact h.not_ge (Subgroup.pointwise_smul_le_pointwise_smul_iff.mp this)

private lemma Bounded.invRev {K : Subgroup (FreeGroup α)} {L : List (α × Bool)}
    (h : Bounded U b K L) : Bounded U b (MulAut.conj (mk L) • K) (FreeGroup.invRev L) := by
  induction L with
  | nil => trivial
  | cons l L ih =>
    have e : MulAut.conj (ofLetter (letterInv l)) • MulAut.conj (mk (l :: L)) • K =
        MulAut.conj (mk L) • K := by
      rw [mk_cons, map_mul, mul_smul, ofLetter_letterInv, map_inv, inv_smul_smul]
    rw [invRev_cons, bounded_append, e]
    refine ⟨⟨trivial, fun hl ↦ ?_⟩, ih h.1⟩
    have hl := marked_letterInv.mp hl
    rw [mk_nil, map_one, one_smul, ← smul_crossHeight U hl, mk_cons, map_mul, mul_smul]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (h.2 hl)

/- Without crossings everything is recorded at level `0`. -/
private lemma level_record_of_not_crosses {K : Subgroup (FreeGroup α)} {L : List (α × Bool)}
    (h : ¬ Crosses U b K L) : level U b K (mk L) = 0 ∧ record U b K (mk L) = single (mk L) := by
  induction L with
  | nil =>
    refine ⟨by rw [mk_nil, level_one], ?_⟩
    funext i
    simp [mk_nil, single]
  | cons l L ih =>
    simp only [Crosses, not_or] at h
    obtain ⟨h1, h2⟩ := ih h.1
    rw [mk_cons]
    refine ⟨by rw [level_mul, h1, level_ofLetter U h.2, add_zero], ?_⟩
    funext i
    rw [record_mul, h1, record_ofLetter U h.2, h2]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [single_ne _ hi]

/- The recorded words are not longer than the word itself, and shorter if there is a crossing. -/
private lemma norm_record_mk (K : Subgroup (FreeGroup α)) (L : List (α × Bool)) (i : ℤ) :
    norm (record U b K (mk L) i) ≤ L.length ∧
      (Crosses U b K L → norm (record U b K (mk L) i) < L.length) := by
  induction L with
  | nil => simp [mk_nil, Crosses]
  | cons l L ih =>
    rw [mk_cons, record_mul, List.length_cons]
    by_cases h : Marked b l ∧ MulAut.conj (mk L) • K = crossHeight U b l
    · rw [record_ofLetter_of_cross U h, Pi.one_apply, one_mul]
      exact ⟨by omega, fun _ ↦ by omega⟩
    · rw [record_ofLetter U h]
      have h1 : norm (single (ofLetter l) (i - level U b K (mk L))) ≤ 1 := by
        by_cases hi : i - level U b K (mk L) = 0
        · rw [hi, single_zero]
          exact norm_mk_le
        · simp [single_ne _ hi]
      have h2 := norm_mul_le (single (ofLetter l) (i - level U b K (mk L)))
        (record U b K (mk L) i)
      refine ⟨by omega, ?_⟩
      rintro (h' | h')
      · have := ih.2 h'
        omega
      · exact absurd h' h

private lemma norm_record_le (K : Subgroup (FreeGroup α)) (g : FreeGroup α) (i : ℤ) :
    norm (record U b K g i) ≤ norm g := by
  have h := (norm_record_mk (U := U) (b := b) K g.toWord i).1
  rwa [FreeGroup.mk_toWord] at h

private lemma norm_record_lt {K : Subgroup (FreeGroup α)} {g : FreeGroup α}
    (h : Crosses U b K g.toWord) (i : ℤ) : norm (record U b K g i) < norm g := by
  have h := (norm_record_mk K g.toWord i).2 h
  rwa [FreeGroup.mk_toWord] at h

private lemma finite_record (K : Subgroup (FreeGroup α)) (g : FreeGroup α) :
    {i | record U b K g i ≠ 1}.Finite := by
  induction g using letter_induction with
  | one => simp
  | cons l g ih =>
    refine (ih.union (Set.finite_singleton (level U b K g))).subset fun i hi ↦ ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_not] at hc
    refine hi ?_
    rw [record_mul, hc.1, mul_one]
    by_cases h : Marked b l ∧ MulAut.conj g • K = crossHeight U b l
    · rw [record_ofLetter_of_cross U h]; rfl
    · exact record_ofLetter U h ▸ single_ne _ fun h ↦ hc.2 (by omega)

end Walk

/-! ### The new sign -/

section Sign

variable {α : Type*} {P : FreeGroup α → Prop} {U : Subgroup (FreeGroup α)} {b : α × Bool}

/- `K` is a conjugate of `U`. -/
private def IsConjugate (U K : Subgroup (FreeGroup α)) : Prop :=
  ∃ f : FreeGroup α, K = MulAut.conj f • U

private lemma isConjugate_self : IsConjugate U U := ⟨1, by simp⟩

private lemma IsConjugate.smul {K : Subgroup (FreeGroup α)} (h : IsConjugate U K)
    (g : FreeGroup α) : IsConjugate U (MulAut.conj g • K) := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨g * f, by rw [map_mul, mul_smul]⟩

private lemma IsConjugate.isConvex {K : Subgroup (FreeGroup α)} (h : IsConjugate U K)
    (hP : IsPositiveCone P) (hU : IsConvex P U) : IsConvex P K := by
  obtain ⟨f, rfl⟩ := h
  exact hU.smul hP f

/- The conjugates of a convex subgroup form a chain. -/
private lemma IsConjugate.total {K L : Subgroup (FreeGroup α)} (hK : IsConjugate U K)
    (hL : IsConjugate U L) (hP : IsPositiveCone P) (hU : IsConvex P U) : K ≤ L ∨ L ≤ K :=
  (hK.isConvex hP hU).total hP (hL.isConvex hP hU)

private lemma mem_conj_smul {K : Subgroup (FreeGroup α)} {g x : FreeGroup α} :
    x ∈ MulAut.conj g • K ↔ g⁻¹ * x * g ∈ K := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]

private lemma conj_mem_conj_smul {K : Subgroup (FreeGroup α)} {g x : FreeGroup α} :
    g * x * g⁻¹ ∈ MulAut.conj g • K ↔ x ∈ K := by
  simp [mem_conj_smul, mul_assoc]

/- No marked letter occurs in the word. -/
private def Unmarked (b : α × Bool) (L : List (α × Bool)) : Prop := ∀ l ∈ L, ¬ Marked b l

variable [DecidableEq α]

private lemma isConjugate_crossHeight (l : α × Bool) : IsConjugate U (crossHeight U b l) := by
  unfold crossHeight
  split_ifs
  · exact isConjugate_self
  · exact ⟨_, rfl⟩

private lemma Unmarked.bounded {L : List (α × Bool)} (h : Unmarked b L)
    (K : Subgroup (FreeGroup α)) : Bounded U b K L := by
  induction L with
  | nil => trivial
  | cons l L ih =>
    exact ⟨ih fun l' hl' ↦ h l' (List.mem_cons_of_mem _ hl'),
      fun hl ↦ absurd hl (h l List.mem_cons_self)⟩

private lemma Unmarked.not_crosses {L : List (α × Bool)} (h : Unmarked b L)
    (K : Subgroup (FreeGroup α)) : ¬ Crosses U b K L := by
  induction L with
  | nil => exact id
  | cons l L ih =>
    rintro (h' | ⟨h', _⟩)
    · exact ih (fun l' hl' ↦ h l' (List.mem_cons_of_mem _ hl')) h'
    · exact h l List.mem_cons_self h'

private lemma Unmarked.mul {u v : FreeGroup α} (hu : Unmarked b u.toWord)
    (hv : Unmarked b v.toWord) : Unmarked b (u * v).toWord := fun l hl ↦
  (List.mem_append.mp ((FreeGroup.toWord_mul_sublist u v).subset hl)).elim (hu l) (hv l)

private lemma Unmarked.inv {g : FreeGroup α} (h : Unmarked b g.toWord) :
    Unmarked b g⁻¹.toWord := by
  intro l hl
  rw [FreeGroup.toWord_inv, FreeGroup.invRev, List.mem_reverse, List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  exact fun h' ↦ h l' hl' (marked_letterInv.mp h')

/- If a marked letter occurs, the largest height from which it crosses bounds the word. -/
private lemma exists_bounded_crosses (hP : IsPositiveCone P) (hU : IsConvex P U)
    (b : α × Bool) (L : List (α × Bool)) :
    (∃ K, IsConjugate U K ∧ Bounded U b K L ∧ Crosses U b K L) ∨ Unmarked b L := by
  induction L with
  | nil => exact .inr (by simp [Unmarked])
  | cons l L ih =>
    by_cases hs : Marked b l
    · left
      have h2 : IsConjugate U (MulAut.conj (mk L)⁻¹ • crossHeight U b l) :=
        (isConjugate_crossHeight l).smul _
      have h3 : MulAut.conj (mk L) • MulAut.conj (mk L)⁻¹ • crossHeight U b l =
          crossHeight U b l := by rw [map_inv, smul_inv_smul]
      rcases ih with ⟨K, h1, hb, hc⟩ | hno
      · rcases h1.total h2 hP hU with h | h
        · exact ⟨_, h2, ⟨hb.mono h, fun _ ↦ h3.ge⟩, .inr ⟨hs, h3⟩⟩
        · refine ⟨K, h1, ⟨hb, fun _ ↦ ?_⟩, .inl hc⟩
          rw [← h3]
          exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h
      · exact ⟨_, h2, ⟨hno.bounded _, fun _ ↦ h3.ge⟩, .inr ⟨hs, h3⟩⟩
    · rcases ih with ⟨K, h1, hb, hc⟩ | hno
      · exact .inl ⟨K, h1, ⟨hb, fun h ↦ absurd h hs⟩, .inl hc⟩
      · exact .inr (List.forall_mem_cons.mpr ⟨hs, hno⟩)

open Classical in
/- The new sign, by recursion on the length of the word. The conditions determine `K`. -/
private noncomputable def newSign (P : FreeGroup α → Prop) (U : Subgroup (FreeGroup α))
    (b : α × Bool) (g : FreeGroup α) : SignType :=
  if h : ∃ K, IsConjugate U K ∧ Bounded U b K g.toWord ∧ Crosses U b K g.toWord then
    if g ∈ h.choose then
      if level U b h.choose g = 0 then topSign fun m ↦ newSign P U b (record U b h.choose g m)
      else .sign (level U b h.choose g)
    else orderSign P g
  else orderSign P g
termination_by norm g
decreasing_by exact norm_record_lt h.choose_spec.2.2 m

private lemma newSign_of_unmarked {g : FreeGroup α} (h : Unmarked b g.toWord) :
    newSign P U b g = orderSign P g := by
  rw [newSign, dite_eq_right]
  rintro ⟨K, _, _, h'⟩
  exact h.not_crosses K h'

@[simp] private lemma newSign_one : newSign P U b 1 = 0 := by
  rw [newSign_of_unmarked (by simp [Unmarked]), orderSign_one]

/- A height from which the walk crosses lies below every height that bounds the word. -/
private lemma Bounded.le_of_crosses {K K' : Subgroup (FreeGroup α)} {L : List (α × Bool)}
    (hb : Bounded U b K' L) (hc : Crosses U b K L) (hP : IsPositiveCone P) (hU : IsConvex P U)
    (hK : IsConjugate U K) (hK' : IsConjugate U K') : K ≤ K' :=
  (hK.total hK' hP hU).elim id fun h ↦
    h.eq_or_lt.elim (fun h ↦ h.ge) fun h ↦ absurd hc (hb.not_crosses h)

/- Outside a height that bounds its word an element keeps its sign. -/
private lemma newSign_of_notMem (hP : IsPositiveCone P) (hU : IsConvex P U)
    {K : Subgroup (FreeGroup α)} {g : FreeGroup α} (hK : IsConjugate U K)
    (hb : Bounded U b K g.toWord) (hg : g ∉ K) : newSign P U b g = orderSign P g := by
  rw [newSign]
  split_ifs with h h1
  · exact absurd (hb.le_of_crosses h.choose_spec.2.2 hP hU h.choose_spec.1 hK h1) hg
  · exact absurd (hb.le_of_crosses h.choose_spec.2.2 hP hU h.choose_spec.1 hK h1) hg
  · rfl
  · rfl

/- The rule of the recursion holds at every height that bounds the word. -/
private lemma newSign_of_mem (hP : IsPositiveCone P) (hU : IsConvex P U)
    {K : Subgroup (FreeGroup α)} {g : FreeGroup α} (hK : IsConjugate U K)
    (hb : Bounded U b K g.toWord) (hg : g ∈ K) :
    newSign P U b g = if level U b K g = 0 then topSign fun m ↦ newSign P U b (record U b K g m)
      else .sign (level U b K g) := by
  by_cases hc : Crosses U b K g.toWord
  · have h : ∃ K, IsConjugate U K ∧ Bounded U b K g.toWord ∧ Crosses U b K g.toWord :=
      ⟨K, hK, hb, hc⟩
    have e : h.choose = K :=
      le_antisymm (hb.le_of_crosses h.choose_spec.2.2 hP hU h.choose_spec.1 hK)
        (h.choose_spec.2.1.le_of_crosses hc hP hU hK h.choose_spec.1)
    conv_lhs => rw [newSign, dite_eq_left h]
    rw [e, ite_eq_left hg]
  · obtain ⟨h1, h2⟩ := level_record_of_not_crosses hc
    rw [FreeGroup.mk_toWord] at h1 h2
    rw [ite_eq_left h1, h2, ← topSign_single (newSign P U b g)]
    congr 1
    funext m
    by_cases hm : m = 0
    · simp [hm]
    · simp [single_ne _ hm, hm]

private lemma Bounded.mul {K : Subgroup (FreeGroup α)} {u v : FreeGroup α}
    (hu : Bounded U b (MulAut.conj v • K) u.toWord) (hv : Bounded U b K v.toWord) :
    Bounded U b K (u * v).toWord := by
  rw [FreeGroup.toWord_mul]
  refine Bounded.red ?_ FreeGroup.reduce.red
  rw [bounded_append, FreeGroup.mk_toWord]
  exact ⟨hv, hu⟩

private lemma Bounded.inv {K : Subgroup (FreeGroup α)} {g : FreeGroup α}
    (h : Bounded U b K g.toWord) : Bounded U b (MulAut.conj g • K) g⁻¹.toWord := by
  simpa [FreeGroup.toWord_inv, FreeGroup.mk_toWord] using h.invRev

private lemma finite_newSign_record (K : Subgroup (FreeGroup α)) (g : FreeGroup α) :
    {m | newSign P U b (record U b K g m) ≠ 0}.Finite :=
  (finite_record K g).subset fun m hm h ↦ hm (by rw [h, newSign_one])

/- For two elements of nonnegative new sign, the sign of the product is the larger sign. -/
private theorem newSign_mul (hP : IsPositiveCone P) (hU : IsConvex P U) (N : ℕ) :
    ∀ u v : FreeGroup α, norm u + norm v ≤ N → 0 ≤ newSign P U b u → 0 ≤ newSign P U b v →
      newSign P U b (u * v) = max (newSign P U b u) (newSign P U b v) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro u v hN hu hv
  have le_one : ∀ s : SignType, s ≤ 1 := SignType.le_one
  -- a height that bounds both words and from which one of them crosses
  have key : (∃ K, IsConjugate U K ∧ Bounded U b K u.toWord ∧ Bounded U b K v.toWord ∧
      (Crosses U b K u.toWord ∨ Crosses U b K v.toWord)) ∨
        (Unmarked b u.toWord ∧ Unmarked b v.toWord) := by
    rcases exists_bounded_crosses hP hU b u.toWord with ⟨K₁, h1, hb1, hc1⟩ | h1
    · rcases exists_bounded_crosses hP hU b v.toWord with ⟨K₂, h2, hb2, hc2⟩ | h2
      · rcases h1.total h2 hP hU with h | h
        · exact .inl ⟨K₂, h2, hb1.mono h, hb2, .inr hc2⟩
        · exact .inl ⟨K₁, h1, hb1, hb2.mono h, .inl hc1⟩
      · exact .inl ⟨K₁, h1, hb1, h2.bounded _, .inl hc1⟩
    · rcases exists_bounded_crosses hP hU b v.toWord with ⟨K₂, h2, hb2, hc2⟩ | h2
      · exact .inl ⟨K₂, h2, h1.bounded _, hb2, .inr hc2⟩
      · exact .inr ⟨h1, h2⟩
  rcases key with ⟨K, hK, hbu, hbv, hc⟩ | ⟨h1, h2⟩
  swap
  · rw [newSign_of_unmarked h1] at hu ⊢
    rw [newSign_of_unmarked h2] at hv ⊢
    rw [newSign_of_unmarked (h1.mul h2), orderSign_mul hP hu hv]
  have hKc := hK.isConvex hP hU
  by_cases hvK : v ∈ K
  · have e : MulAut.conj v • K = K := Subgroup.conj_smul_eq_self_of_mem hvK
    have hb : Bounded U b K (u * v).toWord := Bounded.mul (by rwa [e]) hbv
    by_cases huK : u ∈ K
    · -- both factors lie in `K`: compare levels and recorded words
      rw [newSign_of_mem hP hU hK hbu huK] at hu ⊢
      rw [newSign_of_mem hP hU hK hbv hvK] at hv ⊢
      rw [newSign_of_mem hP hU hK hb (K.mul_mem huK hvK), level_mul, e]
      refine levelSign_add hu hv fun _ h0 h1 h2 ↦
        topSign_max (finite_newSign_record K u) (finite_newSign_record K v) (fun m h1 h2 ↦ ?_) h1 h2
      rw [record_mul, e, h0, sub_zero]
      refine ih (norm (record U b K u m) + norm (record U b K v m)) ?_ _ _ le_rfl h1 h2
      have h3 := norm_record_le (U := U) (b := b) K u m
      have h4 := norm_record_le (U := U) (b := b) K v m
      rcases hc with hc | hc
      · have := norm_record_lt hc m
        omega
      · have := norm_record_lt hc m
        omega
    · -- only `v` lies in `K`
      have huv : u * v ∉ K := fun h ↦ huK ((K.mul_mem_cancel_right hvK).mp h)
      rw [newSign_of_notMem hP hU hK hbu huK] at hu ⊢
      have hu' := pos_of_notMem hP huK hu
      rw [newSign_of_notMem hP hU hK hb huv, orderSign_of_pos hP hu',
        orderSign_of_pos hP (hKc.pos_mul_of_mem_right hP huK hvK hu'), max_eq_left (le_one _)]
  · -- `v` lies outside `K`, and outside a height that bounds the product
    obtain ⟨K', hK', hle1, hle2, hvK'⟩ : ∃ K', IsConjugate U K' ∧ K ≤ K' ∧
        MulAut.conj v⁻¹ • K ≤ K' ∧ v ∉ K' := by
      rcases hK.total (hK.smul v⁻¹) hP hU with h | h
      · exact ⟨_, hK.smul v⁻¹, h, le_rfl, by rw [mem_conj_smul]; simpa using hvK⟩
      · exact ⟨_, hK, le_rfl, h, hvK⟩
    have hb : Bounded U b K' (u * v).toWord := by
      refine Bounded.mul (hbu.mono ?_) (hbv.mono hle1)
      have := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj v).mpr hle2
      rwa [map_inv, smul_inv_smul] at this
    rw [newSign_of_notMem hP hU hK hbv hvK] at hv ⊢
    have hv' := pos_of_notMem hP hvK hv
    rw [orderSign_of_pos hP hv', max_eq_right (le_one _)]
    by_cases huK : u ∈ K
    · have huv : u * v ∉ K' := fun h ↦ hvK' ((K'.mul_mem_cancel_left (hle1 huK)).mp h)
      rw [newSign_of_notMem hP hU hK' hb huv,
        orderSign_of_pos hP (hKc.pos_mul_of_mem_left hP huK hvK hv')]
    · rw [newSign_of_notMem hP hU hK hbu huK] at hu
      have hu' := pos_of_notMem hP huK hu
      have huv : u * v ∉ K' := fun h ↦ hvK' ((hK'.isConvex hP hU).right hu' hv' h)
      rw [newSign_of_notMem hP hU hK' hb huv, orderSign_of_pos hP (hP.mul hu' hv')]

/- The new sign is odd. -/
private theorem newSign_inv (hP : IsPositiveCone P) (hU : IsConvex P U) (N : ℕ) :
    ∀ g : FreeGroup α, norm g ≤ N → newSign P U b g⁻¹ = -newSign P U b g := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hN
  rcases exists_bounded_crosses hP hU b g.toWord with ⟨K, hK, hb, hc⟩ | h
  swap
  · rw [newSign_of_unmarked h, newSign_of_unmarked h.inv, orderSign_inv hP]
  by_cases hg : g ∈ K
  swap
  · rw [newSign_of_notMem hP hU hK hb hg, newSign_of_notMem hP hU (hK.smul g) hb.inv
      (by simpa [mem_conj_smul] using hg), orderSign_inv hP]
  have e : MulAut.conj g • K = K := Subgroup.conj_smul_eq_self_of_mem hg
  have hb' := hb.inv
  have h1 := level_add_level_inv U b K g
  rw [e] at hb' h1
  rw [newSign_of_mem hP hU hK hb hg, newSign_of_mem hP hU hK hb' (K.inv_mem hg)]
  by_cases h0 : level U b K g = 0
  · rw [ite_eq_left h0, ite_eq_left (by omega)]
    refine topSign_neg (finite_newSign_record K g) fun i ↦ ?_
    have h2 := record_inv U b K g i
    rw [e, h0, sub_zero] at h2
    rw [h2]
    exact ih _ ((norm_record_lt hc i).trans_le hN) _ le_rfl
  · rw [ite_eq_right h0, ite_eq_right (by omega), show level U b K g⁻¹ = -level U b K g by omega,
      Left.sign_neg]

private lemma toWord_ofLetter (l : α × Bool) : (ofLetter l).toWord = [l] := by
  rw [FreeGroup.toWord_mk, FreeGroup.reduce_singleton]

private lemma bounded_ofLetter {K : Subgroup (FreeGroup α)} {l : α × Bool}
    (h : Marked b l → crossHeight U b l ≤ K) : Bounded U b K (ofLetter l).toWord := by
  rw [toWord_ofLetter]
  refine ⟨trivial, fun hl ↦ ?_⟩
  rw [mk_nil, map_one, one_smul]
  exact h hl

private lemma unmarked_ofLetter {l : α × Bool} (h : ¬ Marked b l) :
    Unmarked b (ofLetter l).toWord := by
  simpa [toWord_ofLetter, Unmarked] using h

/- The new sign is invariant under conjugation by a letter. -/
private theorem newSign_conj_ofLetter (hP : IsPositiveCone P) (hU : IsConvex P U) (N : ℕ) :
    ∀ g : FreeGroup α, norm g ≤ N → ∀ l : α × Bool,
      newSign P U b (ofLetter l * g * (ofLetter l)⁻¹) = newSign P U b g := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hN l
  -- a height that bounds the words of `g` and, after conjugation, of its conjugate
  have key : (∃ K, IsConjugate U K ∧ Bounded U b K g.toWord ∧
      (Marked b l → crossHeight U b l ≤ K) ∧
      (Marked b l → crossHeight U b l ≤ MulAut.conj g • K) ∧
      (g ∈ K → Crosses U b K g.toWord ∨ (Marked b l ∧ K = crossHeight U b l))) ∨
      (¬ Marked b l ∧ Unmarked b g.toWord) := by
    by_cases hs : Marked b l
    · left
      have hW : IsConjugate U (crossHeight U b l) := isConjugate_crossHeight l
      obtain ⟨K₀, h0, h1, h2, h3⟩ : ∃ K₀, IsConjugate U K₀ ∧ crossHeight U b l ≤ K₀ ∧
          crossHeight U b l ≤ MulAut.conj g • K₀ ∧ (g ∈ K₀ → K₀ = crossHeight U b l) := by
        have e : MulAut.conj g • MulAut.conj g⁻¹ • crossHeight U b l = crossHeight U b l := by
          rw [map_inv, smul_inv_smul]
        rcases hW.total (hW.smul g⁻¹) hP hU with h | h
        · refine ⟨_, hW.smul g⁻¹, h, e.ge, fun hg ↦ ?_⟩
          have := Subgroup.conj_smul_eq_self_of_mem hg
          rw [e] at this
          exact this.symm
        · refine ⟨_, hW, le_rfl, ?_, fun _ ↦ rfl⟩
          have := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g).mpr h
          rwa [e] at this
      rcases exists_bounded_crosses hP hU b g.toWord with ⟨K, hK, hb, hc⟩ | h
      · rcases h0.total hK hP hU with h | h
        · exact ⟨K, hK, hb, fun _ ↦ h1.trans h, fun _ ↦ h2.trans
            (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h), fun _ ↦ .inl hc⟩
        · exact ⟨K₀, h0, hb.mono h, fun _ ↦ h1, fun _ ↦ h2, fun hg ↦ .inr ⟨hs, h3 hg⟩⟩
      · exact ⟨K₀, h0, h.bounded _, fun _ ↦ h1, fun _ ↦ h2, fun hg ↦ .inr ⟨hs, h3 hg⟩⟩
    · rcases exists_bounded_crosses hP hU b g.toWord with ⟨K, hK, hb, hc⟩ | h
      · exact .inl ⟨K, hK, hb, fun h ↦ absurd h hs, fun h ↦ absurd h hs, fun _ ↦ .inl hc⟩
      · exact .inr ⟨hs, h⟩
  rcases key with ⟨K, hK, hb, h1, h2, h3⟩ | ⟨h1, h2⟩
  swap
  · rw [newSign_of_unmarked h2, newSign_of_unmarked
      (((unmarked_ofLetter h1).mul h2).mul (unmarked_ofLetter h1).inv), orderSign_conj hP]
  have e0 : MulAut.conj (ofLetter l)⁻¹ • MulAut.conj (ofLetter l) • K = K := by
    rw [map_inv, inv_smul_smul]
  have hb' : Bounded U b (MulAut.conj (ofLetter l) • K)
      (ofLetter l * g * (ofLetter l)⁻¹).toWord := by
    refine Bounded.mul ?_ (bounded_ofLetter h1).inv
    rw [e0]
    exact (bounded_ofLetter h2).mul hb
  by_cases hg : g ∈ K
  swap
  · rw [newSign_of_notMem hP hU hK hb hg, newSign_of_notMem hP hU (hK.smul _) hb'
      (fun h ↦ hg (conj_mem_conj_smul.mp h)), orderSign_conj hP]
  have e : MulAut.conj g • K = K := Subgroup.conj_smul_eq_self_of_mem hg
  have h4 := level_add_level_inv U b K (ofLetter l)
  have hl : level U b (MulAut.conj (ofLetter l) • K) (ofLetter l * g * (ofLetter l)⁻¹) =
      level U b K g := by
    rw [level_mul, e0, level_mul, e]
    omega
  rw [newSign_of_mem hP hU hK hb hg,
    newSign_of_mem hP hU (hK.smul _) hb' (conj_mem_conj_smul.mpr hg), hl]
  by_cases h0 : level U b K g = 0
  swap
  · rw [ite_eq_right h0, ite_eq_right h0]
  rw [ite_eq_left h0, ite_eq_left h0]
  refine topSign_shift (finite_newSign_record K g) (level U b K (ofLetter l)) fun i ↦ ?_
  have hr : record U b (MulAut.conj (ofLetter l) • K) (ofLetter l * g * (ofLetter l)⁻¹)
      (i - level U b K (ofLetter l)) = record U b K (ofLetter l) i * record U b K g i *
        (record U b K (ofLetter l) i)⁻¹ := by
    rw [record_mul, e0, record_inv, record_mul, e]
    congr 3 <;> omega
  rw [hr]
  by_cases hx : Marked b l ∧ K = crossHeight U b l
  · simp [record_ofLetter_of_cross U hx]
  · rw [record_ofLetter U hx]
    by_cases hi : i = 0
    · subst hi
      rw [single_zero]
      exact ih _ ((norm_record_lt ((h3 hg).resolve_right hx) 0).trans_le hN) _ le_rfl l
    · simp [single_ne _ hi]

/- The new sign is invariant under conjugation. -/
private theorem newSign_conj (hP : IsPositiveCone P) (hU : IsConvex P U) (g h : FreeGroup α) :
    newSign P U b (h * g * h⁻¹) = newSign P U b g := by
  induction h using letter_induction with
  | one => simp
  | cons l h ih =>
    rw [← ih, ← newSign_conj_ofLetter hP hU _ (h * g * h⁻¹) le_rfl l]
    simp only [mul_inv_rev, mul_assoc]

/- A height from which the walk crosses is moved to `U` by a final segment of the word. -/
private lemma Crosses.exists_tail {K : Subgroup (FreeGroup α)} {L : List (α × Bool)}
    (h : Crosses U b K L) : ∃ L' ∈ L.tails, MulAut.conj (mk L') • K = U := by
  induction L with
  | nil => exact h.elim
  | cons l L ih =>
    rcases h with h | ⟨rfl | rfl, h⟩
    · obtain ⟨L', hL', h'⟩ := ih h
      exact ⟨L', List.mem_cons_of_mem _ hL', h'⟩
    · exact ⟨L, by cases L <;> simp [List.tails], by rw [h, crossHeight_self]⟩
    · refine ⟨letterInv b :: L, by simp [List.tails], ?_⟩
      rw [mk_cons, map_mul, mul_smul, h, smul_crossHeight U (.inr rfl), letterInv_letterInv,
        crossHeight_self]

/- A positive element keeps its sign if the conjugates by its final segments lie outside `U`. -/
private lemma newSign_eq_one (hP : IsPositiveCone P) (hU : IsConvex P U) {s : FreeGroup α}
    (hs : P s) (h : ∀ L ∈ s.toWord.tails, mk L * s * (mk L)⁻¹ ∉ U) : newSign P U b s = 1 := by
  rcases exists_bounded_crosses hP hU b s.toWord with ⟨K, hK, hb, hc⟩ | h'
  · rw [newSign_of_notMem hP hU hK hb, orderSign_of_pos hP hs]
    intro hsK
    obtain ⟨L, hL, hLK⟩ := hc.exists_tail
    refine h L hL ?_
    rw [← hLK]
    exact conj_mem_conj_smul.mpr hsK
  · rw [newSign_of_unmarked h', orderSign_of_pos hP hs]

end Sign

/-! ### A nontrivial element of new sign zero -/

section Null

variable {α : Type*} {P : FreeGroup α → Prop} {U : Subgroup (FreeGroup α)} {b : α × Bool}

private lemma smul_lt_smul {a : MulAut (FreeGroup α)} {K L : Subgroup (FreeGroup α)} :
    a • K < a • L ↔ K < L := by
  simp only [lt_iff_le_not_ge, Subgroup.pointwise_smul_le_pointwise_smul_iff]

/- The walk from height `K` stays strictly above `U`. -/
private def StaysAbove (U K : Subgroup (FreeGroup α)) : List (α × Bool) → Prop
  | [] => U < K
  | l :: L => StaysAbove U K L ∧ U < MulAut.conj (mk (l :: L)) • K

private lemma StaysAbove.last {K : Subgroup (FreeGroup α)} {L : List (α × Bool)}
    (h : StaysAbove U K L) : U < MulAut.conj (mk L) • K := by
  cases L with
  | nil => rwa [mk_nil, map_one, one_smul]
  | cons l L => exact h.2

private lemma StaysAbove.mono {K K' : Subgroup (FreeGroup α)} {L : List (α × Bool)}
    (h : StaysAbove U K L) (hle : K ≤ K') : StaysAbove U K' L := by
  induction L with
  | nil => exact lt_of_lt_of_le h hle
  | cons l L ih =>
    exact ⟨ih h.1, h.2.trans_le (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hle)⟩

private lemma StaysAbove.append {K : Subgroup (FreeGroup α)} {L₁ L₂ : List (α × Bool)}
    (h2 : StaysAbove U K L₂) (h1 : StaysAbove U (MulAut.conj (mk L₂) • K) L₁) :
    StaysAbove U K (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact h2
  | cons l L₁ ih =>
    refine ⟨ih h1.1, ?_⟩
    have := h1.2
    rwa [← mul_smul, ← map_mul, FreeGroup.mul_mk] at this

private lemma StaysAbove.invRev {K : Subgroup (FreeGroup α)} {L : List (α × Bool)}
    (h : StaysAbove U K L) :
    StaysAbove U (MulAut.conj (mk L) • K) (FreeGroup.invRev L) := by
  induction L with
  | nil => rwa [mk_nil, map_one, one_smul]
  | cons l L ih =>
    have e : MulAut.conj (ofLetter (letterInv l)) • MulAut.conj (mk (l :: L)) • K =
        MulAut.conj (mk L) • K := by
      rw [mk_cons, map_mul, mul_smul, ofLetter_letterInv, map_inv, inv_smul_smul]
    rw [invRev_cons]
    refine StaysAbove.append ⟨h.2, ?_⟩ (by rw [e]; exact ih h.1)
    rw [e]
    exact h.1.last

private lemma StaysAbove.bounded_not_crosses [DecidableEq α] {K : Subgroup (FreeGroup α)}
    {L : List (α × Bool)} (h : StaysAbove U K L) : Bounded U b K L ∧ ¬ Crosses U b K L := by
  induction L with
  | nil => exact ⟨trivial, id⟩
  | cons l L ih =>
    have hW : Marked b l → crossHeight U b l < MulAut.conj (mk L) • K := by
      rintro (rfl | rfl)
      · rw [crossHeight_self]
        exact h.1.last
      · have h2 := h.2
        rw [mk_cons, map_mul, mul_smul, ← crossHeight_self U b, ← letterInv_letterInv b,
          ← smul_crossHeight U (.inr (by rw [letterInv_letterInv])), letterInv_letterInv] at h2
        exact smul_lt_smul.mp h2
    refine ⟨⟨(ih h.1).1, fun hl ↦ (hW hl).le⟩, ?_⟩
    rintro (h' | ⟨hl, h'⟩)
    · exact (ih h.1).2 h'
    · exact (hW hl).ne h'.symm

/- From a height above `U` one can climb, staying above `U`, over any given conjugate of `U`. -/
private lemma exists_climb (hP : IsPositiveCone P) (hU : IsConvex P U)
    {K : Subgroup (FreeGroup α)} (hK : IsConjugate U K) (h : U < K) (f : FreeGroup α) :
    ∃ L, StaysAbove U K L ∧ MulAut.conj f • U < MulAut.conj (mk L) • K := by
  induction f using letter_induction with
  | one => exact ⟨[], h, by simpa [mk_nil] using h⟩
  | cons l f ih =>
    obtain ⟨L, hL, hlt⟩ := ih
    have h1 : MulAut.conj (ofLetter l * f) • U < MulAut.conj (mk (l :: L)) • K := by
      rw [mk_cons, map_mul, map_mul, mul_smul, mul_smul]
      exact smul_lt_smul.mpr hlt
    by_cases h2 : U < MulAut.conj (mk (l :: L)) • K
    · exact ⟨l :: L, ⟨hL, h2⟩, h1⟩
    · refine ⟨[], h, ?_⟩
      rw [mk_nil, map_one, one_smul]
      refine h1.trans_le (le_trans ?_ h.le)
      rcases (hK.smul (mk (l :: L))).total isConjugate_self hP hU with h3 | h3
      · exact h3
      · exact (h3.eq_or_lt.resolve_right h2).ge

private lemma exists_climb_staysAbove (hP : IsPositiveCone P) (hU : IsConvex P U)
    {K : Subgroup (FreeGroup α)} (hK : IsConjugate U K) (h : U < K) (L₁ : List (α × Bool)) :
    ∃ L, StaysAbove U K L ∧ StaysAbove U (MulAut.conj (mk L) • K) L₁ := by
  induction L₁ with
  | nil => exact ⟨[], h, by rwa [mk_nil, map_one, one_smul]⟩
  | cons l L₁ ih =>
    obtain ⟨L, hL, h1⟩ := ih
    obtain ⟨L', hL', h2⟩ := exists_climb hP hU hK h (mk (l :: L₁))⁻¹
    have key : ∀ V : Subgroup (FreeGroup α), MulAut.conj (mk (l :: L₁))⁻¹ • U < V →
        U < MulAut.conj (mk (l :: L₁)) • V := fun V hV ↦ by
      have := smul_lt_smul (a := MulAut.conj (mk (l :: L₁))).mpr hV
      rwa [map_inv, smul_inv_smul] at this
    rcases (hK.smul (mk L)).total (hK.smul (mk L')) hP hU with h3 | h3
    · exact ⟨L', hL', h1.mono h3, key _ h2⟩
    · exact ⟨L, hL, h1, key _ (h2.trans_le h3)⟩

/- At every height above `U` there is a nontrivial loop that stays above `U`. -/
private lemma exists_loop (hP : IsPositiveCone P) (hU : IsConvex P U)
    (hne : U ≠ ⊥) {K : Subgroup (FreeGroup α)} (hK : IsConjugate U K) (h : U < K) :
    ∃ L, mk L ≠ 1 ∧ mk L ∈ K ∧ StaysAbove U K L := by
  classical
  obtain ⟨⟨g, hg⟩, hg1⟩ := U.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨L, hL, h1⟩ := exists_climb_staysAbove hP hU hK h g.toWord
  have hgV : g ∈ MulAut.conj (mk L) • K := hL.last.le hg
  have e : mk (FreeGroup.invRev L ++ (g.toWord ++ L)) = (mk L)⁻¹ * g * mk L := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord, mul_assoc]
  refine ⟨FreeGroup.invRev L ++ (g.toWord ++ L), ?_, ?_, (hL.append h1).append ?_⟩
  · rw [e]
    intro h
    rw [mul_assoc, inv_mul_eq_one] at h
    exact hg1 (Subtype.ext (right_eq_mul.mp h))
  · rwa [e, ← mem_conj_smul]
  · rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, map_mul, mul_smul,
      Subgroup.conj_smul_eq_self_of_mem hgV]
    exact hL.invRev

variable [DecidableEq α]

/- A loop at height `U` that is bounded by `U` and does not change the level. -/
private structure IsLoop (U : Subgroup (FreeGroup α)) (b : α × Bool) (g : FreeGroup α) :
    Prop where
  smul : MulAut.conj g • U = U
  bounded : Bounded U b U g.toWord
  level_eq : level U b U g = 0

namespace IsLoop

variable {g h : FreeGroup α}

private lemma mul (hg : IsLoop U b g) (hh : IsLoop U b h) : IsLoop U b (g * h) where
  smul := by rw [map_mul, mul_smul, hh.smul, hg.smul]
  bounded := Bounded.mul (by rw [hh.smul]; exact hg.bounded) hh.bounded
  level_eq := by rw [level_mul, hh.smul, hg.level_eq, hh.level_eq, add_zero]

private lemma inv (hg : IsLoop U b g) : IsLoop U b g⁻¹ where
  smul := by rw [map_inv, inv_smul_eq_iff, hg.smul]
  bounded := by
    have := hg.bounded.inv
    rwa [hg.smul] at this
  level_eq := by
    have := level_add_level_inv U b U g
    rwa [hg.smul, hg.level_eq, zero_add] at this

private lemma mul_record (hh : IsLoop U b h) (g : FreeGroup α) (i : ℤ) :
    record U b U (g * h) i = record U b U g i * record U b U h i := by
  rw [record_mul, hh.smul, hh.level_eq, sub_zero]

private lemma inv_record (hg : IsLoop U b g) (i : ℤ) :
    record U b U g⁻¹ i = (record U b U g i)⁻¹ := by
  have := record_inv U b U g i
  rwa [hg.smul, hg.level_eq, sub_zero] at this

private lemma zpow (hg : IsLoop U b g) (n : ℤ) :
    IsLoop U b (g ^ n) ∧ ∀ i, record U b U (g ^ n) i = record U b U g i ^ n := by
  have nat : ∀ m : ℕ, IsLoop U b (g ^ m) ∧ ∀ i, record U b U (g ^ m) i = record U b U g i ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨by simp, ?_, by simp⟩, fun i ↦ by simp⟩
      rw [pow_zero, FreeGroup.toWord_one]
      trivial
    | succ m ih =>
      rw [pow_succ]
      exact ⟨ih.1.mul hg, fun i ↦ by rw [hg.mul_record, ih.2, pow_succ]⟩
  rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · simpa using nat m
  · obtain ⟨h1, h2⟩ := nat m
    exact ⟨by simpa using h1.inv, fun i ↦ by
      rw [zpow_neg, zpow_natCast, h1.inv_record, h2, zpow_neg, zpow_natCast]⟩

end IsLoop

/- Conjugating a loop above `U` by a letter that moves `U` up gives a loop at height `U`. -/
private lemma isLoop_conj {l : α × Bool} (hl : Marked b l → l = b) {L : List (α × Bool)}
    (hL : StaysAbove U (MulAut.conj (ofLetter l) • U) L)
    (hmem : mk L ∈ MulAut.conj (ofLetter l) • U) :
    (ofLetter l)⁻¹ * mk L * ofLetter l ∈ U ∧ IsLoop U b ((ofLetter l)⁻¹ * mk L * ofLetter l) ∧
      ∀ i, record U b U ((ofLetter l)⁻¹ * mk L * ofLetter l) i =
        (record U b U (ofLetter l) i)⁻¹ * single (mk L) (i - level U b U (ofLetter l)) *
          record U b U (ofLetter l) i := by
  obtain ⟨hb, hc⟩ := hL.bounded_not_crosses (b := b)
  obtain ⟨h1, h2⟩ := level_record_of_not_crosses hc
  have hbw : Bounded U b (MulAut.conj (ofLetter l) • U) (mk L).toWord := by
    rw [FreeGroup.toWord_mk]
    exact hb.red FreeGroup.reduce.red
  have hbl : Bounded U b U (ofLetter l).toWord :=
    bounded_ofLetter fun h ↦ by rw [hl h, crossHeight_self]
  have e : MulAut.conj (mk L) • MulAut.conj (ofLetter l) • U = MulAut.conj (ofLetter l) • U :=
    Subgroup.conj_smul_eq_self_of_mem hmem
  have hU : (ofLetter l)⁻¹ * mk L * ofLetter l ∈ U := mem_conj_smul.mp hmem
  refine ⟨hU, ⟨Subgroup.conj_smul_eq_self_of_mem hU, ?_, ?_⟩, fun i ↦ ?_⟩
  · exact Bounded.mul (Bounded.mul (by rw [e]; exact hbl.inv) hbw) hbl
  · have := level_add_level_inv U b U (ofLetter l)
    rw [level_mul, level_mul, e, h1]
    omega
  · rw [record_mul, record_mul, e, h1, sub_zero, h2, record_inv]

/- There is a nontrivial element on which the new sign vanishes: the commutator of two loops that
record words at different levels only. -/
private theorem exists_newSign_eq_zero (hP : IsPositiveCone P) (hU : IsConvex P U) (hne : U ≠ ⊥)
    (hb : U < MulAut.conj (ofLetter b) • U) {l : α × Bool} (hl : ¬ Marked b l)
    (hlU : U ≤ MulAut.conj (ofLetter l) • U) : ∃ g, g ≠ 1 ∧ newSign P U b g = 0 := by
  -- a loop between two crossings
  obtain ⟨w, hw1, hwU, hw, hr⟩ : ∃ w, w ≠ 1 ∧ w ∈ U ∧ IsLoop U b w ∧
      ∀ i, i ≠ 1 → record U b U w i = 1 := by
    have hc : Marked b b ∧ U = crossHeight U b b := ⟨.inl rfl, (crossHeight_self U b).symm⟩
    have hl1 : level U b U (ofLetter b) = 1 := by
      rw [level, walk_ofLetter, step, ite_eq_left hc]
      simp
    obtain ⟨L, h1, h2, h3⟩ := exists_loop hP hU hne (isConjugate_self.smul (ofLetter b)) hb
    obtain ⟨h4, h5, h6⟩ := isLoop_conj (fun _ ↦ rfl) h3 h2
    refine ⟨_, fun h ↦ h1 ?_, h4, h5, fun i hi ↦ ?_⟩
    · rw [mul_assoc, inv_mul_eq_one] at h
      exact right_eq_mul.mp h
    · rw [h6, record_ofLetter_of_cross U hc, hl1, single_ne _ (by omega)]
      simp
  -- a loop without crossings
  obtain ⟨v, hv1, hv, hr'⟩ : ∃ v, v ≠ 1 ∧ IsLoop U b v ∧ record U b U v = single v := by
    have hn : ¬ (Marked b l ∧ U = crossHeight U b l) := fun h ↦ hl h.1
    rcases hlU.eq_or_lt with h | h
    · refine ⟨ofLetter l, fun h ↦ ?_, ⟨h.symm, bounded_ofLetter fun h ↦ absurd h hl,
        level_ofLetter U hn⟩, record_ofLetter U hn⟩
      have := toWord_ofLetter l
      rw [h, FreeGroup.toWord_one] at this
      exact List.cons_ne_nil _ _ this.symm
    · obtain ⟨L, h1, h2, h3⟩ := exists_loop hP hU hne (isConjugate_self.smul (ofLetter l)) h
      obtain ⟨-, h5, h6⟩ := isLoop_conj (fun h ↦ absurd h hl) h3 h2
      refine ⟨_, fun h ↦ h1 ?_, h5, funext fun i ↦ ?_⟩
      · rw [mul_assoc, inv_mul_eq_one] at h
        exact right_eq_mul.mp h
      · rw [h6, record_ofLetter U hn, level_ofLetter U hn, sub_zero]
        by_cases hi : i = 0
        · subst hi; simp
        · simp [single_ne _ hi]
  refine ⟨v * w * v⁻¹ * w⁻¹, fun hc ↦ ?_, ?_⟩
  · -- commuting elements are powers of a common element
    have hcomm : Commute v w := by rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hc
    obtain ⟨r, i, j, rfl, rfl⟩ := IsFreeGroup.commute_iff_exists_zpow.mp hcomm
    have h1 := (hv.zpow j).2 0
    rw [show (r ^ i) ^ j = (r ^ j) ^ i by rw [← zpow_mul, ← zpow_mul, mul_comm], (hw.zpow i).2 0,
      hr 0 (by decide), hr', single_zero, one_zpow] at h1
    obtain rfl := (IsMulTorsionFree.zpow_eq_one_iff_right hv1).mp h1.symm
    exact hw1 (zpow_zero r)
  · have hvw := (hv.mul hw).mul hv.inv
    have hmem : v * w * v⁻¹ * w⁻¹ ∈ U := by
      refine U.mul_mem ?_ (U.inv_mem hwU)
      have : v * w * v⁻¹ ∈ MulAut.conj v • U := conj_mem_conj_smul.mpr hwU
      rwa [hv.smul] at this
    have hloop := hvw.mul hw.inv
    rw [newSign_of_mem hP hU isConjugate_self hloop.bounded hmem, ite_eq_left hloop.level_eq]
    refine topSign_zero fun i ↦ ?_
    rw [hw.inv.mul_record, hv.inv.mul_record, hw.mul_record, hv.inv_record, hw.inv_record, hr']
    by_cases hi : i = 1
    · subst hi
      simp [single_ne _ one_ne_zero]
    · simp [hr i hi]

end Null

/-! ### Two bi-orders -/

/- Finitely many positive elements of a bi-ordered free group of rank at least two are also positive
in two different orders. -/
private theorem exists_two_cones {α : Type*} [Nontrivial α] {P : FreeGroup α → Prop}
    (hP : IsPositiveCone P) (S : Finset (FreeGroup α)) (hS : ∀ s ∈ S, P s) :
    ∃ P₁ P₂ : FreeGroup α → Prop, IsPositiveCone P₁ ∧ IsPositiveCone P₂ ∧
      (∀ s ∈ S, P₁ s ∧ P₂ s) ∧ ∃ g, P₁ g ∧ ¬ P₂ g := by
  classical
  -- it suffices to find a sign function with a nontrivial zero
  suffices H : ∃ σ : FreeGroup α → SignType, (∀ g, σ g⁻¹ = -σ g) ∧
      (∀ g h, σ (h * g * h⁻¹) = σ g) ∧
      (∀ u v, 0 ≤ σ u → 0 ≤ σ v → σ (u * v) = max (σ u) (σ v)) ∧ (∀ s ∈ S, σ s = 1) ∧
      ∃ g, g ≠ 1 ∧ σ g = 0 by
    obtain ⟨σ, h1, h2, h3, h4, g, hg, hg0⟩ := H
    refine ⟨_, _, hP.lex h1 h2 h3, hP.op.lex h1 h2 h3,
      fun s hs ↦ ⟨.inl (h4 s hs), .inl (h4 s hs)⟩, ?_⟩
    have key : ∀ g, σ g = 0 → P g → ¬ (σ g = 1 ∨ σ g = 0 ∧ P g⁻¹) := fun g h0 h ↦ by
      simp [h0, hP.not_inv h]
    rcases (hP.tri g).resolve_left hg with h | h
    · exact ⟨g, .inr ⟨hg0, h⟩, key g hg0 h⟩
    · have hg0' : σ g⁻¹ = 0 := by rw [h1, hg0, neg_zero]
      exact ⟨g⁻¹, .inr ⟨hg0', h⟩, key _ hg0' h⟩
  -- a small convex subgroup
  let E : Finset (FreeGroup α) := S.biUnion fun s ↦
    s.toWord.tails.toFinset.image fun L ↦ mk L * s * (mk L)⁻¹
  have hE : ∀ s ∈ S, ∀ L ∈ s.toWord.tails, mk L * s * (mk L)⁻¹ ∈ E := fun s hs L hL ↦
    Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨L, List.mem_toFinset.mpr hL, rfl⟩⟩
  obtain ⟨U, hU, hne, hEU⟩ := exists_small hP E fun e he ↦ by
    obtain ⟨s, hs, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    exact fun h ↦ hP.ne_one (hS s hs) (conj_eq_one_iff.mp h)
  by_cases! hnorm : ∀ l : α × Bool, MulAut.conj (ofLetter l) • U = U
  · -- the subgroup is normal
    have : U.Normal := .of_conjugate_fixed fun f ↦ by
      induction f using letter_induction with
      | one => simp
      | cons l f ih => rw [map_mul, mul_smul, ih, hnorm]
    obtain ⟨σ, h1, h2, h3, h4, h5⟩ := exists_sign_of_normal hP hU hne
    refine ⟨σ, h1, h2, h3, fun s hs ↦ h4 s (hS s hs) ?_, h5⟩
    simpa [mk_nil] using hEU _ (hE s hs [] (by simp))
  · -- a letter `b` moves the subgroup up
    have up : ∀ l : α × Bool, U ≤ MulAut.conj (ofLetter l) • U ∨
        U ≤ MulAut.conj (ofLetter (letterInv l)) • U := fun l ↦ by
      have h := isConjugate_self.total (isConjugate_self.smul (ofLetter l)) hP hU
      refine h.imp_right fun h ↦ ?_
      rwa [ofLetter_letterInv, map_inv, ← Subgroup.pointwise_smul_subset_iff]
    obtain ⟨b, hb⟩ : ∃ b : α × Bool, U < MulAut.conj (ofLetter b) • U := by
      obtain ⟨l, hl⟩ := hnorm
      rcases up l with h | h
      · exact ⟨l, lt_of_le_of_ne h hl.symm⟩
      · refine ⟨letterInv l, lt_of_le_of_ne h fun h ↦ hl ?_⟩
        rwa [ofLetter_letterInv, map_inv, eq_inv_smul_iff] at h
    -- another generator or its inverse does not move it down
    obtain ⟨c, hc⟩ := exists_ne b.1
    obtain ⟨l, hl, hlU⟩ : ∃ l : α × Bool, ¬ Marked b l ∧ U ≤ MulAut.conj (ofLetter l) • U := by
      have hns : ∀ l : α × Bool, l.1 = c → ¬ Marked b l := by
        rintro l hl (rfl | rfl) <;> exact hc hl.symm
      exact (up (c, true)).elim (fun h ↦ ⟨_, hns _ rfl, h⟩) fun h ↦ ⟨_, hns _ rfl, h⟩
    exact ⟨newSign P U b, fun g ↦ newSign_inv hP hU _ g le_rfl, newSign_conj hP hU,
      fun u v ↦ newSign_mul hP hU _ u v le_rfl,
      fun s hs ↦ newSign_eq_one hP hU (hS s hs) fun L hL ↦ hEU _ (hE s hs L hL),
      exists_newSign_eq_zero hP hU hne hb hl hlU⟩

/--
**No free group of finite rank at least 2 has an isolated bi-order.** For every natural number
$n \ge 2$ and every finite subset $S$ of the free group $F_n$ on $n$ generators, it is not the case
that exactly one bi-invariant strict total order $<$ on $F_n$ (a strict total order such that
$a < b$ implies $cad < cbd$ for all $a, b, c, d \in F_n$) satisfies $1 < s$ for every $s \in S$.

This answers Kourovka Problem 12.51 in the negative, for every rank. Muliarchyk
(arXiv:2403.14779) proves that a free product of bi-ordered groups admits no isolated bi-ordering
(not read; unverified); $F_n$ is the free product of $n \ge 2$ copies of $\mathbb{Z}$ (see also
Dovhyi and Muliarchyk, Groups Geom. Dyn. 17 (2023)) (not read; unverified). The formal proof is
written here.

Source: Kourovka Notebook, Problem 12.51.
Resolution: K. Muliarchyk, Free products of bi-orderable groups, preprint (2024), arXiv:2403.14779,
https://arxiv.org/abs/2403.14779 (not read; unverified); S. Dovhyi and K. Muliarchyk, Groups Geom.
Dyn. 17 (2023), 613-632 (not read; unverified).
-/
public theorem freeGroupHasIsolatedBiOrder_refuted : ¬ freeGroupHasIsolatedBiOrder := by
  rintro ⟨n, hn, S, r, ⟨hr, hS⟩, huniq⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨P₁, P₂, h1, h2, hS', g, hg1, hg2⟩ := exists_two_cones hr.isPositiveCone S hS
  have e1 := huniq _ ⟨h1.isBiOrder, fun s hs ↦ by simpa using (hS' s hs).1⟩
  have e2 := huniq _ ⟨h2.isBiOrder, fun s hs ↦ by simpa using (hS' s hs).2⟩
  have := congrFun (congrFun (e1.trans e2.symm) 1) g
  simp only [inv_one, one_mul, eq_iff_iff] at this
  exact hg2 (this.mp hg1)

end MathlibExt.GroupTheory.FreeGroupIsolatedBiOrderKourovka12Problem51Wanted
