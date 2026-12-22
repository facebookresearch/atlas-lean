/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.SetCoverPartitionGadget
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Set Cover partition gadgets

For every finite label type and every `t ≥ 1`, a finite family of Boolean assignments
separates all disjoint signed requests on at most `t` labels within the stated size bound.
Padded lists count requests, products count the assignments witnessing each request,
and a finite union bound finds a successful sample. Bernoulli's inequality bounds
failure in blocks of `2 ^ t` samples.

## References

* C. Lund and M. Yannakakis, *On the Hardness of Approximating Minimization Problems*,
  J. ACM 41(5) (1994), 960–981,
  [§3.1 and §3.2, Lemma 3.2](https://doi.org/10.1145/185675.306789).
* U. Feige, *A Threshold of ln n for Approximating Set Cover*, J. ACM 45(4) (1998), 634–652,
  [Definition 3.1(4)](https://doi.org/10.1145/285055.285059).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SetCoverSmallPartitionGadgetWanted

private theorem mem_padded (α : Type*) (l : List α) (t : ℕ) (hl : l.length ≤ t)
    (a : α) : a ∈ l ↔ ∃ i : Fin t, l[i.val]? = some a := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i, lt_of_lt_of_le hi hl⟩, List.getElem?_eq_some_iff.mpr ⟨hi, he⟩⟩
  · rintro ⟨i, hi⟩
    exact List.mem_iff_getElem?.mpr ⟨i.val, hi⟩

private noncomputable def requests (Γ : Type*) [Fintype Γ] (t : ℕ) :
    Finset (Finset Γ × Finset Γ) := by
  classical
  exact Finset.univ.filter fun r => Disjoint r.1 r.2 ∧ r.1.card + r.2.card ≤ t

private theorem card_requests (Γ : Type*) [Fintype Γ] (t : ℕ) :
    (requests Γ t).card ≤ (2 * Fintype.card Γ + 1) ^ t := by
  classical
  let encode (r : Finset Γ × Finset Γ) (i : Fin t) : Option (Γ × Bool) :=
    (r.1.toList.map (fun b => (b, true)) ++ r.2.toList.map (fun b => (b, false)))[i.val]?
  have hlen (r : Finset Γ × Finset Γ) (hr : r ∈ requests Γ t) :
      (r.1.toList.map (fun b => (b, true)) ++ r.2.toList.map (fun b => (b, false))).length
        ≤ t := by
    have hreq : Disjoint r.1 r.2 ∧ r.1.card + r.2.card ≤ t := by
      simpa only [requests, Finset.mem_filter, Finset.mem_univ, true_and] using hr
    simpa only [List.length_append, List.length_map, Finset.length_toList] using hreq.2
  have hP (r : Finset Γ × Finset Γ) (hr : r ∈ requests Γ t) (b : Γ) :
      b ∈ r.1 ↔ ∃ i : Fin t, encode r i = some (b, true) := by
    simpa [encode] using mem_padded (Γ × Bool)
      (r.1.toList.map (fun b => (b, true)) ++ r.2.toList.map (fun b => (b, false)))
      t (hlen r hr) (b, true)
  have hQ (r : Finset Γ × Finset Γ) (hr : r ∈ requests Γ t) (b : Γ) :
      b ∈ r.2 ↔ ∃ i : Fin t, encode r i = some (b, false) := by
    simpa [encode] using mem_padded (Γ × Bool)
      (r.1.toList.map (fun b => (b, true)) ++ r.2.toList.map (fun b => (b, false)))
      t (hlen r hr) (b, false)
  have hinj : Set.InjOn encode (requests Γ t) := by
    intro r hr s hs he
    apply Prod.ext
    · apply Finset.ext
      intro b
      rw [hP r hr b, hP s hs b, he]
    · apply Finset.ext
      intro b
      rw [hQ r hr b, hQ s hs b, he]
  calc
    (requests Γ t).card ≤ (Finset.univ : Finset (Fin t → Option (Γ × Bool))).card :=
      Finset.card_le_card_of_injOn encode (by intro r hr; exact Finset.mem_univ _) hinj
    _ = (2 * Fintype.card Γ + 1) ^ t := by
      simp [Nat.mul_comm]

private noncomputable def witnesses (Γ : Type*) [Fintype Γ] (P Q : Finset Γ) :
    Finset (Γ → Bool) := by
  classical
  exact Finset.univ.filter fun f => (∀ b ∈ P, f b = true) ∧ (∀ b ∈ Q, f b = false)

private theorem card_witnesses (Γ : Type*) [Fintype Γ] (P Q : Finset Γ)
    (hd : Disjoint P Q) :
    (witnesses Γ P Q).card = 2 ^ (Fintype.card Γ - (P.card + Q.card)) := by
  classical
  let allowed (b : Γ) : Finset Bool :=
    if b ∈ P then {true} else if b ∈ Q then {false} else Finset.univ
  have he : witnesses Γ P Q = Fintype.piFinset allowed := by
    ext f
    simp only [witnesses, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hP, hQ⟩ b
      by_cases hbP : b ∈ P
      · simp [allowed, hbP, hP b hbP]
      · by_cases hbQ : b ∈ Q <;> simp [allowed, hbP, hbQ, hQ]
    · intro h
      constructor
      · intro b hb
        simpa [allowed, hb] using h b
      · intro b hb
        have hbP : b ∉ P := fun hp => Finset.disjoint_left.mp hd hp hb
        simpa [allowed, hbP, hb] using h b
  have hcard (b : Γ) : (allowed b).card = if b ∈ P ∪ Q then 1 else 2 := by
    by_cases hbP : b ∈ P <;> by_cases hbQ : b ∈ Q <;> simp [allowed, hbP, hbQ]
  rw [he, Fintype.card_piFinset]
  simp_rw [hcard]
  rw [Finset.prod_ite]
  have hcomp : (Finset.univ.filter fun b => b ∉ P ∪ Q) = (P ∪ Q)ᶜ := by
    ext b
    simp
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const, hcomp, Finset.card_compl]
  rw [Finset.card_union_of_disjoint hd]

private theorem block_failure (a : ℕ) (ha : 2 ≤ a) :
    ((a - 1 : ℚ) / a) ^ a < (1 / 2 : ℚ) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hp : (0 : ℚ) < a - 1 := by linarith
  have ha0 : (a : ℚ) ≠ 0 := by linarith
  have hq : (0 : ℚ) < (a - 1 : ℚ) / a := div_pos hp (by linarith)
  have hx : (-2 : ℚ) ≤ 1 / (a - 1 : ℚ) := by
    have hpos : (0 : ℚ) < 1 / (a - 1 : ℚ) := one_div_pos.mpr hp
    linarith
  have h := one_add_mul_le_pow hx a
  have hprod : (1 + 1 / (a - 1 : ℚ)) * ((a - 1 : ℚ) / a) = 1 := by
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_right h (le_of_lt (pow_pos hq a))
  rw [← mul_pow, hprod, one_pow] at hh
  have hc : (2 : ℚ) < 1 + (a : ℚ) * (1 / (a - 1 : ℚ)) := by
    have hdiv : (1 : ℚ) < a / (a - 1 : ℚ) := (lt_div_iff₀ hp).2 (by linarith)
    simpa only [mul_one_div] using (by linarith : (2 : ℚ) < 1 + a / (a - 1 : ℚ))
  have hstrict := mul_lt_mul_of_pos_right hc (pow_pos hq a)
  linarith

private theorem failure_count (a s R B X : ℕ) (ha : 2 ≤ a) (hX : 0 < X)
    (hb : a * B ≤ (a - 1) * X) (hR : R ≤ 2 ^ s) :
    R * B ^ (a * (s + 1)) < X ^ (a * (s + 1)) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hX' : (0 : ℚ) < X := by exact_mod_cast hX
  have hb' : (a : ℚ) * B ≤ ((a : ℚ) - 1) * X := by
    have hsub : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast : (a : ℚ) * B ≤ ((a - 1 : ℕ) : ℚ) * X := by exact_mod_cast hb
    simpa only [hsub] using hcast
  have hB : (0 : ℚ) ≤ B := Nat.cast_nonneg B
  have hq : (0 : ℚ) ≤ ((a : ℚ) - 1) / a := by
    apply div_nonneg <;> linarith
  have hr : (0 : ℚ) ≤ (B : ℚ) / X := div_nonneg hB (le_of_lt hX')
  have hrq : (B : ℚ) / X ≤ ((a : ℚ) - 1) / a := by
    apply (div_le_div_iff₀ hX' (by linarith)).2
    nlinarith [hb']
  have hblock := block_failure a ha
  have hpow := pow_lt_pow_left₀ hblock (pow_nonneg hq a) (Nat.succ_ne_zero s)
  have htotal : (R : ℚ) * ((B : ℚ) / X) ^ (a * (s + 1)) < 1 := by
    calc
      (R : ℚ) * ((B : ℚ) / X) ^ (a * (s + 1))
          ≤ (2 : ℚ) ^ s * (((a : ℚ) - 1) / a) ^ (a * (s + 1)) := by
            apply mul_le_mul (by exact_mod_cast hR)
              (pow_le_pow_left₀ hr hrq _) (by positivity) (by positivity)
      _ < (2 : ℚ) ^ s * (1 / 2 : ℚ) ^ (s + 1) := by
        rw [pow_mul]
        exact mul_lt_mul_of_pos_left hpow (by positivity)
      _ = 1 / 2 := by
        rw [pow_succ, div_pow]
        field_simp
        simp
      _ < 1 := by norm_num
  rw [div_pow, ← mul_div_assoc] at htotal
  have hfinal := (div_lt_iff₀ (pow_pos hX' _)).1 htotal
  have hfinal' : (R : ℚ) * B ^ (a * (s + 1)) < X ^ (a * (s + 1)) := by
    simpa only [one_mul] using hfinal
  exact_mod_cast hfinal'

/-- **Small Set Cover partition gadgets exist.** For every finite label type `Γ` and every
`t ≥ 1`, there is a finite universe `U` and a family of sides `side : Γ → Set U` separating
up to `t` labels, with `U` of size at most `2 ^ t * (t * ⌈log₂ (2 * |Γ| + 1)⌉ + 1)`.

Finiteness is rendered as `Fintype`, which also supplies the cardinalities in the bound;
`Nat.clog 2` renders the ceiling of the base-`2` logarithm. The bound is proved by choosing
the points of `U` independently and uniformly from the Boolean cube: each of the at most
`(2 * |Γ| + 1) ^ t` signed requests on at most `t` labels is then witnessed with probability
at least `2 ^ (-t)`, so a union bound leaves positive probability that all are witnessed at
once.

Sources: C. Lund and M. Yannakakis, *On the Hardness of Approximating Minimization
Problems*, J. ACM 41(5) (1994), 960–981,
[§3.1 and §3.2, Lemma 3.2](https://doi.org/10.1145/185675.306789); U. Feige,
*A Threshold of ln n for Approximating Set Cover*, J. ACM 45(4) (1998), 634–652,
[Definition 3.1(4)](https://doi.org/10.1145/285055.285059); N. Alon and J. H. Spencer,
*The Probabilistic Method*, 4th ed., Wiley, 2016, for the probabilistic method. -/
public theorem small_partition_gadget_exists (Γ : Type*) [Fintype Γ] (t : ℕ) (ht : 1 ≤ t) :
    ∃ (U : Type*) (_ : Fintype U) (side : Γ → Set U),
      Cslib.Algorithms.Approximation.SeparatesUpTo side t ∧
        Fintype.card U ≤ 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card Γ + 1) + 1) := by
  classical
  let n := Fintype.card Γ
  let L := Nat.clog 2 (2 * n + 1)
  let M := 2 ^ t * (t * L + 1)
  let X := 2 ^ n
  let g := 2 ^ (n - t)
  let B := X - g
  let bad (r : Finset Γ × Finset Γ) : Finset (Fin M → Γ → Bool) :=
    Fintype.piFinset fun _ => (witnesses Γ r.1 r.2)ᶜ
  have hg : g ≤ X := Nat.pow_le_pow_right (by decide) (Nat.sub_le n t)
  have hX : 0 < X := Nat.pow_pos (by decide)
  have ha : 2 ≤ 2 ^ t := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  have hfrac : X ≤ 2 ^ t * g := by
    dsimp [X, g]
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 2 ^ t * B ≤ (2 ^ t - 1) * X := by
    have hsub : B + g = X := Nat.sub_add_cancel hg
    have hsuba : 2 ^ t - 1 + 1 = 2 ^ t := Nat.sub_add_cancel (by omega)
    nlinarith
  have hrequests : (requests Γ t).card ≤ 2 ^ (t * L) := by
    calc
      (requests Γ t).card ≤ (2 * n + 1) ^ t := card_requests Γ t
      _ ≤ (2 ^ L) ^ t := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) t
      _ = 2 ^ (t * L) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hcount : (requests Γ t).card * B ^ M < X ^ M :=
    failure_count (2 ^ t) (t * L) (requests Γ t).card B X ha hX hb hrequests
  have hbad (r : Finset Γ × Finset Γ) (hr : r ∈ requests Γ t) : (bad r).card ≤ B ^ M := by
    have hreq : Disjoint r.1 r.2 ∧ r.1.card + r.2.card ≤ t := by
      simpa only [requests, Finset.mem_filter, Finset.mem_univ, true_and] using hr
    have hgood : g ≤ (witnesses Γ r.1 r.2).card := by
      rw [card_witnesses Γ r.1 r.2 hreq.1]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hreq.2 n)
    rw [Fintype.card_piFinset_const]
    apply Nat.pow_le_pow_left
    rw [Finset.card_compl]
    simpa [X, n, B] using Nat.sub_le_sub_left hgood X
  have hunion : ((requests Γ t).biUnion bad).card <
      (Finset.univ : Finset (Fin M → Γ → Bool)).card := by
    calc
      ((requests Γ t).biUnion bad).card ≤ (requests Γ t).card * B ^ M :=
        Finset.card_biUnion_le_card_mul _ _ _ hbad
      _ < X ^ M := hcount
      _ = (Finset.univ : Finset (Fin M → Γ → Bool)).card := by simp [X, n]
  have hne : (requests Γ t).biUnion bad ≠ Finset.univ := by
    intro he
    rw [he] at hunion
    exact (Nat.lt_irrefl _) hunion
  obtain ⟨s, hs⟩ : ∃ s : Fin M → Γ → Bool, s ∉ (requests Γ t).biUnion bad :=
    not_forall.mp (fun h => hne (Finset.eq_univ_iff_forall.mpr h))
  refine ⟨ULift (Fin M), inferInstance, fun b => {i | s i.down b = true}, ?_, ?_⟩
  · rw [Cslib.Algorithms.Approximation.separatesUpTo_iff_no_cover]
    intro P Q hd hc
    have hr : (Q, P) ∈ requests Γ t := by
      simp [requests, hd.symm, Nat.add_comm, hc]
    have hnot : s ∉ bad (Q, P) := fun h => hs (Finset.mem_biUnion.mpr ⟨(Q, P), hr, h⟩)
    simp only [bad, Fintype.mem_piFinset, Finset.mem_compl] at hnot
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    have hi' : s i ∈ witnesses Γ Q P := Classical.not_not.mp hi
    have hw : (∀ b ∈ Q, s i b = true) ∧ (∀ b ∈ P, s i b = false) := by
      simpa only [witnesses, Finset.mem_filter, Finset.mem_univ, true_and] using hi'
    intro he
    have hmem : ULift.up i ∈
        (⋃ b ∈ P, {i | s i.down b = true}) ∪ (⋃ b ∈ Q, {i | s i.down b = true}ᶜ) := by
      rw [he]
      trivial
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨b, hb, hv⟩ | ⟨b, hb, hv⟩
    · rw [hw.2 b hb] at hv
      cases hv
    · exact hv (hw.1 b hb)
  · simp [M, L, n]

end Cslib.SetCoverSmallPartitionGadgetWanted
