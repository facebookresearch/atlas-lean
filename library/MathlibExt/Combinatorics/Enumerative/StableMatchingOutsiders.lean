/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.StableMatchingSequences
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Fin

/-!
# Rankings with no mutual first choices

Consider `m` men and `m` women, each ranking all `n` people on the other side, together with an
injective map `ι` from `Fin m` to `Fin n` naming which person the `a`-th man and the `a`-th woman
stand for in the other side's rankings. We count the families of rankings in which no man `a` and
woman `b` rank `ι b` and `ι a` first, respectively.

A ranking is a permutation of `Fin n`, and exactly `(n - 1)!` rankings put any given person
first, so the count reduces to pairs of first-choice functions. Those are counted by
fixing the men's choices, expanding the product over the women, and counting injections from a
set of `i` women into the men.

The theorem `MetaMathlibExt.StableMatchingSequences.outside_no_soulmates_card` is the case
`ι b = k + b` with `m = n - k`. For the count of all preference profiles with exactly `k` soulmate
pairs, choose the sets of paired men and women and a bijection between them. Put the paired
participants first on each side; their first choices are prescribed, and the other rankings are
counted by `outside_no_soulmates_card`. With no participants there is one empty profile.

## References

* Matvey Borodin, Aidan Duncan, Boyan Litchev, Jiahe Liu, Veronika Moroz, Matthew Qian,
  Rohith Raghavan, Garima Rastogi, Michael Voigt, and Tanya Khovanova,
  [*Sequences of the Stable Matching Problem*][borodin2024], *Journal of Integer Sequences*
  27 (2024), Article 24.2.2, pp. 1–24, §4, Lemma 4 (p. 11) and Theorem 6 (p. 12).

[borodin2024]: https://cs.uwaterloo.ca/journals/JIS/VOL27/Khovanova/khova32.pdf
-/

set_option autoImplicit false

namespace MetaMathlibExt.StableMatchingSequences

open Finset Nat

private theorem card_extend {m N : ℕ} {α : Type*} [Fintype α] (a : α → Fin m) (g : α → Fin N)
    (hg : Function.Injective g) :
    (univ.filter (fun c : Fin m → Fin N => ∀ x, c (a x) = g x)).card =
      if Function.Injective a then N ^ (m - Fintype.card α) else 0 := by
  classical
  split_ifs with ha
  · let V : Fin m → Finset (Fin N) := fun y => univ.filter (fun z => ∀ x, a x = y → z = g x)
    have h1 : univ.filter (fun c : Fin m → Fin N => ∀ x, c (a x) = g x) =
        Fintype.piFinset V := by
      ext c
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, V]
      constructor
      · intro h y x hx; subst hx; exact h x
      · intro h x; exact h (a x) x rfl
    have h2 : ∀ y, (V y).card = if y ∈ univ.image a then 1 else N := by
      intro y
      by_cases hy : ∃ x, a x = y
      · obtain ⟨x0, rfl⟩ := hy
        have : V (a x0) = {g x0} := by
          ext z
          simp only [V, mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro h; exact h x0 rfl
          · intro hz x hx; rw [ha hx]; exact hz
        simp [this]
      · have : V y = univ := by
          ext z
          simp only [V, mem_filter, mem_univ, true_and, iff_true]
          intro x hx; exact absurd ⟨x, hx⟩ hy
        have hn : y ∉ univ.image a := by simpa using hy
        simp [this, hn]
    rw [h1, Fintype.card_piFinset]
    simp only [h2]
    rw [prod_ite, prod_const_one, prod_const, one_mul]
    have : univ.filter (fun x => x ∉ univ.image a) = (univ.image a)ᶜ := by ext; simp
    rw [this, card_compl, card_image_of_injective _ ha]
    simp
  · rw [Finset.card_eq_zero, filter_eq_empty_iff]
    intro c _ h
    apply ha
    intro x x' hxx
    apply hg
    rw [← h x, ← h x', hxx]

private theorem sum_prod_card {m N : ℕ} (B : Finset (Fin m)) (ι : Fin m → Fin N)
    (hι : Function.Injective ι) :
    ∑ c : Fin m → Fin N, ∏ b ∈ B, (univ.filter fun x => c x = ι b).card =
      m.descFactorial B.card * N ^ (m - B.card) := by
  classical
  have h1 : ∀ c : Fin m → Fin N, ∏ b ∈ B, (univ.filter fun x => c x = ι b).card =
      (univ.filter fun a : B → Fin m => ∀ b, c (a b) = ι b).card := by
    intro c
    rw [← Finset.prod_coe_sort B, ← Fintype.card_piFinset]
    congr 1
    ext a
    simp
  rw [Finset.sum_congr rfl (fun c _ => h1 c)]
  simp only [card_filter]
  rw [sum_comm]
  have h2 : ∀ a : B → Fin m, ∑ c : Fin m → Fin N, (if ∀ b, c (a b) = ι b then 1 else 0) =
      if Function.Injective a then N ^ (m - B.card) else 0 := by
    intro a
    rw [← card_filter, card_extend a (fun b : B => ι b) (hι.comp Subtype.val_injective)]
    simp
  simp only [h2]
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 1
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq]
  simp


private theorem pairs_card (m N : ℕ) (ι : Fin m → Fin N) (hι : Function.Injective ι) :
    (Fintype.card {p : (Fin m → Fin N) × (Fin m → Fin N) //
        ∀ a b, ¬ (p.1 a = ι b ∧ p.2 b = ι a)} : ℤ) =
      ∑ i ∈ range (m + 1), (-1 : ℤ) ^ i * (m.choose i : ℤ) ^ 2 * (i ! : ℤ) *
        (N : ℤ) ^ (2 * (m - i)) := by
  classical
  -- the fibre over a fixed list `c` of the men's choices
  let r : (Fin m → Fin N) → Fin m → ℕ := fun c b => (univ.filter fun x => c x = ι b).card
  have hr : ∀ c b, r c b ≤ N := fun c b => by
    calc r c b = ((univ.filter fun x => c x = ι b).image ι).card :=
          (card_image_of_injective _ hι).symm
      _ ≤ N := by simpa using card_le_univ ((univ.filter fun x => c x = ι b).image ι)
  have hfib : ∀ c : Fin m → Fin N,
      Fintype.card {d : Fin m → Fin N // ∀ a b, ¬ (c a = ι b ∧ d b = ι a)} =
        ∏ b, (N - r c b) := by
    intro c
    let A : Fin m → Finset (Fin N) := fun b => ((univ.filter fun x => c x = ι b).image ι)ᶜ
    have h1 : univ.filter (fun d : Fin m → Fin N => ∀ a b, ¬ (c a = ι b ∧ d b = ι a)) =
        Fintype.piFinset A := by
      ext d
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A, mem_compl, mem_image]
      constructor
      · intro h b ⟨a, ha, hab⟩
        exact h a b ⟨ha, hab.symm⟩
      · intro h a b ⟨h1, h2⟩
        exact h b ⟨a, h1, h2.symm⟩
    rw [Fintype.card_subtype, h1, Fintype.card_piFinset]
    refine prod_congr rfl fun b _ => ?_
    simp only [A, card_compl, card_image_of_injective _ hι, Fintype.card_fin, r]
  have hsplit : (Fintype.card {p : (Fin m → Fin N) × (Fin m → Fin N) //
        ∀ a b, ¬ (p.1 a = ι b ∧ p.2 b = ι a)}) = ∑ c : Fin m → Fin N, ∏ b, (N - r c b) := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (c d : Fin m → Fin N) => ∀ a b, ¬ (c a = ι b ∧ d b = ι a))), Fintype.card_sigma]
    exact sum_congr rfl fun c _ => hfib c
  rw [hsplit]
  push_cast
  have hcast : ∀ c : Fin m → Fin N, ∏ b, ((N - r c b : ℕ) : ℤ) =
      ∏ b, ((-1) * (r c b : ℤ) + (N : ℤ)) := by
    intro c
    refine prod_congr rfl fun b _ => ?_
    rw [Nat.cast_sub (hr c b)]; ring
  simp only [hcast]
  simp only [Finset.prod_add, prod_mul_distrib, prod_const]
  have hterm : ∀ t : Finset (Fin m), ∑ c : Fin m → Fin N,
      (((-1 : ℤ) ^ t.card * ∏ b ∈ t, (r c b : ℤ)) * (N : ℤ) ^ (univ \ t).card) =
        (-1 : ℤ) ^ t.card * ((m.descFactorial t.card : ℤ) * (N : ℤ) ^ (m - t.card)) *
          (N : ℤ) ^ (m - t.card) := by
    intro t
    have h := sum_prod_card t ι hι
    have h' : ∑ c : Fin m → Fin N, ∏ b ∈ t, (r c b : ℤ) =
        (m.descFactorial t.card : ℤ) * (N : ℤ) ^ (m - t.card) := by
      exact_mod_cast h
    rw [card_univ_sdiff, Fintype.card_fin, ← sum_mul, ← mul_sum, h']
  rw [sum_comm]
  simp only [hterm]
  rw [sum_powerset_apply_card
    (fun i => (-1 : ℤ) ^ i * ((m.descFactorial i : ℤ) * (N : ℤ) ^ (m - i)) * (N : ℤ) ^ (m - i))
    (x := (univ : Finset (Fin m)))]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine sum_congr rfl fun i hi => ?_
  have him : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le him
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_sub_cancel_left, nsmul_eq_mul,
    show 2 * j = j + j by ring, pow_add]
  push_cast
  ring


private theorem rank_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (σ.symm j : ℕ) = 0 ↔ σ 0 = j := by
  have h : (σ.symm j : ℕ) = 0 ↔ σ.symm j = 0 := by rw [Fin.ext_iff]; rfl
  rw [h, Equiv.symm_apply_eq, eq_comm]

private def firstSplit (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
  Equiv.Perm.decomposeFin

private theorem firstSplit_fst {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (firstSplit n σ).1 = σ 0 := by
  have h := Equiv.Perm.decomposeFin_symm_apply_zero (firstSplit n σ).1 (firstSplit n σ).2
  change (firstSplit n).symm (firstSplit n σ) 0 = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

private theorem core (m n : ℕ) (ι : Fin m → Fin n) (hι : Function.Injective ι) :
    (Nat.card {MW : (Fin m → Equiv.Perm (Fin n)) × (Fin m → Equiv.Perm (Fin n)) //
        ∀ a b : Fin m, ¬ (((MW.1 a).symm (ι b) : ℕ) = 0 ∧ ((MW.2 b).symm (ι a) : ℕ) = 0)} : ℤ) =
      ∑ i ∈ range (m + 1),
        (-1 : ℤ) ^ i * (m.choose i : ℤ) ^ 2 * ((n - 1)! : ℤ) ^ (2 * i) * (i ! : ℤ) *
          (n ! : ℤ) ^ (2 * (m - i)) := by
  cases n with
  | zero =>
    have hm : m = 0 := by
      cases m with
      | zero => rfl
      | succ m => exact (ι 0).elim0
    subst hm
    simp
  | succ n =>
    let E : (Fin m → Equiv.Perm (Fin (n + 1))) ≃
        (Fin m → Fin (n + 1)) × (Fin m → Equiv.Perm (Fin n)) :=
      (Equiv.piCongrRight fun _ => firstSplit n).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    have hE : ∀ (M : Fin m → Equiv.Perm (Fin (n + 1))) a, (E M).1 a = M a 0 := fun M a =>
      firstSplit_fst (M a)
    let F := (Equiv.prodCongr E E).trans (Equiv.prodProdProdComm _ _ _ _)
    let Q : ((Fin m → Fin (n + 1)) × (Fin m → Fin (n + 1))) → Prop :=
      fun p => ∀ a b, ¬ (p.1 a = ι b ∧ p.2 b = ι a)
    have hF : ∀ x, (∀ a b : Fin m, ¬ (((x.1 a).symm (ι b) : ℕ) = 0 ∧
        ((x.2 b).symm (ι a) : ℕ) = 0)) ↔ Q (F x).1 := by
      intro x
      simp only [Q, F, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply,
        Prod.map, hE, rank_zero_iff]
    let e1 : {x : (Fin m → Equiv.Perm (Fin (n + 1))) × (Fin m → Equiv.Perm (Fin (n + 1))) //
        ∀ a b : Fin m, ¬ (((x.1 a).symm (ι b) : ℕ) = 0 ∧ ((x.2 b).symm (ι a) : ℕ) = 0)} ≃
        {p // Q p} × ((Fin m → Equiv.Perm (Fin n)) × (Fin m → Equiv.Perm (Fin n))) :=
      (Equiv.subtypeEquivRight hF).trans
        ((F.subtypeEquiv (q := fun y => Q y.1) (fun _ => Iff.rfl)).trans
          Equiv.prodSubtypeFstEquivSubtypeProd)
    rw [Nat.card_congr e1, Nat.card_prod, Nat.card_eq_fintype_card (α := {p // Q p}), Nat.card_prod,
      Nat.card_fun, Nat.card_perm]
    have hp := pairs_card m (n + 1) ι hι
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hp ⊢
    push_cast
    rw [hp, Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have him : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le him
    rw [show m - i = j by omega, show m = i + j from hj]
    have h1 : ((n + 1)! : ℤ) = (n + 1) * (n ! : ℤ) := by rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, mul_pow]
    push_cast
    ring


/-- **Outsiders without soulmate pairs.** Let $n$ and $k$ be natural numbers, where $n - k$ is
read as $0$ when $k > n$. Consider the $n - k$ men $k, \dots, n - 1$ and the $n - k$ women
$k, \dots, n - 1$ among $n$ men and $n$ women numbered from $0$, where each of these men ranks all
$n$ women and each of these women ranks all $n$ men. The number of ways to choose these rankings
so that no man and woman among them each rank the other first is
$$\sum_{i=0}^{n-k} (-1)^i \binom{n-k}{i}^2 ((n-1)!)^{2i}\, i!\, (n!)^{2(n-k-i)}.$$

This number is the paper's $S(k, n)$: the preferences of the remaining $k$ men and $k$ women are
ignored.

Source: Borodin et al., *Sequences of the Stable Matching Problem*, Journal of
Integer Sequences 27 (2024), Article 24.2.2, Lemma 4
(`jis-2024-24.2.2-lem-4`). -/
public theorem outside_no_soulmates_card (n k : ℕ) :
    (Nat.card {MW : (Fin (n - k) → Equiv.Perm (Fin n)) × (Fin (n - k) → Equiv.Perm (Fin n)) //
        ∀ a b : Fin (n - k),
          ¬ (((MW.1 a).symm ⟨k + b.val, by have := b.isLt; omega⟩ : ℕ) = 0 ∧
            ((MW.2 b).symm ⟨k + a.val, by have := a.isLt; omega⟩ : ℕ) = 0)} : ℤ) =
      ∑ i ∈ range (n - k + 1),
        (-1 : ℤ) ^ i * ((n - k).choose i : ℤ) ^ 2 * ((n - 1)! : ℤ) ^ (2 * i) * (i ! : ℤ) *
          (n ! : ℤ) ^ (2 * n - 2 * k - 2 * i) := by
  have h := core (n - k) n (fun b => ⟨k + b.val, by have := b.isLt; omega⟩)
    (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; simp at this; omega))
  refine h.trans (sum_congr rfl fun i hi => ?_)
  have : 2 * n - 2 * k - 2 * i = 2 * (n - k - i) := by omega
  rw [this]

private abbrev Rows (m : ℕ) := Fin m → Equiv.Perm (Fin m)

private def soulmateMen {m : ℕ} (P : PreferenceProfile (m + 1)) : Finset (Fin (m + 1)) :=
  univ.filter fun i => P.2 (P.1 i 0) 0 = i

private def soulmateWomen {m : ℕ} (P : PreferenceProfile (m + 1)) : Finset (Fin (m + 1)) :=
  univ.filter fun j => P.1 (P.2 j 0) 0 = j

private def mutualFirstEquiv {m : ℕ} (P : PreferenceProfile (m + 1)) :
    ↥(soulmateMen P) ≃ ↥(soulmateWomen P) where
  toFun i := ⟨P.1 i 0, by
    have hi : P.2 (P.1 i 0) 0 = i := (mem_filter.mp i.2).2
    simp [soulmateWomen, hi]⟩
  invFun j := ⟨P.2 j 0, by
    have hj : P.1 (P.2 j 0) 0 = j := (mem_filter.mp j.2).2
    simp [soulmateMen, hj]⟩
  left_inv i := Subtype.ext (mem_filter.mp i.2).2
  right_inv j := Subtype.ext (mem_filter.mp j.2).2

private theorem soulmateMen_card {m : ℕ} (P : PreferenceProfile (m + 1)) :
    (soulmateMen P).card = soulmatePairCount P := by
  rw [soulmatePairCount_eq_card_mutual_first]
  let e : {i : Fin (m + 1) // P.2 (P.1 i 0) 0 = i} ≃ ↥(soulmateMen P) :=
    Equiv.subtypeEquivRight fun i => by simp [soulmateMen]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private abbrev Subsets (N k : ℕ) := {s : Finset (Fin N) // s.card = k}

private abbrev Config (N k : ℕ) :=
  Σ s : Subsets N k, Σ t : Subsets N k, ↥s.1 ≃ ↥t.1

-- The two sets can be chosen independently and then matched by any bijection.
private theorem config_card (N k : ℕ) : Nat.card (Config N k) = (N.choose k) ^ 2 * k ! := by
  classical
  have h (s t : Subsets N k) : Nat.card (↥s.1 ≃ ↥t.1) = k ! := by
    rw [Nat.card_congr (Equiv.equivCongr (s.1.equivFinOfCardEq s.2) (t.1.equivFinOfCardEq t.2)),
      Nat.card_perm, Nat.card_fin]
  rw [Nat.card_sigma]
  simp only [Nat.card_sigma, h, sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    Subsets, Fintype.card_finset_len, Fintype.card_fin, pow_two, mul_assoc]

private def configOf {m k : ℕ} (P : {P : PreferenceProfile (m + 1) // soulmatePairCount P = k}) :
    Config (m + 1) k :=
  ⟨⟨soulmateMen P.1, (soulmateMen_card P.1).trans P.2⟩,
    ⟨soulmateWomen P.1, by
      rw [← Fintype.card_coe, ← Fintype.card_congr (mutualFirstEquiv P.1), Fintype.card_coe,
        soulmateMen_card, P.2]⟩, mutualFirstEquiv P.1⟩

private def HasConfig {m k : ℕ} (c : Config (m + 1) k) (P : PreferenceProfile (m + 1)) : Prop :=
  ∀ i j, P.1 i 0 = j ∧ P.2 j 0 = i ↔ ∃ a : c.1.1, a.val = i ∧ (c.2.2 a).val = j

private theorem hasConfig_configOf {m k : ℕ}
    (P : {P : PreferenceProfile (m + 1) // soulmatePairCount P = k}) :
    HasConfig (configOf P) P.1 := by
  intro i j
  constructor
  · rintro ⟨hM, hW⟩
    have hi : i ∈ soulmateMen P.1 := by simp [soulmateMen, hM, hW]
    exact ⟨⟨i, hi⟩, rfl, hM⟩
  · rintro ⟨⟨a, ha⟩, rfl, rfl⟩
    exact ⟨rfl, (mem_filter.mp ha).2⟩

private theorem HasConfig.men_eq {m k : ℕ} {c : Config (m + 1) k}
    {P : PreferenceProfile (m + 1)} (h : HasConfig c P) : soulmateMen P = c.1.1 := by
  ext i
  simp only [soulmateMen, mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    obtain ⟨a, rfl, _⟩ := (h i (P.1 i 0)).mp ⟨rfl, hi⟩
    exact a.2
  · intro hi
    let a : c.1.1 := ⟨i, hi⟩
    obtain ⟨hM, hW⟩ := (h i (c.2.2 a).val).mpr ⟨a, rfl, rfl⟩
    rw [hM, hW]

private theorem HasConfig.women_eq {m k : ℕ} {c : Config (m + 1) k}
    {P : PreferenceProfile (m + 1)} (h : HasConfig c P) : soulmateWomen P = c.2.1.1 := by
  ext j
  simp only [soulmateWomen, mem_filter, mem_univ, true_and]
  constructor
  · intro hj
    obtain ⟨a, _, ha⟩ := (h (P.2 j 0) j).mp ⟨hj, rfl⟩
    exact ha ▸ (c.2.2 a).2
  · intro hj
    let a := c.2.2.symm ⟨j, hj⟩
    obtain ⟨hM, hW⟩ := (h a.val j).mpr
      ⟨a, rfl, congrArg Subtype.val (c.2.2.apply_symm_apply ⟨j, hj⟩)⟩
    rw [hW, hM]

private theorem HasConfig.count {m k : ℕ} {c : Config (m + 1) k}
    {P : PreferenceProfile (m + 1)} (h : HasConfig c P) : soulmatePairCount P = k := by
  rw [← soulmateMen_card, h.men_eq, c.1.2]

private theorem HasConfig.configOf_eq {m k : ℕ} {c : Config (m + 1) k}
    {P : PreferenceProfile (m + 1)} (h : HasConfig c P) : configOf ⟨P, h.count⟩ = c := by
  have hm := h.men_eq
  have hw := h.women_eq
  rcases c with ⟨⟨s, hs⟩, ⟨t, ht⟩, e⟩
  change soulmateMen P = s at hm
  change soulmateWomen P = t at hw
  subst s
  subst t
  have he : mutualFirstEquiv P = e := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    exact ((h a.val (e a).val).mpr ⟨a, rfl, rfl⟩).1
  simp only [configOf, he]

private def configFiberEquiv {m k : ℕ} (c : Config (m + 1) k) :
    {P // configOf P = c} ≃ {P : PreferenceProfile (m + 1) // HasConfig c P} where
  toFun P := ⟨P.1.1, by simpa only [P.2] using hasConfig_configOf P.1⟩
  invFun P := ⟨⟨P.1, P.2.count⟩, P.2.configOf_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev Slot (N k : ℕ) := Fin k ⊕ Fin (N - k)

-- Put a chosen subset in the first block, in the order prescribed by `e`.
private noncomputable def layout {N k : ℕ} (s : Subsets N k) (e : Fin k ≃ ↥s.1) :
    Slot N k ≃ Fin N :=
  let rest := (s.1ᶜ.equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, s.2])).symm
  ((Equiv.sumCongr e (rest.trans (Equiv.subtypeEquivRight fun i => mem_compl))).trans
    (Equiv.sumCompl (· ∈ s.1)))

private theorem layout_inl {N k : ℕ} (s : Subsets N k) (e : Fin k ≃ ↥s.1) (a : Fin k) :
    layout s e (.inl a) = (e a).val := rfl

private def slots {N k : ℕ} (hk : k ≤ N) : Slot N k ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private theorem slots_inr {N k : ℕ} (hk : k ≤ N) (b : Fin (N - k)) :
    slots hk (.inr b) = ⟨k + b.val, by have := b.isLt; omega⟩ := rfl

-- In the new coordinates the specified pairs are the aligned first-block indices.
private theorem hasConfig_iff_slots {N k : ℕ} (slots : Slot N k ≃ Fin N)
    (M W : Slot N k → Fin N) :
    (∀ a b, M a = slots b ∧ W b = slots a ↔ ∃ i, a = .inl i ∧ b = .inl i) ↔
      (∀ i, M (.inl i) = slots (.inl i)) ∧ (∀ i, W (.inl i) = slots (.inl i)) ∧
        (∀ a b, ¬ (M (.inr a) = slots (.inr b) ∧ W (.inr b) = slots (.inr a))) := by
  constructor
  · intro h
    exact ⟨fun i => ((h _ _).mpr ⟨i, rfl, rfl⟩).1,
      fun i => ((h _ _).mpr ⟨i, rfl, rfl⟩).2, fun a b hab => by
        obtain ⟨i, hi, _⟩ := (h (.inr a) (.inr b)).mp hab
        cases hi⟩
  · rintro ⟨hM, hW, hOut⟩ a b
    constructor
    · intro hab
      cases a with
      | inl a => exact ⟨a, rfl, slots.injective (hab.1.symm.trans (hM a))⟩
      | inr a =>
        cases b with
        | inl b => cases slots.injective ((hW b).symm.trans hab.2)
        | inr b => exact False.elim (hOut a b hab)
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨hM i, hW i⟩

private def arrangeRows {N k : ℕ} (src : Slot N k ≃ Fin N) (dest : Equiv.Perm (Fin N)) :
    Rows N ≃ (Fin k → Equiv.Perm (Fin N)) × (Fin (N - k) → Equiv.Perm (Fin N)) :=
  (Equiv.arrowCongr src.symm (Equiv.mulLeft dest)).trans (Equiv.sumArrowEquivProdArrow ..)

private abbrev Prescribed {m k : ℕ} (target : Fin k → Fin (m + 1)) :=
  {R : Fin k → Equiv.Perm (Fin (m + 1)) // ∀ a, R a 0 = target a}

private theorem prescribed_card {m k : ℕ} (target : Fin k → Fin (m + 1)) :
    Nat.card (Prescribed target) = m.factorial ^ k := by
  have row (a : Fin k) :
      Nat.card {σ : Equiv.Perm (Fin (m + 1)) // σ 0 = target a} = m ! := by
    let e := (firstSplit m).subtypeEquiv (q := fun x => x.1 = target a) (fun σ => by
      rw [firstSplit_fst])
    let split := Equiv.prodSubtypeFstEquivSubtypeProd (p := fun j => j = target a)
      (β := Equiv.Perm (Fin m))
    rw [Nat.card_congr (e.trans split), Nat.card_prod, Nat.card_perm, Nat.card_fin]
    simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr (Equiv.subtypePiEquivPi
    (p := fun a (σ : Equiv.Perm (Fin (m + 1))) => σ 0 = target a)), Nat.card_pi]
  simp only [row, prod_const, Finset.card_univ, Fintype.card_fin]

private abbrev Outside (N k : ℕ) :=
  {MW : (Fin (N - k) → Equiv.Perm (Fin N)) × (Fin (N - k) → Equiv.Perm (Fin N)) //
    ∀ a b : Fin (N - k),
      ¬ (((MW.1 a).symm ⟨k + b.val, by have := b.isLt; omega⟩ : ℕ) = 0 ∧
        ((MW.2 b).symm ⟨k + a.val, by have := a.isLt; omega⟩ : ℕ) = 0)}

private noncomputable def arrangeProfile {m k : ℕ} (hk : k ≤ m + 1) (c : Config (m + 1) k) :
    {P : PreferenceProfile (m + 1) // HasConfig c P} ≃
      (Prescribed (fun a => slots hk (.inl a)) × Prescribed (fun a => slots hk (.inl a))) ×
        Outside (m + 1) k := by
  let e := (c.1.1.equivFinOfCardEq c.1.2).symm
  let em := layout c.1 e
  let ew := layout c.2.1 (e.trans c.2.2)
  let L := slots hk
  let F := (Equiv.prodCongr (arrangeRows em (ew.symm.trans L))
    (arrangeRows ew (em.symm.trans L))).trans (Equiv.prodProdProdComm ..)
  let inBlock (R : (Fin k → Equiv.Perm (Fin (m + 1))) × (Fin k → Equiv.Perm (Fin (m + 1)))) :=
    (∀ i, R.1 i 0 = L (.inl i)) ∧ (∀ i, R.2 i 0 = L (.inl i))
  let outBlock (R : (Fin (m + 1 - k) → Equiv.Perm (Fin (m + 1))) ×
      (Fin (m + 1 - k) → Equiv.Perm (Fin (m + 1)))) :=
    ∀ a b, ¬ (((R.1 a).symm (L (.inr b)) : ℕ) = 0 ∧ ((R.2 b).symm (L (.inr a)) : ℕ) = 0)
  have hF (P : PreferenceProfile (m + 1)) : HasConfig c P ↔
      inBlock (F P).1 ∧ outBlock (F P).2 := by
    let M (a : Slot (m + 1) k) := L (ew.symm (P.1 (em a) 0))
    let W (b : Slot (m + 1) k) := L (em.symm (P.2 (ew b) 0))
    have hM (a b) : M a = L b ↔ P.1 (em a) 0 = ew b := by
      simp only [M, Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq]
    have hW (a b) : W b = L a ↔ P.2 (ew b) 0 = em a := by
      simp only [W, Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq]
    have hPairs (a b) :
        (∃ x : c.1.1, x.val = em a ∧ (c.2.2 x).val = ew b) ↔
          ∃ i, a = Sum.inl i ∧ b = Sum.inl i := by
      constructor
      · rintro ⟨x, hx, hy⟩
        let i := e.symm x
        have hm : em (.inl i) = x.val := by simp [em, layout_inl, i]
        have hw : ew (.inl i) = (c.2.2 x).val := by simp [ew, layout_inl, i]
        exact ⟨i, em.injective (hx.symm.trans hm.symm), ew.injective (hy.symm.trans hw.symm)⟩
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨e i, rfl, rfl⟩
    have hConfig : HasConfig c P ↔
        (∀ a b, M a = L b ∧ W b = L a ↔ ∃ i, a = Sum.inl i ∧ b = Sum.inl i) := by
      constructor
      · intro h a b
        rw [hM, hW, ← hPairs]
        exact h _ _
      · intro h i j
        simpa only [Equiv.apply_symm_apply, hM, hW, ← hPairs] using h (em.symm i) (ew.symm j)
    rw [hConfig, hasConfig_iff_slots L M W]
    simp only [inBlock, outBlock, rank_zero_iff, and_assoc]
    rfl
  let e₁ := F.subtypeEquiv (p := HasConfig c) (q := fun R => inBlock R.1 ∧ outBlock R.2) hF
  let e₂ := Equiv.subtypeProdEquivProd (p := inBlock) (q := outBlock)
  let e₃ := Equiv.subtypeProdEquivProd
    (p := fun R : Fin k → Equiv.Perm (Fin (m + 1)) => ∀ i, R i 0 = L (.inl i))
    (q := fun R : Fin k → Equiv.Perm (Fin (m + 1)) => ∀ i, R i 0 = L (.inl i))
  let e₄ : {R // outBlock R} ≃ Outside (m + 1) k :=
    Equiv.subtypeEquivRight fun R => by simp only [outBlock, L, slots_inr]
  exact e₁.trans (e₂.trans (Equiv.prodCongr e₃ e₄))

private theorem configFiber_card {m k : ℕ} (hk : k ≤ m + 1) (c : Config (m + 1) k) :
    Nat.card {P // configOf P = c} = m.factorial ^ (2 * k) * Nat.card (Outside (m + 1) k) := by
  rw [Nat.card_congr ((configFiberEquiv c).trans (arrangeProfile hk c)), Nat.card_prod,
    Nat.card_prod, prescribed_card, show 2 * k = k + k by omega, pow_add]

/-- **Number of profiles with exactly $k$ soulmate pairs.** For natural numbers $n$ and $k$, the
number $F(k, n)$ of preference profiles for $n$ men and $n$ women with exactly $k$ soulmate pairs
is
$$
\binom{n}{k}^2 k!\, ((n-1)!)^{2k}
\sum_{i=0}^{n-k} (-1)^i \binom{n-k}{i}^2 ((n-1)!)^{2i}\, i!\, (n!)^{2(n-k-i)}.
$$
When $k > n$ both sides are $0$.

The sum is the paper's $S(k, n)$ of Lemma 4, which counts the preferences of the people outside
the $k$ soulmate couples that create no further soulmate pair.

Source: Borodin et al., *Sequences of the Stable Matching Problem*, Journal of
Integer Sequences 27 (2024), Article 24.2.2, Theorem 6
(`jis-2024-24.2.2-thm-6`). -/
public theorem soulmate_profiles_card (n k : ℕ) :
    (Nat.card {P : PreferenceProfile n // soulmatePairCount P = k} : ℤ) =
      (n.choose k : ℤ) ^ 2 * (k ! : ℤ) * ((n - 1)! : ℤ) ^ (2 * k) *
        ∑ i ∈ range (n - k + 1),
          (-1 : ℤ) ^ i * ((n - k).choose i : ℤ) ^ 2 * ((n - 1)! : ℤ) ^ (2 * i) * (i ! : ℤ) *
            (n ! : ℤ) ^ (2 * n - 2 * k - 2 * i) := by
  classical
  by_cases hk : n < k
  · have : IsEmpty {P : PreferenceProfile n // soulmatePairCount P = k} :=
      ⟨fun P => (not_le_of_gt hk) (P.2 ▸ soulmatePairCount_le P.1)⟩
    simp [Nat.choose_eq_zero_of_lt hk]
  cases n with
  | zero =>
    have : k = 0 := by omega
    subst k
    have h : Nat.card {P : PreferenceProfile 0 // soulmatePairCount P = 0} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => Subtype.ext (Prod.ext (funext fun i => i.elim0)
        (funext fun j => j.elim0))⟩, ?_⟩
      let P : PreferenceProfile 0 := (fun i => i.elim0, fun j => j.elim0)
      exact ⟨⟨P, Nat.eq_zero_of_le_zero (soulmatePairCount_le P)⟩⟩
    rw [h]
    simp
  | succ n =>
    let : Fintype (Config (n + 1) k) := Fintype.ofFinite _
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv (configOf (m := n) (k := k))).symm, Nat.card_sigma]
    simp only [configFiber_card (Nat.le_of_not_lt hk), sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_id, ← Nat.card_eq_fintype_card, config_card, Nat.add_sub_cancel, mul_assoc]
    push_cast
    rw [outside_no_soulmates_card (n + 1) k]
    simp only [Nat.add_sub_cancel, mul_assoc]

end MetaMathlibExt.StableMatchingSequences
