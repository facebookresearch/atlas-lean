/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
import MathlibExt.NumberTheory.AdmissibleFinsetSmallPrimes
import MathlibExt.NumberTheory.PrimeClusters.AdmissibleClusters
import Mathlib.NumberTheory.Primorial

/-!
# Consecutive primes and IP sets

`banks_de_polignac_ip` is Banks' theorem: every IP set of even natural numbers contains infinitely
many de Polignac numbers.

Let `A` be an IP set. Partial sums of its generating set that lie in one residue class modulo the
product of the primes up to `k` give, for every `L`, an admissible set `H` of `k` shifts whose
positive differences lie in `A` and exceed `L`. For some `k`, the Maynard–Tao theorem gives
infinitely many `n` with at least two primes among the `n + h`, `h ∈ H`, in every residue class
modulo some `W` in which all `n + h` are prime to `W`. The class is chosen so that `n + t` is
composite for `n > W` and every `t ≤ max H` outside `H`. If `n + x < n + z` are two of the primes,
the next prime after `n + x` is therefore `n + y` with `y ∈ H`. So two consecutive primes differ by
an element of `A` larger than `L`, and one such difference occurs infinitely often.

## References

* W. D. Banks, *Consecutive primes and IP sets*, arXiv:2403.10637 (2024), Theorem 1. The partial
  sums in one residue class are those of Lemma 9 and of the proof of Theorem 8 there; Ramsey's
  theorem, which the paper uses for a stronger statement, is not needed here. The passage to
  consecutive primes is credited there to W. D. Banks, T. Freiberg and C. Turnage-Butterbaugh,
  *Consecutive primes in tuples*, Acta Arith. 167 (2015), 261–266.
* The Maynard–Tao theorem in a residue class is
  `MathlibExt.NumberTheory.PrimeClusters.maynard_tao_admissible_tuples_mod`.
-/

@[expose] public section

open MetaMathlibExt (IsAdmissibleFinset isAdmissibleFinset_iff_forall_prime_le_card)
open scoped BigOperators

namespace MathlibExt.NumberTheory.MailletLargenessWanted

/-- A de Polignac number: a number `m` such that `p_{n+1} - p_n = m` for
infinitely many `n`, where `p_n` is the `n`-th prime. -/
def IsDePolignacNumber (m : ℕ) : Prop :=
  Set.Infinite {n : ℕ |
    Nat.nth Nat.Prime (n + 1) = Nat.nth Nat.Prime n + m}

/-- An IP set: the set of all nonzero finite sums of distinct elements of
some infinite set `M` of positive naturals. Since every element of `M` is
positive, sums over nonempty finite subsets are automatically nonzero.

This is Banks' definition (arXiv:2403.10637, abstract): "For an infinite set
M of natural numbers, let FS(M) be the set of all nonzero finite sums of
distinct numbers in M. An IP set is any set of the form FS(M)." Requiring
`0 < m` loses nothing: removing `0` from `M` leaves `FS(M)` unchanged and `M`
infinite. Some authors call a set IP when it merely contains some `FS(M)`;
`banks_de_polignac_ip` says the same under that reading, because its
conclusion only grows with `A`, and if every element of `A ⊇ FS(M)` is even,
then so is every element of the IP set `FS(M)`. -/
def IsIPSet (A : Set ℕ) : Prop :=
  ∃ M : Set ℕ, Set.Infinite M ∧ (∀ m ∈ M, 0 < m) ∧
    A = {s | ∃ F : Finset ℕ, (∀ i ∈ F, i ∈ M) ∧ F.Nonempty ∧ s = ∑ i ∈ F, i}

private theorem infinite_cell (T : Finset ℕ) (U : ℕ → Set ℕ)
    (h : ∀ B : ℕ, ∃ t ∈ T, ∃ n ∈ U t, B < n) :
    ∃ t ∈ T, (U t).Infinite := by
  have hi : (⋃ t ∈ (T : Set ℕ), U t).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun B => ?_
    obtain ⟨t, ht, n, hn, hB⟩ := h B
    exact ⟨n, Set.mem_biUnion (Finset.mem_coe.mpr ht) hn, hB⟩
  by_contra! hf
  exact hi (T.finite_toSet.biUnion fun t ht => hf t ht)

/-- Prefix sums of the tail of a generating set give an unbounded set with
all its positive differences in `A` and larger than the prescribed bound. -/
private theorem ip_prefixes {A : Set ℕ} (hA : IsIPSet A) (L : ℕ) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → L < y - x ∧ y - x ∈ A := by
  classical
  obtain ⟨M, hM, _, rfl⟩ := hA
  let F (i : ℕ) := (Finset.range i).filter fun m => m ∈ M ∧ L < m
  have mono : Monotone F := fun _ _ hij =>
    Finset.filter_subset_filter _ (Finset.range_mono hij)
  have smono : Monotone (fun i => (F i).sum id) := fun _ _ h =>
    Finset.sum_le_sum_of_subset (mono h)
  refine ⟨Set.range (fun i => (F i).sum id), ?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt fun B => ?_
    obtain ⟨m, hm, hm'⟩ := hM.exists_gt (max B L)
    have hmf : m ∈ F (m + 1) := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hm, (max_lt_iff.mp hm').2⟩
    exact ⟨_, ⟨m + 1, rfl⟩, (max_lt_iff.mp hm').1.trans_le
      (Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) hmf)⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hlt
    have hij : i ≤ j := le_of_not_gt fun h => hlt.not_ge (smono h.le)
    have he : (F j).sum id - (F i).sum id = (F j \ F i).sum id :=
      Nat.sub_eq_of_eq_add (Finset.sum_sdiff (f := id) (mono hij)).symm
    have hn : (F j \ F i).Nonempty := by
      by_contra! h
      rw [h, Finset.sum_empty] at he
      exact (Nat.sub_pos_of_lt hlt).ne' he
    have ht : ∀ m ∈ F j \ F i, m ∈ M ∧ L < m := fun m hm =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
    obtain ⟨m, hm⟩ := hn
    refine ⟨?_, F j \ F i, fun t h => (ht t h).1, ⟨m, hm⟩, he⟩
    rw [he]
    exact (ht m hm).2.trans_le (Finset.single_le_sum (f := id) (fun t _ => Nat.zero_le t) hm)

/-- For an IP set `A` and all `L`, `k` there is an admissible set of `k` natural numbers whose
positive differences lie in `A` and exceed `L`. -/
private theorem ip_shifts {A : Set ℕ} (hA : IsIPSet A) (L k : ℕ) :
    ∃ H : Finset ℕ, H.card = k ∧ IsAdmissibleFinset (H.map Nat.castEmbedding) ∧
      ∀ x ∈ H, ∀ y ∈ H, x < y → L < y - x ∧ y - x ∈ A := by
  obtain ⟨S, hinf, hdiff⟩ := ip_prefixes hA L
  let D := primorial k
  have hD : 0 < D := primorial_pos _
  have hmany : ∀ B : ℕ, ∃ t ∈ Finset.range D, ∃ n ∈ {n ∈ S | n ≡ t [MOD D]}, B < n := by
    intro B
    obtain ⟨n, hn, hnB⟩ := hinf.exists_gt B
    exact ⟨n % D, Finset.mem_range.mpr (Nat.mod_lt n hD), n, ⟨hn, (Nat.mod_modEq n D).symm⟩, hnB⟩
  obtain ⟨r, _, hrinf⟩ := infinite_cell _ (fun t => {n ∈ S | n ≡ t [MOD D]}) hmany
  obtain ⟨H, hsub, hcard⟩ := hrinf.exists_subset_card_eq k
  refine ⟨H, hcard, ?_, fun x hx y hy => hdiff x (hsub hx).1 y (hsub hy).1⟩
  rw [isAdmissibleFinset_iff_forall_prime_le_card, Finset.card_map, hcard]
  intro p hp hle
  have := Fact.mk hp
  refine ⟨r + 1, fun t ht => ?_⟩
  obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp ht
  have he : (h : ZMod p) = r := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    ((hsub hh).2.of_dvd (hp.dvd_primorial_iff.mpr hle))
  simp [he]

/-- For disjoint finite sets `H` and `T` of natural numbers there is a class `b` modulo some
`W > 0`, with every `b + h`, `h ∈ H`, prime to `W`, in which no `n + t`, `t ∈ T`, is prime once
`n > W`. -/
private theorem block_extras (H T : Finset ℕ) (hT : ∀ t ∈ T, t ∉ H) :
    ∃ W b : ℕ, 0 < W ∧ (∀ h ∈ H, Nat.Coprime (b + h) W) ∧
      ∀ n : ℕ, n ≡ b [MOD W] → W < n → ∀ t ∈ T, ¬(n + t).Prime := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, one_pos, fun _ _ => Nat.coprime_one_right _, by simp⟩
  | @insert t T _ ih =>
    obtain ⟨W, b, hW, hcop, hblock⟩ := ih fun u hu => hT u (Finset.mem_insert_of_mem hu)
    have ht : t ∉ H := hT t (Finset.mem_insert_self _ _)
    obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (W + t + H.sum id + 1)
    have hwp : W.Coprime p := (Nat.coprime_of_lt_prime hW.ne' (by omega) hp).symm
    obtain ⟨c, hcW, hcp⟩ := Nat.chineseRemainder hwp b (p - t)
    have hct : c + t ≡ 0 [MOD p] := by
      have h := hcp.add_right t
      rw [Nat.sub_add_cancel (show t ≤ p by omega)] at h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    have hWW : W ≤ W * p := Nat.le_mul_of_pos_right W hp.pos
    have hpp : p ≤ W * p := Nat.le_mul_of_pos_left p hW
    refine ⟨W * p, c, Nat.mul_pos hW hp.pos, ?_, ?_⟩
    · intro h hh
      refine Nat.Coprime.mul_right ?_ ?_
      · exact ((hcW.add_right h).gcd_eq).trans (hcop h hh)
      · apply Nat.Coprime.symm
        rw [hp.coprime_iff_not_dvd]
        intro hd
        have he : h ≡ t [MOD p] := Nat.ModEq.add_left_cancel' c
          ((Nat.modEq_zero_iff_dvd.mpr hd).trans hct.symm)
        have hle : h ≤ H.sum id := Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) hh
        exact ht ((he.eq_of_lt_of_lt (by omega) (by omega)) ▸ hh)
    · intro n hn hlarge u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · have hd : p ∣ n + u := Nat.modEq_zero_iff_dvd.mp
          (((hn.of_mul_left W).add_right u).trans hct)
        intro hprime
        have he := (Nat.dvd_prime_two_le hprime hp.two_le).mp hd
        omega
      · exact hblock n ((hn.of_mul_right p).trans hcW) (by omega) u hu

/-- The Maynard–Tao theorem in a residue class, for two primes and natural numbers. There is a `k`
such that, for every admissible set `H` of `k` natural numbers and every class `b` modulo `W > 0`
with all `b + h`, `h ∈ H`, prime to `W`, there are arbitrarily large `n ≡ b` modulo `W` with at
least two primes among the `n + h`. -/
private theorem exists_card_two_prime_shifts : ∃ k : ℕ, ∀ H : Finset ℕ, H.card = k →
    IsAdmissibleFinset (H.map Nat.castEmbedding) → ∀ W b : ℕ, 0 < W →
      (∀ h ∈ H, Nat.Coprime (b + h) W) → ∀ B : ℕ, ∃ n : ℕ, B < n ∧ n ≡ b [MOD W] ∧
        ∃ x ∈ H, ∃ z ∈ H, x < z ∧ (n + x).Prime ∧ (n + z).Prime := by
  obtain ⟨k, hk⟩ := PrimeClusters.maynard_tao_admissible_tuples_mod 2 le_rfl
  refine ⟨k, fun H hcard hadm W b hW hcop B => ?_⟩
  have hunit : ∀ t ∈ H.map Nat.castEmbedding, IsUnit ((b : ZMod W) + ((t : ℤ) : ZMod W)) := by
    intro t ht
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp ht
    simpa using (ZMod.isUnit_iff_coprime (b + h) W).mpr (hcop h hh)
  obtain ⟨n, ⟨hn, hcount⟩, hnB⟩ := (hk _ hadm (by rw [Finset.card_map, hcard]) W hW b
    hunit).exists_notMem_finset (Finset.Icc (-((H.sum id : ℕ) : ℤ)) B)
  obtain ⟨s, hs, t, ht, hne⟩ := Finset.one_lt_card.mp hcount
  obtain ⟨hs, hsp⟩ := Finset.mem_filter.mp hs
  obtain ⟨ht, htp⟩ := Finset.mem_filter.mp ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp ht
  simp only [Nat.castEmbedding_apply] at hsp htp hne
  have hle : x ≤ H.sum id := Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) hx
  have hpos := hsp.pos
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnB
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  rw [← Nat.cast_add, Int.toNat_natCast] at hsp htp
  refine ⟨n, by omega, (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hn), ?_⟩
  rcases lt_or_gt_of_ne (show x ≠ z by exact_mod_cast hne) with h | h
  · exact ⟨x, hx, z, hz, h, hsp, htp⟩
  · exact ⟨z, hz, x, hx, h, htp, hsp⟩

/-- Take the very next prime after the smaller of two prime shifts. -/
private theorem next_prime_shift (H : Finset ℕ) (n D : ℕ) (hD : ∀ h ∈ H, h ≤ D)
    (hblock : ∀ t ≤ D, (n + t).Prime → t ∈ H) {x z : ℕ} (hxH : x ∈ H) (hzH : z ∈ H) (hxz : x < z)
    (hxp : (n + x).Prime) (hzp : (n + z).Prime) :
    ∃ x ∈ H, ∃ y ∈ H, x < y ∧ ∃ j : ℕ,
      Nat.nth Nat.Prime j = n + x ∧ Nat.nth Nat.Prime (j + 1) = n + y := by
  obtain ⟨j, hj⟩ := Nat.subset_range_nth hxp
  change Nat.nth Nat.Prime j = n + x at hj
  let q := Nat.nth Nat.Prime (j + 1)
  have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hlow : n + x < q := by
    rw [← hj]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
  have hupp : q ≤ n + z := (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hzp).mpr
    (by rw [hj]; omega)
  have hzD := hD z hzH
  have he : q = n + (q - n) := by omega
  exact ⟨x, hxH, q - n, hblock _ (by omega) (he ▸ hq), by omega, j, hj, he⟩

/-- For some `k`, two elements of every admissible set of `k` natural numbers differ by a
de Polignac number. -/
private theorem recurring_gap : ∃ k : ℕ, ∀ H : Finset ℕ, H.card = k →
    IsAdmissibleFinset (H.map Nat.castEmbedding) →
      ∃ x ∈ H, ∃ y ∈ H, x < y ∧ IsDePolignacNumber (y - x) := by
  classical
  obtain ⟨k, hk⟩ := exists_card_two_prime_shifts
  refine ⟨k, fun H hH hadm => ?_⟩
  let D := H.sum id
  have hD : ∀ h ∈ H, h ≤ D := fun h hh =>
    Finset.single_le_sum (f := id) (fun t _ => Nat.zero_le t) hh
  let T := Finset.range (D + 1) \ H
  obtain ⟨W, b, hW, hcop, hblock⟩ := block_extras H T fun _ ht => (Finset.mem_sdiff.mp ht).2
  let G := (Finset.range (D + 1)).filter fun m => ∃ x ∈ H, ∃ y ∈ H, x < y ∧ y - x = m
  let U := fun m => {j : ℕ | Nat.nth Nat.Prime (j + 1) = Nat.nth Nat.Prime j + m}
  have hm : ∀ B, ∃ m ∈ G, ∃ j ∈ U m, B < j := by
    intro B
    obtain ⟨n, hnb, hn, u, hu, z, hz, huz, hup, hzp⟩ :=
      hk H hH hadm W b hW hcop (max W (Nat.nth Nat.Prime B))
    obtain ⟨hnW, hnB⟩ := max_lt_iff.mp hnb
    have hb : ∀ t ≤ D, (n + t).Prime → t ∈ H := by
      intro t ht hpr
      by_contra hnot
      exact hblock n hn hnW t (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩) hpr
    obtain ⟨x, hx, y, hy, hxy, j, hj, hj'⟩ := next_prime_shift H n D hD hb hu hz huz hup hzp
    have hyD := hD y hy
    refine ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      x, hx, y, hy, hxy, rfl⟩, j, ?_, ?_⟩
    · change Nat.nth Nat.Prime (j + 1) = Nat.nth Nat.Prime j + (y - x)
      omega
    · apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      change Nat.nth Nat.Prime B < Nat.nth Nat.Prime j
      omega
  obtain ⟨m, hmG, hrec⟩ := infinite_cell G U hm
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := (Finset.mem_filter.mp hmG).2
  exact ⟨x, hx, y, hy, hxy, hrec⟩

/--
Banks' theorem: every IP set of even natural numbers contains infinitely
many de Polignac numbers. In particular the de Polignac numbers meet every
IP set, i.e. they form an IP* set.

Source: William D. Banks, Consecutive primes and IP sets,
arXiv:2403.10637 (2024), abstract.
-/
theorem banks_de_polignac_ip :
    ∀ A : Set ℕ, IsIPSet A → (∀ a ∈ A, Even a) →
      Set.Infinite {m | m ∈ A ∧ IsDePolignacNumber m} := by
  intro A hA _
  obtain ⟨k, hk⟩ := recurring_gap
  refine Set.infinite_of_forall_exists_gt fun L => ?_
  obtain ⟨H, hH, hadm, hdiff⟩ := ip_shifts hA L k
  obtain ⟨x, hx, y, hy, hxy, hrec⟩ := hk H hH hadm
  obtain ⟨hlt, hmem⟩ := hdiff x hx y hy hxy
  exact ⟨y - x, ⟨hmem, hrec⟩, hlt⟩

end MathlibExt.NumberTheory.MailletLargenessWanted
