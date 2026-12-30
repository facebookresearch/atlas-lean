/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts

/-!
# Odd-divisor sum via distinct n-color partitions and signed partition counts

We prove that the sum of the odd divisors is the convolution of the total number of
parts over distinct `n`-color partitions with the signed partition counts. The proof
marks a distinguished colored part, cancels the signed counts over all partitions
against the distinct ones avoiding the marked color, and evaluates the remaining
signed divisor sum using the bijection `d ↦ 2 * d` from divisors with even quotient
to even divisors.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Corollary 9.
-/

namespace MetaMathlibExt

open Finset

private def colorsUpTo (m : ℕ) : Finset (ℕ × ℕ) := (nColorPartsUpTo m).toFinset

private theorem mem_colorsUpTo {m : ℕ} {c : ℕ × ℕ} :
    c ∈ colorsUpTo m ↔ 1 ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ m := by
  simp only [colorsUpTo, List.mem_toFinset, mem_nColorPartsUpTo]

private theorem sum_filter_card_comm (D : Finset (Multiset (ℕ × ℕ)))
    (C : Finset (ℕ × ℕ)) :
    (∑ s ∈ D, (C.filter fun c => c ∈ s).card) =
      ∑ c ∈ C, (D.filter fun s => c ∈ s).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

private theorem distinctTotal_eq_sum_colors (k m : ℕ) (hkm : k ≤ m) :
    ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card =
      ∑ c ∈ colorsUpTo m,
        (((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card := by
  calc
    _ = ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup),
        ((colorsUpTo m).filter fun c => c ∈ s).card := by
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨hsmem, hnd⟩ := mem_filter.mp hs
      obtain ⟨hvalid, hsum⟩ := (mem_nColorPartitions k s).mp hsmem
      rw [← Multiset.toFinset_card_of_nodup hnd]
      congr 1
      ext c
      simp only [mem_filter, Multiset.mem_toFinset]
      constructor
      · intro hc
        refine ⟨?_, hc⟩
        rw [mem_colorsUpTo]
        obtain ⟨hc1, hc2⟩ := hvalid c hc
        refine ⟨hc1, hc2, ?_⟩
        have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hc)
        exact hle.trans (hsum.le.trans hkm)
      · exact fun h => h.2
    _ = _ := sum_filter_card_comm _ _

private theorem card_mem_distinct_eq_card_not_mem (c : ℕ × ℕ)
    (hc : 1 ≤ c.2 ∧ c.2 ≤ c.1) (k : ℕ) (hk : c.1 ≤ k) :
    (((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card =
      (((nColorPartitions (k - c.1)).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card := by
  let insertPart : Multiset (ℕ × ℕ) ↪ Multiset (ℕ × ℕ) :=
    ⟨Multiset.cons c, fun _ _ => (Multiset.cons_inj_right c).mp⟩
  have h : ((nColorPartitions k).filter fun s => s.Nodup).filter (fun s => c ∈ s) =
      (((nColorPartitions (k - c.1)).filter fun s => s.Nodup).filter
        fun s => c ∉ s).map insertPart := by
    ext s
    simp only [mem_filter, mem_nColorPartitions, mem_map, insertPart]
    constructor
    · rintro ⟨⟨⟨hvalid, hsum⟩, hnd⟩, hmem⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons] at hvalid hsum hnd
      exact ⟨t, ⟨⟨⟨hvalid.2, by omega⟩, hnd.2⟩, hnd.1⟩, rfl⟩
    · rintro ⟨t, ⟨⟨⟨hvalid, hsum⟩, hnd⟩, habsent⟩, he⟩
      change c ::ₘ t = s at he
      subst s
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons, Multiset.mem_cons_self, and_true, hsum]
      exact ⟨⟨⟨hc, hvalid⟩, by omega⟩, habsent, hnd⟩
  rw [h, card_map]

private theorem card_mem_distinct_eq_zero (c : ℕ × ℕ) (k : ℕ) (hk : k < c.1) :
    (((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card = 0 := by
  rw [card_eq_zero]
  ext s
  simp only [mem_filter, notMem_empty]
  constructor
  · rintro ⟨⟨hsmem, -⟩, hmem⟩
    have hsum := ((mem_nColorPartitions k s).mp hsmem).2
    have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hmem)
    omega
  · exact fun h => h.elim

private theorem sum_marked_eq_sum_range (c : ℕ × ℕ) (hc : 1 ≤ c.2 ∧ c.2 ≤ c.1)
    (m : ℕ) (hcm : c.1 ≤ m) :
    ∑ k ∈ Icc 1 m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
        fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) =
      ∑ j ∈ range (m - c.1 + 1), ((((nColorPartitions j).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - c.1 - j), (-1 : ℤ) ^ s.card) := by
  obtain ⟨hc1, hc2⟩ := hc
  have hsub : ∑ k ∈ (Icc 1 m).filter (fun k => c.1 ≤ k),
      ((((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) =
      ∑ k ∈ Icc 1 m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
        fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) :=
    sum_subset (filter_subset _ _) (fun k hkIcc hk => by
      have hlt : k < c.1 :=
        lt_of_not_ge (fun h => hk (mem_filter.mpr ⟨hkIcc, h⟩))
      rw [card_mem_distinct_eq_zero c k hlt, Nat.cast_zero, zero_mul])
  have hfilter : (Icc 1 m).filter (fun k => c.1 ≤ k) = Icc c.1 m := by
    ext k
    simp only [mem_filter, mem_Icc]
    omega
  have hIco : Icc c.1 m = Ico c.1 (m + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [← hsub, hfilter, hIco, sum_Ico_eq_sum_range]
  have hlen : m + 1 - c.1 = m - c.1 + 1 := by omega
  rw [hlen]
  refine sum_congr rfl fun j _ => ?_
  rw [card_mem_distinct_eq_card_not_mem c ⟨hc1, hc2⟩ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  have hidx : m - (c.1 + j) = m - c.1 - j := by omega
  rw [hidx]

private theorem coe_le_of_mem_powerset_erase {u : Multiset (ℕ × ℕ)}
    {T : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    (hT : T ∈ (u.toFinset.erase c).powerset) : T.val ≤ u :=
  (Multiset.le_iff_subset T.nodup).mpr fun _ hx =>
    Multiset.mem_toFinset.mp (mem_erase.mp (mem_powerset.mp hT hx)).2

private theorem sum_powerset_neg_one_pow (S : Finset (ℕ × ℕ)) (n : ℕ)
    (hle : S.card ≤ n) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (n - T.card) =
      if S = ∅ then (-1 : ℤ) ^ n else 0 := by
  have hexp : ∀ T ∈ S.powerset,
      (-1 : ℤ) ^ (n - T.card) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card := by
    intro T hT
    have hTS : T.card ≤ S.card := card_le_card (mem_powerset.mp hT)
    have hle' : T.card ≤ n := hTS.trans hle
    have h1 : (-1 : ℤ) ^ (n - T.card) * (-1 : ℤ) ^ T.card = (-1 : ℤ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hle']
    have hsq : (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have h2 : ((-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card) * (-1 : ℤ) ^ T.card =
        (-1 : ℤ) ^ n := by
      rw [mul_assoc, hsq, mul_one]
    exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) (h1.trans h2.symm)
  rw [sum_congr rfl hexp, ← mul_sum, Finset.sum_powerset_neg_one_pow_card]
  by_cases hS : S = ∅ <;> simp [hS]

private theorem erase_eq_empty_iff_forall_eq (u : Multiset (ℕ × ℕ)) (c : ℕ × ℕ) :
    (u.toFinset.erase c = ∅) ↔ (∀ x ∈ u, x = c) := by
  constructor
  · intro he x hx
    by_contra hne
    have hmem : x ∈ u.toFinset.erase c :=
      mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr hx⟩
    rw [he] at hmem
    exact absurd hmem (notMem_empty x)
  · intro h
    ext x
    simp only [mem_erase, Multiset.mem_toFinset, notMem_empty]
    exact iff_false_intro (fun hcon => hcon.1 (h x hcon.2))

private theorem sum_signed_cancel (c : ℕ × ℕ) (hc : 1 ≤ c.2 ∧ c.2 ≤ c.1)
    (N : ℕ) :
    ∑ j ∈ range (N + 1), ((((nColorPartitions j).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (N - j), (-1 : ℤ) ^ s.card) =
      if c.1 ∣ N then (-1 : ℤ) ^ (N / c.1) else 0 := by
  have hexpand : ∑ j ∈ range (N + 1), ((((nColorPartitions j).filter
          fun s => s.Nodup).filter fun s => c ∉ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (N - j), (-1 : ℤ) ^ s.card) =
      ∑ a ∈ (range (N + 1)).sigma (fun j =>
        ((((nColorPartitions j).filter fun s => s.Nodup).filter
          fun s => c ∉ s).sigma fun _ => nColorPartitions (N - j))),
        (-1 : ℤ) ^ (a.2.2.card) := by
    simp only [sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hbij : ∑ a ∈ (range (N + 1)).sigma (fun j =>
        ((((nColorPartitions j).filter fun s => s.Nodup).filter
          fun s => c ∉ s).sigma fun _ => nColorPartitions (N - j))),
        (-1 : ℤ) ^ (a.2.2.card) =
      ∑ b ∈ (nColorPartitions N).sigma (fun u => (u.toFinset.erase c).powerset),
        (-1 : ℤ) ^ (b.1.card - b.2.card) := by
    refine sum_nbij' (fun a => ⟨a.2.1 + a.2.2, a.2.1.toFinset⟩)
      (fun b => ⟨(b.2.val.map Prod.fst).sum, b.2.val, b.1 - b.2.val⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨j, t, s⟩ := a
      simp only [mem_sigma, mem_filter] at ha ⊢
      obtain ⟨hj, ⟨⟨⟨htP, hnd⟩, hcnt⟩, hsP⟩⟩ := ha
      refine ⟨?_, mem_powerset.mpr ?_⟩
      · refine (mem_nColorPartitions N _).mpr ⟨?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_add.mp hx with hxt | hxs
          · exact ((mem_nColorPartitions j t).mp htP).1 x hxt
          · exact ((mem_nColorPartitions (N - j) s).mp hsP).1 x hxs
        · have htsum := ((mem_nColorPartitions j t).mp htP).2
          have hssum := ((mem_nColorPartitions (N - j) s).mp hsP).2
          have hjN : j ≤ N := by
            have hlt := mem_range.mp hj
            omega
          rw [Multiset.map_add, Multiset.sum_add, htsum, hssum,
            Nat.add_sub_cancel' hjN]
      · intro x hx
        have hxt : x ∈ t := Multiset.mem_toFinset.mp hx
        have hsub : x ∈ (t + s).toFinset :=
          Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl hxt))
        refine mem_erase.mpr ⟨?_, hsub⟩
        intro heq
        exact hcnt (heq ▸ hxt)
    · intro b hb
      obtain ⟨u, T⟩ := b
      simp only [mem_sigma] at hb ⊢
      obtain ⟨huP, hT⟩ := hb
      have husum := ((mem_nColorPartitions N u).mp huP).2
      have huvalid := ((mem_nColorPartitions N u).mp huP).1
      have hTle : T.val ≤ u := coe_le_of_mem_powerset_erase hT
      have hsplit : u - T.val + T.val = u := Multiset.sub_add_cancel hTle
      have hsize : ((u - T.val).map Prod.fst).sum + (T.val.map Prod.fst).sum = N := by
        have hcon := congrArg (fun v : Multiset (ℕ × ℕ) => (v.map Prod.fst).sum)
          hsplit
        simpa [Multiset.map_add, Multiset.sum_add, husum] using hcon
      simp only [mem_filter] at ⊢
      refine ⟨?_, ⟨⟨?_, T.nodup⟩, ?_⟩, ?_⟩
      · rw [mem_range]
        omega
      · refine (mem_nColorPartitions _ _).mpr ⟨?_, rfl⟩
        intro x hx
        have hxT : x ∈ T := hx
        have hxE : x ∈ u.toFinset.erase c := mem_powerset.mp hT hxT
        have hxu : x ∈ u := Multiset.mem_toFinset.mp (mem_erase.mp hxE).2
        exact huvalid x hxu
      · intro hcon
        have hxT : c ∈ T := hcon
        have hxE := mem_powerset.mp hT hxT
        exact (mem_erase.mp hxE).1 rfl
      · refine (mem_nColorPartitions _ _).mpr ⟨?_, by omega⟩
        intro x hx
        exact huvalid x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    · intro a ha
      obtain ⟨j, t, s⟩ := a
      simp only [mem_sigma, mem_filter] at ha
      obtain ⟨hj, ⟨⟨⟨htP, hnd⟩, hcnt⟩, hsP⟩⟩ := ha
      have htsum := ((mem_nColorPartitions j t).mp htP).2
      have hcoe : t.toFinset.val = t :=
        (congrArg Finset.val (Multiset.toFinset_eq hnd)).symm
      have hsub : t + s - t.toFinset.val = s := by
        rw [hcoe, add_comm t s, Multiset.add_sub_cancel_right]
      rw [hsub, hcoe, htsum]
    · intro b hb
      obtain ⟨u, T⟩ := b
      simp only [mem_sigma] at hb
      obtain ⟨huP, hT⟩ := hb
      have hTle : T.val ≤ u := coe_le_of_mem_powerset_erase hT
      have hadd : T.val + (u - T.val) = u := by
        rw [add_comm]
        exact Multiset.sub_add_cancel hTle
      have hfin : (T.val.toFinset) = T := by
        ext x
        simp only [Multiset.mem_toFinset, Finset.mem_val]
      rw [hadd, hfin]
    · intro a ha
      obtain ⟨j, t, s⟩ := a
      simp only [mem_sigma, mem_filter] at ha
      obtain ⟨hj, ⟨⟨⟨htP, hnd⟩, hcnt⟩, hsP⟩⟩ := ha
      have hexp : (t + s).card - (t.toFinset).card = s.card := by
        rw [Multiset.card_add, Multiset.toFinset_card_of_nodup hnd,
          Nat.add_sub_cancel_left]
      rw [hexp]
  have hinner : ∀ u ∈ nColorPartitions N,
      (∑ T ∈ (u.toFinset.erase c).powerset, (-1 : ℤ) ^ (u.card - T.card)) =
        (if u.toFinset.erase c = ∅ then (-1 : ℤ) ^ u.card else 0) := by
    intro u _
    refine sum_powerset_neg_one_pow _ _ ?_
    refine (card_le_card (fun x hx => (mem_erase.mp hx).2)).trans
      (Multiset.toFinset_card_le _)
  have hfiber : ∑ u ∈ (nColorPartitions N).filter
        (fun u => u.toFinset.erase c = ∅), (-1 : ℤ) ^ u.card =
      ∑ i ∈ (range (N + 1)).filter (fun i => i * c.1 = N), (-1 : ℤ) ^ i := by
    refine sum_bij (fun u _ => u.card) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨huP, huE⟩ := mem_filter.mp hu
      have hall : ∀ x ∈ u, x = c :=
        (erase_eq_empty_iff_forall_eq u c).mp huE
      have hrep : u = Multiset.replicate u.card c :=
        Multiset.eq_replicate_of_mem hall
      have hsize := ((mem_nColorPartitions N u).mp huP).2
      have hmul : u.card * c.1 = N := by
        have hrep' : ((Multiset.replicate u.card c).map Prod.fst).sum =
            u.card * c.1 := by
          simp [Multiset.map_replicate, Multiset.sum_replicate]
        rw [← hrep] at hrep'
        rw [← hrep', hsize]
      refine mem_filter.mpr ⟨?_, hmul⟩
      rw [mem_range]
      have hle : u.card ≤ N := by
        rw [← hmul]
        exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le hc.1 hc.2)
      omega
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨hu1P, hu1E⟩ := mem_filter.mp hu1
      obtain ⟨hu2P, hu2E⟩ := mem_filter.mp hu2
      have h1 : u1 = Multiset.replicate u1.card c :=
        Multiset.eq_replicate_of_mem
          ((erase_eq_empty_iff_forall_eq u1 c).mp hu1E)
      have h2 : u2 = Multiset.replicate u2.card c :=
        Multiset.eq_replicate_of_mem
          ((erase_eq_empty_iff_forall_eq u2 c).mp hu2E)
      rw [h1, h2, heq]
    · intro i hi
      obtain ⟨hiR, hii⟩ := mem_filter.mp hi
      have hP : Multiset.replicate i c ∈ nColorPartitions N := by
        refine (mem_nColorPartitions N _).mpr ⟨?_, ?_⟩
        · intro x hx
          rw [Multiset.eq_of_mem_replicate hx]
          exact hc
        · simp [Multiset.map_replicate, Multiset.sum_replicate, hii]
      refine ⟨Multiset.replicate i c, mem_filter.mpr ⟨hP, ?_⟩, ?_⟩
      · exact (erase_eq_empty_iff_forall_eq _ c).mpr
          (fun x hx => Multiset.eq_of_mem_replicate hx)
      · exact Multiset.card_replicate i c
    · intro u hu
      rfl
  have hfinal : ∑ i ∈ (range (N + 1)).filter (fun i => i * c.1 = N),
        (-1 : ℤ) ^ i =
      if c.1 ∣ N then (-1 : ℤ) ^ (N / c.1) else 0 := by
    have hqpos : 0 < c.1 := lt_of_lt_of_le hc.1 hc.2
    by_cases hdvd : c.1 ∣ N
    · rw [ite_eq_left hdvd]
      have hsing : (range (N + 1)).filter (fun i => i * c.1 = N) = {N / c.1} := by
        ext i
        simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hlt, hii⟩
          have h1 : i * c.1 / c.1 = i := Nat.mul_div_cancel i hqpos
          rw [hii] at h1
          exact h1.symm
        · rintro rfl
          refine ⟨?_, Nat.div_mul_cancel hdvd⟩
          have hle := Nat.div_le_self N c.1
          omega
      rw [hsing, sum_singleton]
    · rw [ite_eq_right hdvd]
      have hempty : (range (N + 1)).filter (fun i => i * c.1 = N) = ∅ := by
        ext i
        simp only [mem_filter, mem_range, notMem_empty]
        exact iff_false_intro (fun h =>
          hdvd ⟨i, by rw [mul_comm c.1 i]; exact h.2.symm⟩)
      rw [hempty, sum_empty]
  calc
    _ = ∑ u ∈ nColorPartitions N,
        ∑ T ∈ (u.toFinset.erase c).powerset, (-1 : ℤ) ^ (u.card - T.card) := by
      rw [hexpand, hbij, sum_sigma]
    _ = ∑ u ∈ (nColorPartitions N).filter (fun u => u.toFinset.erase c = ∅),
        (-1 : ℤ) ^ u.card := by
      rw [sum_congr rfl hinner, ← Finset.sum_filter]
    _ = _ := hfiber.trans hfinal

private theorem sum_colorsUpTo_eq (m : ℕ) (F : ℕ → ℤ) :
    ∑ c ∈ colorsUpTo m, F c.1 = ∑ q ∈ Icc 1 m, (q : ℤ) * F q := by
  have hbij : ∑ c ∈ colorsUpTo m, F c.1 =
      ∑ a ∈ (Icc 1 m).sigma (fun q => Icc 1 q), F a.1 := by
    refine sum_nbij' (fun c => ⟨c.1, c.2⟩) (fun a => (a.1, a.2)) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_colorsUpTo] at hc
      obtain ⟨hc1, hc2, hcm⟩ := hc
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hc1.trans hc2, hcm⟩,
        mem_Icc.mpr ⟨hc1, hc2⟩⟩
    · intro a ha
      obtain ⟨q, j⟩ := a
      simp only [mem_sigma, mem_Icc] at ha
      obtain ⟨⟨hq1, hqm⟩, hj1, hjq⟩ := ha
      rw [mem_colorsUpTo]
      exact ⟨hj1, hjq, hqm⟩
    · intro c hc
      rfl
    · intro a ha
      obtain ⟨q, j⟩ := a
      rfl
    · intro c hc
      rfl
  rw [hbij, sum_sigma]
  refine sum_congr rfl fun q _ => ?_
  have hred : ∀ s ∈ Icc 1 q, F (⟨q, s⟩ : Sigma fun _ : ℕ => ℕ).1 = F q :=
    fun s _ => rfl
  rw [sum_congr rfl hred, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

private theorem ledger_eq (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m) :
    (if q ∣ m - q then (-1 : ℤ) ^ ((m - q) / q) else 0) =
      (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0) := by
  have hm1 : 1 ≤ m := hq1.trans hqm
  have hqpos : 0 < q := hq1
  have hiff : q ∣ m - q ↔ q ∣ m := by
    constructor
    · intro h
      have h2 := Nat.dvd_add h (dvd_refl q)
      rwa [Nat.sub_add_cancel hqm] at h2
    · intro h
      exact Nat.dvd_sub h (dvd_refl q)
  by_cases hd : q ∣ m
  · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
    obtain ⟨b, hb⟩ := hd
    have hdiv1 : m / q = b := Nat.div_eq_of_eq_mul_right hqpos hb
    have hsub : m - q = q * (b - 1) := by
      cases b with
      | zero => simp [hb]
      | succ b' => simp [hb, Nat.mul_succ]
    have hdiv2 : (m - q) / q = b - 1 :=
      Nat.div_eq_of_eq_mul_right hqpos hsub
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hb; omega)
    have heq : b - 1 + 2 = b + 1 := by omega
    have h2 : (-1 : ℤ) ^ (2 : ℕ) = 1 := by norm_num
    rw [hdiv2, hdiv1, ← heq, pow_add, h2, mul_one]
  · rw [ite_eq_right (fun h => hd (hiff.mp h)), ite_eq_right hd]

private theorem sum_ledger_eq_sigmaOdd : ∀ (m : ℕ), 1 ≤ m →
    (∑ q ∈ Icc 1 m, (q : ℤ) * (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0)) =
      (sigmaOdd m : ℤ) := by
  intro m hm
  have hdiv : (Icc 1 m).filter (· ∣ m) = m.divisors := rfl
  -- A divisor contributes its negative exactly when its double is also a divisor.
  have hdouble (d : ℕ) : d ∈ m.divisors.filter (fun q => Even (m / q)) ↔
      2 * d ∈ m.divisors := by
    simp only [mem_filter, Nat.mem_divisors, and_iff_left (Nat.one_le_iff_ne_zero.mp hm),
      even_iff_two_dvd, Nat.mul_comm 2 d]
    rw [and_congr_right fun hd => Nat.dvd_div_iff_mul_dvd hd]
    exact and_iff_right_of_imp dvd_of_mul_right_dvd
  -- Doubling sends the correction terms bijectively to the even divisors.
  have hpair : (∑ d ∈ m.divisors with Even (m / d), (2 : ℤ) * d) =
      ∑ e ∈ m.divisors with Even e, (e : ℤ) := by
    refine sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_
    · exact fun d hd => mem_filter.mpr ⟨(hdouble d).mp hd, even_two_mul d⟩
    · intro e he
      obtain ⟨he, h2⟩ := mem_filter.mp he
      rwa [hdouble, Nat.mul_div_cancel' (even_iff_two_dvd.mp h2)]
    · exact fun d _ => Nat.mul_div_cancel_left d (by decide)
    · exact fun e he => Nat.mul_div_cancel' (even_iff_two_dvd.mp (mem_filter.mp he).2)
    · intro d _
      simp
  have hsplit := sum_filter_add_sum_filter_not m.divisors Odd (fun d => (d : ℤ))
  simp only [Nat.not_odd_iff_even, ← hpair] at hsplit
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, hdiv, sigmaOdd_eq_sum_odd_divisors, Nat.cast_sum,
    eq_sub_of_add_eq hsplit, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : Even (m / d)
  · rw [ite_eq_left h, pow_succ, h.neg_one_pow]
    ring
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).add_one.neg_one_pow, mul_one, sub_zero]

/-- **Odd-divisor sum via distinct $n$-color partitions and signed partition counts.** For
$r \ge 0$ let $C_o(D, r)$ (resp. $C_e(D, r)$) be the total number of parts over the $n$-color
partitions of $r$ into an odd (resp. even) number of distinct colored parts, and let
$C_{e-o}(r) = \sum_\lambda (-1)^{\ell(\lambda)}$, the sum running over all $n$-color partitions
$\lambda$ of $r$, where $\ell(\lambda)$ is the number of parts of $\lambda$ counted with
multiplicity. Then for every $m \ge 1$,
$$\sigma_{\mathrm{odd}}(m) =
\sum_{k=1}^{m} \bigl(C_o(D, k) + C_e(D, k)\bigr)\, C_{e-o}(m-k),$$
where $\sigma_{\mathrm{odd}}(m)$ is the sum of the odd divisors of $m$.

This is the reading given by the paper's derivation from Theorem 8 and Eq. (3). As printed,
with the number $C(D, k)$ of $n$-color partitions of $k$ into distinct colored parts in place
of $C_o(D, k) + C_e(D, k)$, it fails at $m = 3$: $\sigma_{\mathrm{odd}}(3) = 4$, but
$\sum_{k=1}^{3} C(D, k)\, C_{e-o}(3-k) = 1 \cdot (-1) + 2 \cdot (-1) + 5 \cdot 1 = 2$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 9 (`integers-2025-A94-cor-9`). -/
public theorem sigmaOdd_eq_sum_nColor_distinctTotalParts_mul_signed (m : ℕ) (hm : 1 ≤ m) :
    (sigmaOdd m : ℤ) =
      ∑ k ∈ Finset.Icc 1 m,
        (((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card) +
            ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℤ) *
          ∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card
    := by
  have hmerge : ∀ k : ℕ,
      (∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card) +
        ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card =
        ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card := by
    intro k
    have h := Finset.sum_filter_add_sum_filter_not
      ((nColorPartitions k).filter fun s => s.Nodup) (fun s => Odd s.card)
      Multiset.card
    simpa only [Finset.filter_filter, Nat.not_odd_iff_even] using h
  have hA : ∀ k ∈ Icc 1 m,
      ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card : ℕ) : ℤ) =
        ∑ c ∈ colorsUpTo m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) := by
    intro k hk
    have hkm : k ≤ m := (mem_Icc.mp hk).2
    rw [distinctTotal_eq_sum_colors k m hkm, Nat.cast_sum]
  have hC : ∀ c ∈ colorsUpTo m,
      (∑ k ∈ Icc 1 m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card)) =
        (if c.1 ∣ m then (-1 : ℤ) ^ (m / c.1 + 1) else 0) := by
    intro c hc
    obtain ⟨hc1, hc2, hcm⟩ := mem_colorsUpTo.mp hc
    rw [sum_marked_eq_sum_range c ⟨hc1, hc2⟩ m hcm,
      sum_signed_cancel c ⟨hc1, hc2⟩ (m - c.1)]
    exact ledger_eq m c.1 (hc1.trans hc2) hcm
  calc (sigmaOdd m : ℤ)
      = ∑ q ∈ Icc 1 m, (q : ℤ) * (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0) :=
        (sum_ledger_eq_sigmaOdd m hm).symm
    _ = ∑ c ∈ colorsUpTo m,
        (if c.1 ∣ m then (-1 : ℤ) ^ (m / c.1 + 1) else 0) :=
        (sum_colorsUpTo_eq m
          (fun q => if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0)).symm
    _ = ∑ c ∈ colorsUpTo m, ∑ k ∈ Icc 1 m,
        ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) *
          (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) :=
        sum_congr rfl (fun c hc => (hC c hc).symm)
    _ = ∑ k ∈ Icc 1 m, ∑ c ∈ colorsUpTo m,
        ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) *
          (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) :=
        sum_comm
    _ = ∑ k ∈ Icc 1 m,
        ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card : ℕ) : ℤ) *
          (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) := by
        refine sum_congr rfl fun k hk => ?_
        rw [hA k hk, Finset.sum_mul]
    _ = _ := by
        refine sum_congr rfl fun k _ => ?_
        rw [hmerge k]

end MetaMathlibExt
