/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions

/-!
# Lee's two forms of double-perfect partitions

The theorem states the two forms for double-perfect partitions of order one and total at least four.
The proof classifies perfect partitions by ordered factorizations into factors at least two.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  Article A109, Corollary 1 with displays (5), (6).
* P. A. MacMahon, *The theory of perfect partitions and the compositions of multipartite
  numbers*, Messenger of Mathematics 20 (1891), pp. 103–119.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem map_div_mul_cancel (t : Multiset ℕ) (q : ℕ) (h : ∀ x ∈ t, q ∣ x) :
    Multiset.map (q * ·) (Multiset.map (· / q) t) = t := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' t]
  refine Multiset.map_congr rfl fun x hx => ?_
  change q * (x / q) = x
  exact Nat.mul_div_cancel' (h x hx)

private theorem sum_map_div (t : Multiset ℕ) (q : ℕ) (h : ∀ x ∈ t, q ∣ x) :
    t.sum = q * (Multiset.map (· / q) t).sum := by
  conv_lhs => rw [← map_div_mul_cancel t q h]
  rw [Multiset.sum_map_mul_left, Multiset.map_id']

private theorem sum_eq_count_one_add_mul (s : Multiset ℕ) (q : ℕ)
    (h : ∀ y ∈ s, y = 1 ∨ q ∣ y) :
    ∃ e : ℕ, s.sum = s.count 1 + q * e := by
  have hdiv : ∀ x ∈ s.filter (· ≠ 1), q ∣ x := fun x hx =>
    (h x (Multiset.mem_of_le (Multiset.filter_le _ _) hx)).resolve_left
      (Multiset.mem_filter.mp hx).2
  refine ⟨(Multiset.map (· / q) (s.filter (· ≠ 1))).sum, ?_⟩
  have hsum := sum_map_div _ q hdiv
  conv_lhs => rw [← Multiset.filter_add_not (· = 1) s]
  rw [Multiset.sum_add, Multiset.filter_eq', Multiset.sum_replicate,
    Nat.nsmul_eq_mul, mul_one, hsum]

private theorem count_one_eq_zero_of_sum (s : Multiset ℕ) (q c : ℕ) (hc : c < q)
    (hle : s.count 1 ≤ c) (h : ∀ y ∈ s, y = 1 ∨ q ∣ y) (hdvd : q ∣ s.sum) :
    s.count 1 = 0 := by
  obtain ⟨e, he⟩ := sum_eq_count_one_add_mul s q h
  have hdvd' : q ∣ s.count 1 + q * e := by
    rw [← he]
    exact hdvd
  rw [add_comm] at hdvd'
  have hq : q ∣ s.count 1 := (Nat.dvd_add_right (dvd_mul_right q e)).mp hdvd'
  by_contra hne
  have hpos : 0 < s.count 1 := Nat.pos_of_ne_zero hne
  have hle' := Nat.le_of_dvd hpos hq
  omega

-- Every perfect partition of `n` is MacMahon's partition of an ordered factorization of `n + 1`
-- into factors at least `2` (the surjectivity of MacMahon's bijection, display (1) of Munagi's
-- paper).
theorem exists_factorization_of_perfect : ∀ (n : ℕ) (β : Multiset ℕ),
    IsPerfectPartition n β →
    ∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ as.prod = n + 1 ∧
      perfectPartitionOfFactorization as = β := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hβ
    have huniq : ∀ k ≤ n, ∃! s : Multiset ℕ, s ≤ β ∧ s.sum = k :=
      (isPerfectPartition_iff_existsUnique.mp hβ).2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hβ0 : β = 0 := by
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have h1 := hβ.1 a ha
        have h2 := Multiset.sum_eq_zero_iff.mp hβ.2.1 a ha
        omega
      exact ⟨[], by simp, rfl, hβ0.symm⟩
    · have h1mem : 1 ∈ β := by
        obtain ⟨s, ⟨hsβ, hssum⟩, -⟩ := huniq 1 (by omega)
        have hsne : s ≠ 0 := by
          rintro rfl
          simp at hssum
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hsne
        have hale := Multiset.le_sum_of_mem ha
        have hage := hβ.1 a (Multiset.mem_of_le hsβ ha)
        have ha1 : a = 1 := by omega
        have haβ := Multiset.mem_of_le hsβ ha
        simpa [ha1] using haβ
      have hc : 1 ≤ β.count 1 := Multiset.count_pos.mpr h1mem
      set q := β.count 1 + 1 with hq
      have hq2 : 2 ≤ q := by omega
      have hge : ∀ x ∈ β, x ≠ 1 → q ≤ x := by
        intro x hxβ hx1
        by_contra hlt
        have hxn : x ≤ n := (hβ.2.1 ▸ Multiset.le_sum_of_mem hxβ)
        have hle_rep : Multiset.replicate x 1 ≤ β :=
          Multiset.le_count_iff_replicate_le.mp (by omega)
        have hne : ({x} : Multiset ℕ) ≠ Multiset.replicate x 1 := by
          intro hcon
          have hmem : x ∈ Multiset.replicate x 1 := by
            rw [← hcon]
            exact Multiset.mem_singleton_self x
          rw [Multiset.mem_replicate] at hmem
          exact hx1 hmem.2
        exact hne ((huniq x hxn).unique ⟨Multiset.singleton_le.mpr hxβ,
          Multiset.sum_singleton x⟩ ⟨hle_rep, by simp⟩)
      have hdiv : ∀ x ∈ β, x ≠ 1 → q ∣ x := by
        intro x
        induction x using Nat.strong_induction_on with
        | _ x ihx =>
          intro hxβ hx1
          have hxq : q ≤ x := hge x hxβ hx1
          by_contra hndvd
          have hs0 : x % q ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
          have hmod : x % q < q := Nat.mod_lt x (by omega)
          have hs1 : 1 ≤ x % q := Nat.pos_of_ne_zero hs0
          have hdiv_add : q * (x / q) + x % q = x := Nat.div_add_mod x q
          have ht1 : 1 ≤ x / q := by
            rcases Nat.eq_zero_or_pos (x / q) with h0 | hpos
            · rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv_add
              omega
            · exact hpos
          have hqlt : q * (x / q) < x := by omega
          have hqt_mem : q * (x / q) ≤ n := by
            have hxle : x ≤ n := (hβ.2.1 ▸ Multiset.le_sum_of_mem hxβ)
            omega
          obtain ⟨w, ⟨hwβ, hwsum⟩, -⟩ := huniq (q * (x / q)) hqt_mem
          have hparts : ∀ y ∈ w, y = 1 ∨ q ∣ y := by
            intro y hy
            have hyβ := Multiset.mem_of_le hwβ hy
            have hylt : y < x := by
              have h1 := Multiset.le_sum_of_mem hy
              omega
            rcases eq_or_ne y 1 with rfl | hy1
            · exact Or.inl rfl
            · exact Or.inr (ihx y hylt hyβ hy1)
          have hwle : w.count 1 ≤ β.count 1 := Multiset.le_iff_count.mp hwβ 1
          have hwcount : w.count 1 = 0 :=
            count_one_eq_zero_of_sum w q (β.count 1) (by omega) hwle hparts ⟨x / q, hwsum⟩
          have hsle : x % q ≤ β.count 1 := by omega
          have hsub : w + Multiset.replicate (x % q) 1 ≤ β := by
            rw [Multiset.le_iff_count]
            intro a
            rw [Multiset.count_add]
            by_cases ha : a = 1
            · subst ha
              rw [Multiset.count_replicate_self, hwcount, Nat.zero_add]
              exact hsle
            · rw [Multiset.count_replicate, ite_eq_right (Ne.symm ha), Nat.add_zero]
              exact Multiset.le_iff_count.mp hwβ a
          have hsum2 : (w + Multiset.replicate (x % q) 1).sum = x := by
            rw [Multiset.sum_add, hwsum, Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_one]
            exact hdiv_add
          have hne2 : ({x} : Multiset ℕ) ≠ w + Multiset.replicate (x % q) 1 := by
            intro hcon
            have hcard := congrArg Multiset.card hcon
            rw [Multiset.card_singleton, Multiset.card_add, Multiset.card_replicate] at hcard
            have hwcard : w.card = 0 := by omega
            have hw0 : w = 0 := Multiset.card_eq_zero.mp hwcard
            rw [hw0, Multiset.sum_zero] at hwsum
            have hdisj := Nat.mul_eq_zero.mp hwsum.symm
            omega
          have hxle : x ≤ n := (hβ.2.1 ▸ Multiset.le_sum_of_mem hxβ)
          exact hne2 ((huniq x hxle).unique
            ⟨Multiset.singleton_le.mpr hxβ, Multiset.sum_singleton x⟩ ⟨hsub, hsum2⟩)
      have hβdecomp : β = Multiset.replicate (β.count 1) 1 + β.filter (· ≠ 1) := by
        have h := Multiset.filter_add_not (· = 1) β
        rw [Multiset.filter_eq'] at h
        exact h.symm
      set γ := β.filter (· ≠ 1) with hγ
      have hγsum : γ.sum + β.count 1 = n := by
        have h := congrArg Multiset.sum hβdecomp
        rw [Multiset.sum_add, Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_one] at h
        have hsum := hβ.2.1
        omega
      have hγmem : ∀ y ∈ γ, y ≠ 1 ∧ y ∈ β ∧ q ∣ y := by
        intro y hy
        rw [hγ] at hy
        obtain ⟨hyβ, hy1⟩ := Multiset.mem_filter.mp hy
        exact ⟨hy1, hyβ, hdiv y hyβ hy1⟩
      have hδsum : (Multiset.map (· / q) γ).sum < n := by
        have hγeq := sum_map_div γ q (fun x hx => (hγmem x hx).2.2)
        have hle : (Multiset.map (· / q) γ).sum ≤ γ.sum := by
          rw [hγeq]
          calc (Multiset.map (· / q) γ).sum = 1 * (Multiset.map (· / q) γ).sum :=
                (Nat.one_mul _).symm
            _ ≤ q * (Multiset.map (· / q) γ).sum := Nat.mul_le_mul_right _ (by omega)
        omega
      have hδuniq : ∀ k ≤ (Multiset.map (· / q) γ).sum,
          ∃! s : Multiset ℕ, s ≤ Multiset.map (· / q) γ ∧ s.sum = k := by
        intro k hk
        have hqk : q * k ≤ n := by
          have hγeq := sum_map_div γ q (fun x hx => (hγmem x hx).2.2)
          have h1 : q * k ≤ q * (Multiset.map (· / q) γ).sum := Nat.mul_le_mul_left _ hk
          omega
        obtain ⟨u, ⟨huβ, huqk⟩, huuniq⟩ := huniq (q * k) hqk
        have hu_parts : ∀ y ∈ u, y = 1 ∨ q ∣ y := by
          intro y hy
          have hyβ := Multiset.mem_of_le huβ hy
          rcases eq_or_ne y 1 with rfl | hy1
          · exact Or.inl rfl
          · exact Or.inr (hdiv y hyβ hy1)
        have hu_count : u.count 1 = 0 :=
          count_one_eq_zero_of_sum u q (β.count 1) (by omega)
            (Multiset.le_iff_count.mp huβ 1) hu_parts ⟨k, huqk⟩
        have hu_notmem : 1 ∉ u := by
          intro hmem
          have hpos := Multiset.count_pos.mpr hmem
          omega
        have hu_div : ∀ y ∈ u, q ∣ y := by
          intro y hy
          rcases hu_parts y hy with rfl | hd
          · exact absurd hy hu_notmem
          · exact hd
        have huγ : u ≤ γ := by
          rw [Multiset.le_iff_count]
          intro a
          by_cases ha : a = 1
          · subst ha
            rw [hu_count]
            exact Nat.zero_le _
          · have hβcount : β.count a = γ.count a := by
              rw [hβdecomp, Multiset.count_add, Multiset.count_replicate,
                ite_eq_right (Ne.symm ha), Nat.zero_add]
            have h1 := Multiset.le_iff_count.mp huβ a
            omega
        have hut : u = Multiset.map (q * ·) (Multiset.map (· / q) u) :=
          (map_div_mul_cancel u q hu_div).symm
        have htsum : (Multiset.map (· / q) u).sum = k := by
          have h := sum_map_div u q hu_div
          have h2 : q * (Multiset.map (· / q) u).sum = q * k := by omega
          exact Nat.mul_left_cancel (by omega) h2
        refine ⟨Multiset.map (· / q) u, ⟨Multiset.map_le_map huγ, htsum⟩, ?_⟩
        intro t' ht'
        obtain ⟨ht'δ, ht'sum⟩ := ht'
        have hmap_le : Multiset.map (q * ·) t' ≤ β := by
          have h1 : Multiset.map (q * ·) t'
              ≤ Multiset.map (q * ·) (Multiset.map (· / q) γ) :=
            Multiset.map_le_map ht'δ
          rw [map_div_mul_cancel γ q (fun x hx => (hγmem x hx).2.2)] at h1
          have hγβ : γ ≤ β := by
            rw [hγ]
            exact Multiset.filter_le _ _
          exact h1.trans hγβ
        have hmap_sum : (Multiset.map (q * ·) t').sum = q * k := by
          rw [Multiset.sum_map_mul_left, Multiset.map_id', ht'sum]
        have heq : Multiset.map (q * ·) t' = u := huuniq _ ⟨hmap_le, hmap_sum⟩
        have hinj : Function.Injective (Multiset.map (q * ·)) :=
          Multiset.map_injective fun a b hab => Nat.mul_left_cancel (by omega) hab
        exact hinj (heq.trans hut)
      have hδ : IsPerfectPartition (Multiset.map (· / q) γ).sum
          (Multiset.map (· / q) γ) :=
        isPerfectPartition_iff_existsUnique.mpr ⟨rfl, hδuniq⟩
      obtain ⟨rest, hrest2, hrestprod, hrestP⟩ := ih _ hδsum _ hδ
      have hγeq := sum_map_div γ q (fun x hx => (hγmem x hx).2.2)
      refine ⟨q :: rest, ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hq2
        · exact hrest2 a ha
      · rw [List.prod_cons, hrestprod, mul_add, mul_one]
        omega
      · have hqq : q - 1 = β.count 1 := by omega
        change Multiset.replicate (q - 1) 1 + (perfectPartitionOfFactorization rest).map (q * ·)
          = β
        rw [hqq, hrestP, map_div_mul_cancel γ q (fun x hx => (hγmem x hx).2.2), ← hβdecomp]

private theorem lee_forms_of_factorized_core (l β : Multiset ℕ) (hβsum : 2 ≤ β.sum)
    (qs : List ℕ) (hqs : ∀ q ∈ qs, 1 ≤ q)
    (hshape : β = perfectPartitionOfFactorization (qs.map (· + 1)))
    (hcases : (β.count 1 = 1 ∧ l = β + {1, 1}) ∨ (2 ∉ β ∧ l = β + {2})) :
    (∃ q₂ : ℕ, ∃ qs : List ℕ, 1 < q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
      l = Multiset.replicate 3 1 + Multiset.replicate q₂ 2 +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((2 * (q₂ + 1)) * ·)) ∨
    (∃ q₁ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
      l = Multiset.replicate q₁ 1 + {2} +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 1) * ·))
    := by
  classical
  cases qs with
  | nil =>
    simp only [List.map_nil, perfectPartitionOfFactorization] at hshape
    have hsum := hβsum
    rw [hshape, Multiset.sum_zero] at hsum
    omega
  | cons q qs =>
    have hq := hqs q (by simp)
    have htail : ∀ t ∈ qs, 1 ≤ t := fun t ht ↦ hqs t (by simp [ht])
    have hcount : q ≤ β.count 1 := by
      rw [hshape]
      simp [perfectPartitionOfFactorization]
    rcases hcases with ⟨hc, hlshape⟩ | ⟨hn, hlshape⟩
    · have hq1 : q = 1 := by omega
      subst q
      cases qs with
      | nil =>
        have hsum := hβsum
        rw [hshape] at hsum
        simp [perfectPartitionOfFactorization] at hsum
      | cons t ts =>
        have ht := htail t (by simp)
        have hts : ∀ u ∈ ts, 1 ≤ u := fun u hu ↦ htail u (by simp [hu])
        by_cases hgt : 1 < t
        · left
          refine ⟨t, ts, hgt, hts, ?_⟩
          rw [hlshape, hshape]
          simp [perfectPartitionOfFactorization, Multiset.map_add, Multiset.map_replicate,
            Multiset.map_map, mul_assoc, Multiset.replicate_succ,
            ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm]
        · have ht1 : t = 1 := by omega
          subst t
          right
          refine ⟨3, ts, by decide, hts, ?_⟩
          rw [hlshape, hshape]
          simp [perfectPartitionOfFactorization, Multiset.map_add,
            Multiset.map_map, ← mul_assoc, Multiset.replicate_succ,
            ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm]
    · have hq2 : 2 ≤ q := by
        by_contra h
        have hq1 : q = 1 := by omega
        subst q
        cases qs with
        | nil =>
          have hsum := hβsum
          rw [hshape] at hsum
          simp [perfectPartitionOfFactorization] at hsum
        | cons t ts =>
          have ht := htail t (by simp)
          apply hn
          rw [hshape]
          simp only [List.map_cons, perfectPartitionOfFactorization, Nat.add_sub_cancel,
            Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_map]
          right
          refine ⟨1, Or.inl ⟨by omega, rfl⟩, rfl⟩
      right
      refine ⟨q, qs, hq2, htail, ?_⟩
      rw [hlshape, hshape]
      simp [perfectPartitionOfFactorization, add_assoc, add_comm, add_left_comm]

/-- **Lee's two forms of double-perfect partitions.** For an integer $B$, an integer $k \ge 2$ and
integers $q_3, \dots, q_k \ge 1$, write $T_B(q_3, \dots, q_k)$ for the parts
$B^{q_3}, (B(q_3+1))^{q_4}, \dots, (B(q_3+1) \cdots (q_{k-1}+1))^{q_k}$ (no parts when $k = 2$).
Let $N \ge 4$ and let $\lambda$ be a double-perfect partition of $N$ of order $1$. Then either
$\lambda = (1^3, 2^{q_2}, T_{2(q_2+1)}(q_3, \dots, q_k))$ for some $q_2 > 1$, some $k \ge 2$ and
some $q_3, \dots, q_k \ge 1$, or $\lambda = (1^{q_1}, 2, T_{q_1+1}(q_3, \dots, q_k))$ for some
$q_1 \ge 2$, some $k \ge 2$ and some $q_3, \dots, q_k \ge 1$.

The hypothesis $N \ge 4$ is needed, as for Lee's form of double-perfect partitions: $(1^3)$ is a
double-perfect partition of $3$ of order $1$ of neither form.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Corollary 1 with displays (5), (6) (`integers-2025-A109-cor-1`). -/
public theorem doublePerfect_lee_forms (N : ℕ) (hN : 4 ≤ N) (l : Multiset ℕ)
    (hl : IsDoublePerfectOfOrder 1 N l) :
    (∃ q₂ : ℕ, ∃ qs : List ℕ, 1 < q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
      l = Multiset.replicate 3 1 + Multiset.replicate q₂ 2 +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((2 * (q₂ + 1)) * ·)) ∨
    (∃ q₁ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
      l = Multiset.replicate q₁ 1 + {2} +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 1) * ·))
    := by
  obtain ⟨β, hβ, hcases⟩ := (isDoublePerfect_one_iff N (by omega) l).mp hl
  obtain ⟨qs, hqs, hshape⟩ : ∃ qs : List ℕ, (∀ q ∈ qs, 1 ≤ q) ∧
      β = perfectPartitionOfFactorization (qs.map (· + 1)) := by
    obtain ⟨as, has, -, hpart⟩ := exists_factorization_of_perfect (N - 2) β hβ
    refine ⟨as.map (· - 1), ?_, ?_⟩
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      have := has a ha
      omega
    · rw [List.map_map]
      have hmap : as.map (fun a => a - 1 + 1) = as := by
        calc
          as.map (fun a => a - 1 + 1) = as.map id := by
            apply List.map_congr_left
            intro a ha
            change a - 1 + 1 = a
            exact Nat.sub_add_cancel (by have := has a ha; omega)
          _ = as := List.map_id as
      change β = perfectPartitionOfFactorization (as.map (fun a => a - 1 + 1))
      rw [hmap]
      exact hpart.symm
  exact lee_forms_of_factorized_core l β (by have := hβ.2.1; omega) qs hqs hshape hcases

end

end MetaMathlibExt
