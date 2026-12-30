/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.CommonRates
public import MathlibExt.Combinatorics.Erdos625.HistogramSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real Filter Topology

private abbrev Kind := ℕ × ℕ × ℕ
private noncomputable abbrev G (r : Multiset ℕ) (u : ℕ) := (r.count u : ℝ) * (u : ℝ)^2
private theorem mass_sq (r : Multiset ℕ) {t : ℕ} (ht : ∀ u ∈ r, u ≤ t) :
    (∑ u ∈ r.toFinset, G r u) ≤ t * (r.sum : ℝ) := by
  have hh : r.sum = ∑ u ∈ r.toFinset, r.count u * u := by
    simpa only [Multiset.map_id', id_eq, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_multiset_map_count r id)
  calc
    _ ≤ ∑ u ∈ r.toFinset, (t : ℝ) * (r.count u * u : ℕ) := sum_le_sum fun u hu => by
      rw [Nat.cast_mul]; dsimp only [G]
      nlinarith only [mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr
        (ht u (Multiset.mem_toFinset.mp hu))) (show 0 ≤ (r.count u : ℝ) * u by positivity)]
    _ = _ := by rw [← mul_sum, ← Nat.cast_sum, ← hh]

/-- **Size-two residual overlaps.** If $r$ has total size at most $n>0$, all of its classes
have size at most $t$, and $p\ge n/2$, the sum of activities of any set of size-two overlap
types with both sizes in $r$ is at most $16t^2$. The bound uses the full $2^g$ weights.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
Here the activities are evaluated with the independent-edge and residual-volume factors. -/
public theorem double_overlap_activities (r : Multiset ℕ) (K : Finset (ℕ × ℕ × ℕ)) {n t : ℕ}
    (hn : 0 < n) (hm : r.sum ≤ n) (hu : ∀ u ∈ r, u ≤ t) {p : ℝ} (hp : (n : ℝ) / 2 ≤ p)
    (hK : ∀ k ∈ K, k.1 ∈ r ∧ k.2.1 ∈ r ∧ k.2.2 = 2) :
    (∑ k ∈ K, overlapActivity r p k) ≤ 16 * (t : ℝ)^2 := by
  let U := r.toFinset
  let J := U ×ˢ U
  let f (k : Kind) := (k.1, k.2.1)
  have hp' : 0 < p := (half_pos (Nat.cast_pos.mpr hn)).trans_le hp
  have hi : Set.InjOn f (K : Set Kind) := by
    intro k hk l hl he
    have h₁ : k.1 = l.1 := congrArg (fun z : ℕ × ℕ => z.1) he
    have h₂ : k.2.1 = l.2.1 := congrArg (fun z : ℕ × ℕ => z.2) he
    exact Prod.ext h₁ (Prod.ext h₂ ((hK k hk).2.2.trans (hK l hl).2.2.symm))
  have hs : K.image f ⊆ J := by
    intro z hz; obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr (hK k hk).1,
      Multiset.mem_toFinset.mpr (hK k hk).2.1⟩
  let wt (z : ℕ × ℕ) := G r z.1 * G r z.2 * (4 / p^2)
  have one k (hk : k ∈ K) : overlapActivity r p k ≤ wt (f k) := by
    dsimp only [overlapActivity, wt, f, G]; rw [(hK _ hk).2.2]
    apply (div_le_iff₀ (sq_pos_of_pos hp')).mpr
    have he : (overlapBlockWeight k.1 k.2.1 2 : ℝ) ≤ (k.1 : ℝ)^2 * (k.2.1 : ℝ)^2 * 4 := by
      have hh := Nat.mul_le_mul (Nat.choose_le_pow k.1 2) (Nat.choose_le_pow k.2.1 2)
      dsimp only [overlapBlockWeight]; norm_num
      exact_mod_cast (show k.1.choose 2 * k.2.1.choose 2 * 2 * 2 ≤ k.1^2 * k.2.1^2 * 4 by omega)
    push_cast only [Nat.cast_mul]
    rw [mul_assoc _ (4 / p^2), div_mul_cancel₀ _ (pow_ne_zero _ hp'.ne')]
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ (r.count k.1 : ℝ)*r.count k.2.1 by positivity)
    nlinarith only [hh]
  apply (sum_le_sum_of_injOn f hi hs one (fun z _ _ => by dsimp [wt, G]; positivity)).trans
  have hw : (∑ z ∈ J, wt z) = (∑ u ∈ U, G r u)^2 * (4 / p^2) := by
    dsimp only [J, wt]; rw [← sum_mul, sum_product]
    congr 1
    rw [sq, sum_mul]; exact sum_congr rfl fun u _ => (mul_sum U (G r) (G r u)).symm
  rw [hw]
  have hsum := (mass_sq r hu).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg t))
  have hN : (n : ℝ) ≤ 2*p := by linarith
  have he := pow_le_pow_left₀ (sum_nonneg fun u (_ : u ∈ U) => by dsimp [G]; positivity)
    (hsum.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))) 2
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hp')]; nlinarith only [he]

private theorem small_weight {u v x t d : ℕ} (hu : u ≤ t) (hv : v ≤ t) (hx : x ≤ t)
    (hd : x ≤ d) : overlapBlockWeight u v x ≤ ((t+1)^3 * 2^d)^x := by
  have h₁ := (Nat.choose_le_pow u x).trans (Nat.pow_le_pow_left (Nat.le_succ_of_le hu) x)
  have h₂ := (Nat.choose_le_pow v x).trans (Nat.pow_le_pow_left (Nat.le_succ_of_le hv) x)
  have h₃ := (Nat.factorial_le_pow x).trans (Nat.pow_le_pow_left (Nat.le_succ_of_le hx) x)
  have h₄ : x.choose 2 ≤ d*x := (Nat.choose_le_pow x 2).trans (by rw [sq]; gcongr)
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h₄)).trans_eq
  simp only [Nat.succ_eq_add_one]
  rw [mul_pow, ← pow_mul (t+1) 3 x, Nat.mul_comm 3 x, pow_mul (t+1) x 3, ← pow_mul 2 d x]; ring

private theorem medium_activity {n t d u v x : ℕ} {p : ℝ} (r : Multiset ℕ) (hn : 1 ≤ (n : ℝ))
    (hp : (n : ℝ) / 2 ≤ p) (hr : r.card ≤ n) (hu : u ≤ t) (hv : v ≤ t) (hx : x ≤ t)
    (hl : 3 ≤ x) (hd : x ≤ d)
    (hM : 2 * ((t : ℝ) + 1) ^ 3 * (2 : ℝ) ^ d ≤ n ^ (1 / 10 : ℝ))
    (h5 : ((t : ℝ) + 1) ^ 5 ≤ n ^ (1 / 100 : ℝ)) :
    overlapActivity r p (u, v, x) * ((t : ℝ) + 1) ^ 3 ≤ 1 := by
  let M := (((t + 1)^3 * 2^d : ℕ) : ℝ)
  have hn0 := zero_lt_one.trans_le hn
  have hp' := (half_pos hn0).trans_le hp
  have hM' : 2 * M ≤ (n : ℝ)^(1/10 : ℝ) := by dsimp only [M]; push_cast; linarith only [hM]
  have hprice : M / p ≤ (n : ℝ)^(-9/10 : ℝ) := by
    apply (div_le_iff₀ hp').mpr
    have h1 := mul_le_mul_of_nonneg_left hp (rpow_nonneg hn0.le (-9/10 : ℝ))
    have he : (n : ℝ)^(-9/10 : ℝ) * n = n^(1/10 : ℝ) := by rw [← rpow_add_one hn0.ne']; norm_num
    linarith only [he, h1, hM']
  have hw : (overlapBlockWeight u v x : ℝ) / p^x ≤ (n : ℝ)^(-27/10 : ℝ) := calc
    _ ≤ M^x / p^x := div_le_div_of_nonneg_right
      (by dsimp only [M]; exact_mod_cast small_weight hu hv hx hd) (by positivity)
    _ = (M/p)^x := (div_pow ..).symm
    _ ≤ ((n : ℝ)^(-9/10 : ℝ))^x := pow_le_pow_left₀ (by dsimp [M]; positivity) hprice x
    _ ≤ ((n : ℝ)^(-9/10 : ℝ))^3 := pow_le_pow_of_le_one (rpow_nonneg hn0.le _)
      (rpow_le_one_of_one_le_of_nonpos hn (by norm_num)) hl
    _ = _ := by rw [← rpow_natCast _ 3, ← rpow_mul hn0.le]; norm_num
  have hcount : (r.count u : ℝ) * r.count v ≤ (n : ℝ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul ((Multiset.count_le_card _ r).trans hr)
      ((Multiset.count_le_card _ r).trans hr)
  have h3 : ((t : ℝ)+1)^3 ≤ n^(1/100 : ℝ) := (pow_le_pow_right₀
    (by linarith [Nat.cast_nonneg (α := ℝ) t] : 1 ≤ (t : ℝ)+1) (by decide : 3 ≤ 5)).trans h5
  have hval := mul_le_mul (mul_le_mul hcount hw (by positivity) (by positivity)) h3
    (by positivity) (by positivity)
  calc
    _ = ((r.count u : ℝ) * r.count v * (overlapBlockWeight u v x / p^x)) * ((t : ℝ)+1)^3 := by
      simp only [overlapActivity, Nat.cast_mul]; ring
    _ ≤ _ := hval
    _ ≤ 1 := by
      rw [← rpow_natCast _ 2, ← rpow_add hn0, ← rpow_add hn0]
      exact rpow_le_one_of_one_le_of_nonpos hn (by norm_num)

private theorem near_activity {n t u v x : ℕ} {p : ℝ} (r : Multiset ℕ) (hn : 1 ≤ (n : ℝ))
    (hp : 999 / 1000 * (n : ℝ) ≤ p) (hr : r.card ≤ n) (hu : u ≤ x + 1) (hv : v ≤ x + 1)
    (hx : x ≤ t) (ht : (t : ℝ) ≤ 8 * log n) (h5 : ((t : ℝ) + 1) ^ 5 ≤ n ^ (1 / 100 : ℝ))
    (hμ : (n : ℝ) ^ (51 / 25 : ℝ) ≤ setMean n x) :
    overlapActivity r p (u, v, x) * ((t : ℝ) + 1) ^ 3 ≤ 1 := by
  have hn0 := zero_lt_one.trans_le hn
  have hp' : 0 < p := by linarith
  have hbase : (n : ℝ) ≤ (1000/999) * p := by linarith only [hp]
  have hprice : (n : ℝ)^x ≤ n^(1/100 : ℝ) * p^x := by
    apply (pow_le_pow_left₀ hn0.le hbase x).trans
    rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hn0 _), log_pow, log_rpow hn0]
    have he := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000/999)
    nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) x),
      (Nat.cast_le (α := ℝ)).mpr hx, ht, log_nonneg hn]
  have hxw : (x.factorial : ℝ) * 2 ^ x.choose 2 * setMean n x ≤ (n : ℝ)^x := by
    have he := Nat.descFactorial_le_pow n x
    rw [Nat.descFactorial_eq_factorial_mul_choose] at he
    rw [setMean, mul_assoc, mul_div_cancel₀ _ (by positivity : (2 : ℝ)^x.choose 2 ≠ 0)]
    exact_mod_cast he
  have hrem : (x.factorial : ℝ) * 2^x.choose 2 * (n : ℝ)^(51/25 : ℝ) ≤
      n^(1/100 : ℝ) * p^x := (mul_le_mul_of_nonneg_left hμ (by positivity)).trans (hxw.trans hprice)
  have hC : (r.count u : ℝ) * r.count v ≤ (n : ℝ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul ((Multiset.count_le_card _ r).trans hr)
      ((Multiset.count_le_card _ r).trans hr)
  have choose (z : ℕ) (hz : z ≤ x+1) : z.choose x ≤ t+1 :=
    (Nat.choose_le_choose x hz).trans
      ((Nat.choose_succ_self_right x).le.trans (Nat.succ_le_succ hx))
  have hch : ((u.choose x : ℝ) * v.choose x) ≤ ((t : ℝ)+1)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul (choose u hu) (choose v hv)
  have hM : (n : ℝ)^2 * ((t : ℝ)+1)^5 * n^(1/100 : ℝ) ≤ n^(51/25 : ℝ) := calc
    _ ≤ (n : ℝ)^2 * n^(1/100 : ℝ) * n^(1/100 : ℝ) := by gcongr
    _ ≤ _ := by
      rw [← rpow_natCast _ 2, ← rpow_add hn0, ← rpow_add hn0]
      exact rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hscale := mul_le_mul_of_nonneg_right hM (pow_nonneg hp'.le x)
  have hh := mul_le_mul_of_nonneg_left hrem (show 0 ≤ (n : ℝ)^2 * ((t : ℝ)+1)^5 by positivity)
  have hb := mul_le_mul hC hch (by positivity) (by positivity)
  have hval := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (x.factorial : ℝ)*2^x.choose 2*((t : ℝ)+1)^3 by positivity)
  unfold overlapActivity overlapBlockWeight
  push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_mul_eq_mul_div, div_le_one (pow_pos hp' x)]
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hn0 (51/25 : ℝ))
  nlinarith only [hscale, hh, mul_le_mul_of_nonneg_right hval (rpow_nonneg hn0.le (51/25 : ℝ))]

/-- **Residual types for scrambled pairs.** With residual profile $r$, minimum size $b$, width
$w$ and maximum size $t$, allow triples $(u,v,x)$ with $u,v$ present in $r$ and $2\le x<t$.
Require either $x\le2w+2$, or $x\ge b-1$ with both $u,v\le x+1$. Including types with zero
activity does not affect the sum.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public def scrambledTypes (r : Multiset ℕ) (b w t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (r.toFinset ×ˢ (r.toFinset ×ˢ Ico 2 t)).filter (fun k =>
    k.2.2 ≤ 2 * w + 2 ∨ (b - 1 ≤ k.2.2 ∧ k.1 ≤ k.2.2 + 1 ∧ k.2.1 ≤ k.2.2 + 1))

/-- **Summed scrambled residual activities.** Put $w=\lceil8\sqrt{\log n}\rceil$,
$b=\lfloor\alpha_0(n)\rfloor-w$, and let $t$ be the largest allowed class size in the phase.
For all sufficiently large $n$, uniformly over residual profiles of at most $n$ classes and
vertices with sizes at most $t$, and prices $p\ge999n/1000$, the sum of the admissible activities
is at most $1024(\log n)^2+1$. Size-two intersections cost at most $16t^2$; all larger admissible
types together cost at most one.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
Here the activities are evaluated with the independent-edge and residual-volume factors. -/
public theorem scrambled_activity_sum : ∀ᶠ n : ℕ in atTop, let t := phaseCap n - 1
    let w := retainedWidth n
    let b := ⌊alphaReal n⌋₊ - w
    ∀ (r : Multiset ℕ) (p : ℝ), r.sum ≤ n → r.card ≤ n → (∀ u ∈ r, u ≤ t) →
      999 / 1000 * (n : ℝ) ≤ p →
      (∑ k ∈ scrambledTypes r b w t, overlapActivity r p k) ≤ 1024 * (log n) ^ 2 + 1 := by
  filter_upwards [residual_activity_scales, eventually_ge_atTop 1] with n hg hn
  intro t w b r p hmass hcard hu hp
  let K := scrambledTypes r b w t
  let E := K.filter (fun k => k.2.2 ≠ 2)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp' : (n : ℝ) / 2 ≤ p := by linarith
  have data {k : Kind} (hk : k ∈ K) := mem_product.mp (mem_filter.mp hk).1
  have h2 := double_overlap_activities r (K.filter (fun k => k.2.2 = 2)) hn hmass hu hp'
    (fun k hk => by obtain ⟨hi, he⟩ := mem_filter.mp hk
                    obtain ⟨hl, hr⟩ := data hi
                    exact ⟨Multiset.mem_toFinset.mp hl,
                      Multiset.mem_toFinset.mp (mem_product.mp hr).1, he⟩)
  have bound (k : Kind) (hk : k ∈ E) : overlapActivity r p k ≤ 1 / ((t : ℝ) + 1)^3 := by
    obtain ⟨hi, hne⟩ := mem_filter.mp hk
    obtain ⟨hl, hr⟩ := data hi
    obtain ⟨hv, hx⟩ := mem_product.mp hr
    obtain ⟨hx2, hxt⟩ := mem_Ico.mp hx
    have hx3 : 3 ≤ k.2.2 := Nat.succ_le_of_lt (lt_of_le_of_ne hx2 (Ne.symm hne))
    apply (le_div_iff₀ (by positivity)).mpr
    rcases (mem_filter.mp hi).2 with hs | ⟨hx', h₁, h₂⟩
    · exact medium_activity r hn' hp' hcard (hu _ (Multiset.mem_toFinset.mp hl))
        (hu _ (Multiset.mem_toFinset.mp hv)) hxt.le hx3 hs hg.2.1 hg.2.2.1
    · exact near_activity r hn' hp hcard h₁ h₂ hxt.le hg.1 hg.2.2.1 (hg.2.2.2 _ hx' hxt)
  have hE : E ⊆ range (t+1) ×ˢ (range (t+1) ×ˢ range (t+1)) := by
    intro k hk
    obtain ⟨hl, hr⟩ := data (mem_filter.mp hk).1
    obtain ⟨hv, hx⟩ := mem_product.mp hr
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hu _ (Multiset.mem_toFinset.mp hl))),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hu _ (Multiset.mem_toFinset.mp hv))),
        mem_range.mpr ((mem_Ico.mp hx).2.trans_le (Nat.le_succ _))⟩⟩
  have he : (∑ k ∈ E, overlapActivity r p k) ≤ 1 := by
    have hc := card_le_card hE
    simp only [card_product, card_range] at hc
    apply (sum_le_sum bound).trans
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast (by simpa [pow_succ, Nat.mul_assoc] using hc : E.card ≤ (t+1)^3)
  rw [← Finset.sum_filter_add_sum_filter_not K (fun k => k.2.2 = 2)]
  apply (add_le_add h2 he).trans
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) t) hg.1 2
  nlinarith only [hpow]

end SimpleGraph.BoundedColoring
