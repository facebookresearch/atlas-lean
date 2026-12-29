/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Digits

/-!
# Light weights on a torus

Over an infinite field of prime characteristic `p`, take an invertible diagonal matrix and a
weight with exponents below `p ^ k`. Suppose that the sum of the digits at each position is below
`p` (`Light`) and that balanced choices for the `k` digits give character one (`Fits`). For `r`
prime to `p`, the sum on the first `r` powers cannot vanish on all translates (`not_null`). In
positive dimension, a product-one subset of every size suffices for the character condition
(`fit_of_cover`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row

open Matrix Flags

variable {K : Type} [Field K] {n p m k r : ℕ}

/-- The value of a row weight on a diagonal matrix. -/
def charVal (d : Fin n → K) (w : Fin n → ℕ) := ∏ i, d i ^ w i

/-- Each digit has fewer factors than the characteristic. -/
def Light (p : ℕ) (e : Fin n → ℕ) := ∀ j, ∑ i, e i / p ^ j % p < p

/-- Balance the first `k` digits and combine their diagonal characters with successive powers of
`p`. -/
def Fits (p : ℕ) (d : Fin n → K) : ℕ → (Fin n → ℕ) → K → Prop
  | 0, _, a => a = 1
  | k + 1, e, a => ∃ (b : Fin n → ℕ) (c : K),
    (∑ i, counts (fun j => e j % p) i) = ∑ i, b i ∧
    (∀ i j, b i ≤ b j + 1) ∧ Fits p d k (fun i => e i / p) c ∧ a = charVal d b * c ^ p

private lemma Light.div {e : Fin n → ℕ} (he : Light p e) : Light p (fun i => e i / p) := by
  intro j
  simpa only [Nat.div_div_eq_div_mul,pow_succ'] using he (j+1)

private lemma Light.counts_lt {e : Fin n → ℕ} (he : Light p e) (i : Fin n) :
    counts (fun j => e j % p) i < p := by
  have h : ∑ j, e j % p < p := by simpa using he 0
  unfold counts
  apply lt_of_le_of_lt _ h
  refine Finset.sum_le_sum fun j _ => ?_
  split <;> simp

private lemma split_weight (A : Mat n K) (e : Fin n → ℕ) (p : ℕ) :
    weight e A = weight (fun i => e i % p) A * weight (fun i => e i / p) A ^ p := by
  unfold weight
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul,← pow_add,mul_comm (_ / p),Nat.mod_add_div]

variable [Fact p.Prime] [CharP K p] [Infinite K]

omit [Fact (Nat.Prime p)] [Infinite K] in
private lemma finish {d : Fin n → K} (hd : ∀ i, d i ≠ 0) (hr : ¬ p ∣ r)
    {w : Fin n → ℕ} {f : Mat n K → K} (hf : Graded w f) (hc : charVal d w = 1)
    (hz : Null (fun j => diagonal d ^ j) r f) : False := by
  obtain ⟨B,hB⟩ := hf.exists_ne
  have h (j : ℕ) : f (1 * diagonal d ^ j * B) = f B := by
    rw [one_mul,diagonal_pow,hf.scale (d ^ j) (fun i => pow_ne_zero j (hd i))]
    have he : (∏ i, (d ^ j) i ^ w i) = (charVal d w)^j := by
      rw [charVal, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _; rw [Pi.pow_apply,← pow_mul,← pow_mul,mul_comm]
    rw [he,hc,one_pow,one_mul]
  have hh := hz 1 B
  simp only [h,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  exact hr ((CharP.cast_eq_zero_iff K p r).mp ((mul_eq_zero.mp hh).resolve_right hB))

private theorem collect (d : Fin n → K) (hd : ∀ i, d i ≠ 0) (hr : ¬ p ∣ r)
    {e w : Fin n → ℕ} {f : Mat n K → K} {a : K}
    (hf : Graded w f) (hw : ∀ i, w i < p ^ m) (he : ∀ i, e i < p ^ k) (hl : Light p e)
    (hb : Fits p d k e a) (hc : charVal d w * a ^ p ^ m = 1)
    (hz : Null (fun j => diagonal d ^ j) r (fun x => f x * weight e x ^ p ^ m)) : False := by
  induction k generalizing e w f a m with
  | zero =>
    have heq : e = 0 := by funext i; have := he i; simpa using this
    have ha : a = 1 := hb
    rw [ha,one_pow,mul_one] at hc
    apply finish hd hr hf hc
    simpa only [heq,weight,Pi.zero_apply,pow_zero,Finset.prod_const_one,one_pow,mul_one] using hz
  | succ k ih =>
    obtain ⟨b,c,hs,hspread,hb,hac⟩ := hb
    let t (i : Fin n) := e i % p
    let u (i : Fin n) := e i / p
    have hstep : Null (fun j => diagonal d ^ j) r
        (fun x => f x * (weight t x * weight u x ^ p)^p^m) := by
      simpa only [split_weight (e := e) (p := p), t, u] using hz
    obtain ⟨g,hg,hb',hz'⟩ := balance (m := m) hf hw (graded_weight t) hl.counts_lt hs hspread
      (ray_weight u) hstep
    let v (i) := w i + b i * p^m
    have hv (i) : v i < p^(m+1) := by
      have h1 := Nat.mul_le_mul_right (p^m) (Nat.succ_le_of_lt (hb' i))
      rw [Nat.succ_mul] at h1
      unfold v; rw [pow_succ']; have := hw i; omega
    have hu (i) : u i < p^k := by
      rw [show u i = e i / p from rfl, Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos, ← pow_succ]
      exact he i
    have hch : charVal d v = charVal d w * (charVal d b) ^ p^m := by
      simp only [charVal,v,pow_add,pow_mul,Finset.prod_mul_distrib,Finset.prod_pow]
    have hcv : charVal d v * c ^ p^(m+1) = 1 := by
      rw [hch, mul_assoc,pow_succ' p m,pow_mul c,← mul_pow,← hac,hc]
    apply ih (m := m+1) (hf.mul (hg.pow (p^m))) hv hu hl.div hb hcv
    simpa only [mul_pow,pow_succ' p m,pow_mul _ p _,mul_assoc] using hz'

/-- Over an infinite field of prime characteristic `p`, if `e` is light with exponents below `p ^ k`
and its balanced choices give character one on an invertible diagonal matrix, the sum over its first
`r` powers for `p ∤ r` cannot vanish on all translates. -/
theorem not_null (d : Fin n → K) (hd : ∀ i, d i ≠ 0) (hr : ¬ p ∣ r)
    {e : Fin n → ℕ} (he : ∀ i, e i < p ^ k) (hl : Light p e) (hb : Fits p d k e 1) :
    ¬ Null (fun j => diagonal d ^ j) r (weight e) := by
  have hf : Graded 0 (fun _ : Mat n K => (1:K)) := by
    refine ⟨fun _ _ => ⟨1,by simp⟩,⟨1,one_ne_zero⟩,?_⟩
    intro a _ A; simp
  intro h
  exact collect d hd hr (m := 0) hf (by simp) he hl hb (by simp [charVal]) (by simpa using h)

/-- The spectrum has a subproduct of one for every proper subset size. -/
def Covers (d : Fin n → K) := ∀ j : ℕ, j < n → ∃ s : Finset (Fin n), s.card = j ∧ ∏ i ∈ s, d i = 1

omit [Fact p.Prime] [CharP K p] [Infinite K] in
/-- In positive dimension, product-one subsets of every proper size and full product one give
balanced choices for all digits. -/
lemma fit_of_cover {d : Fin n → K} (hn : 0 < n) (ht : ∏ i, d i = 1) (hc : Covers d)
    (p k : ℕ) (e : Fin n → ℕ) : Fits p d k e 1 := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    let a := ∑ i, counts (fun j => e j % p) i
    obtain ⟨s,hs,hv⟩ := hc _ (Nat.mod_lt a hn)
    let b (i : Fin n) := a / n + (if i ∈ s then 1 else 0)
    refine ⟨b,1,?_,?_,ih _,?_⟩
    · change a = _
      simp only [b,Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,hs]
      exact (Nat.div_add_mod a n).symm
    · intro i j; unfold b; split_ifs <;> omega
    have hh : charVal d b = (∏ i, d i)^(a/n) * ∏ i ∈ s, d i := by
      simp only [charVal,b,pow_add,Finset.prod_mul_distrib,Finset.prod_pow]
      congr 1
      have hfilter : (∏ i, if i ∈ s then d i else 1) = ∏ i ∈ s, d i := by
        rw [← Finset.prod_filter]; simp
      refine Eq.trans (Finset.prod_congr rfl ?_) hfilter
      intro i _; split_ifs <;> simp
    rw [hh,ht,hv,one_pow,one_mul,one_pow,mul_one]

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row
