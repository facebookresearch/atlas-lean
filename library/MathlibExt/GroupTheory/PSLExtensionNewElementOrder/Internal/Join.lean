/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Border

/-!
# Joining the exponents at the odd cuts

Assume the determinant-one interior consists of reciprocal pairs, ending in a pair of ones at
consecutive indices starting at an even index. For a weight with last exponent zero over an
infinite field, `outer_equation` converts a vanishing relation for the bordered powers into an
affine pencil identity when every `a i + j` in the sum is nonzero. The new weight places the sum
of the odd-size exponents at the first cut.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Border

open Matrix Row Flags Spectral SplitPower

variable {K : Type} [Field K] {n p r : ℕ}

private lemma group_first (f : Fin (n + 2) → ℕ) :
    (∑ i, f i) = (f 0 + ∑ i, f (inner i)) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]; rfl

/-- Collapse the exponents of all odd-size minors at the first coordinate. -/
def joined (e : Fin (n + 2) → ℕ) (i : Fin (n + 2)) :=
  if i = 0 then ∑ j ∈ oddCuts (n+2), e j else if i.val%2 = 0 then 0 else e i

private lemma diam (e : Fin (n + 2) → ℕ) (he : e (Fin.last (n + 1)) = 0) :
    (∑ i, e i) = (∑ i ∈ oddCuts (n + 2), e i) + ∑ i ∈ oddCuts n, e (inner i) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n+2) => i.val % 2 = 0) e]
  congr 1
  rw [Finset.sum_filter,group_first,oddCuts,Finset.sum_filter]
  simp only [Fin.val_zero,Nat.zero_mod,not_true_eq_false,ite_false,he,ite_self,zero_add,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (inner i).val = i.val+1 := rfl
  split_ifs <;> first | rfl | omega

private lemma no_carry (S : Finset (Fin n)) (e : Fin n → ℕ) (hp : 0 < p)
    (h : ∀ m, ∑ i ∈ S, e i / p ^ m % p < p) (m : ℕ) :
    (∑ i ∈ S, e i) / p ^ m % p = ∑ i ∈ S, e i / p ^ m % p := by
  have he (m : ℕ) : (∑ i ∈ S, e i / p^m) = (∑ i ∈ S, e i / p^m % p) + p*(∑ i ∈ S,
    e i / p^(m+1)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]
  have hd (j : ℕ) : (∑ i ∈ S, e i) / p^j = ∑ i ∈ S, e i / p^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← Nat.div_div_eq_div_mul,ih,he j,Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt (h j),zero_add,pow_succ]
  rw [hd,he m,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h m)]

/-- For `p > 0` and last exponent zero, a light joined weight remains light on separation when no
odd-cut sum carries. -/
lemma unjoin (e : Fin (n + 2) → ℕ) (he : e (Fin.last (n + 1)) = 0) (hp : 0 < p)
    (h : ∀ m, ∑ i ∈ oddCuts (n + 2), e i / p ^ m % p < p) (hj :
      Light p (joined e)) : Light p e := by
  intro m
  have hv := hj m
  have he' : (joined e) (Fin.last (n+1)) = 0 := by simp [joined,he]
  rw [group_first,he'] at hv
  have he₀ : joined e 0 = ∑ i ∈ oddCuts (n+2), e i := by simp [joined]
  rw [he₀,no_carry _ e hp h m,Nat.zero_div,Nat.zero_mod,add_zero] at hv
  rw [diam (fun i => e i / p^m % p) (by simp [he])]
  refine lt_of_eq_of_lt ?_ hv
  congr 1
  rw [oddCuts, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : inner i ≠ 0 := by
    intro h'; have : i.val+1=0 := congrArg Fin.val h'; omega
  rw [joined,ite_eq_right hne]
  have hi : (inner i).val = i.val+1 := rfl
  split_ifs <;> first | rfl | omega | simp

/-- A vanishing translated relation with paired eigenvalues, a shear on the final pair of ones and
last exponent zero gives an identity for nonvanishing affine forms at the odd cuts. -/
lemma linear_forms (u v : Fin n) (hu : u.val + 1 = v.val) (hu' : u.val % 2 = 0)
    (hl : ∀ i, i ≤ v) (d : Fin n → K) (hd : Pairs.Paired d) (hdu : d u = 1) (hdv : d v = 1)
    (e : Fin n → ℕ) (he : e v = 0) (m : ℕ) (W t : ℕ → K)
    (hs : ∀ A B : Mat n K, ∑ j ∈ Finset.range m,
      W j * weight e (A * (Matrix.transvection u v (t j) * diagonal d ^ j) * B) = 0)
    (a c : Fin n → K) (ha : ∀ i ∈ oddCuts n, ∀ j ∈ Finset.range m, a i * t j + c i ≠ 0) :
    ∑ j ∈ Finset.range m, W j * ∏ i ∈ oddCuts n, (a i * t j + c i) ^ e i = 0 := by
  let a' (i : Fin n) := if i.val%2 = 0 then a i else 0
  let c' (i : Fin n) := if i.val%2 = 0 then c i else 1
  let b (i) := c' i - a' i
  refine (Finset.sum_congr rfl ?_).trans (hs (Pairs.left u v a' b) (Pairs.right u v K))
  intro j hj
  rw [← mul_assoc,slide u v (by omega),diagonal_pow,weight]
  have hpair : Pairs.Paired (d ^ j) := by
    intro i l hi hl
    rw [Pi.pow_apply,Pi.pow_apply,← mul_pow,hd _ _ hi hl,one_pow]
  have hlin := Pairs.linear_front u v hu hu' a' (fun i => b i + t j * a' i) _ hpair
    (fun i => a' i * t j + c' i) (by intro i; simp [b,hdu,hdv]; ring) (by
      intro i
      by_cases h : i.val%2=0
      · simpa [a',c',h] using ha i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) j hj
      simp [a',c',h])
  rw [oddCuts,Finset.prod_filter]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rcases (hl i).eq_or_lt with h | h
  · subst i; simp [he]
  rw [hlin i h]
  by_cases hi : i.val%2 = 0 <;> simp [a',c',hi]

private lemma special_t (u v : Fin n) (d : Fin n → K) (hv : d v = 1) (z : K) (j : ℕ) :
    diagonal d ^ j + single u v z = Matrix.transvection u v z * diagonal d ^ j := by
  rw [transvection,add_mul,one_mul,diagonal_pow]
  congr 1
  ext x y
  rw [mul_diagonal,Pi.pow_apply]
  by_cases h : y = v
  · subst y; simp [hv]
  simp [Ne.symm h]

/-- Over an infinite field, a null bordered family with paired determinant-one interior ending in a
pair of ones and last exponent zero gives the joined pencil identity when all affine factors are
nonzero. -/
lemma outer_equation [Infinite K] (u v : Fin n) (hu : u.val + 1 = v.val) (hu' : u.val % 2 = 0)
    (hl : ∀ i, i ≤ v) (d : Fin n → K) (hd : Pairs.Paired d) (hdu : d u = 1) (hdv : d v = 1)
    (ht : (diagonal d).det = 1) (e : Fin (n + 2) → ℕ) (he : e (Fin.last (n + 1)) = 0)
    (hs : Null (fun j => pad (diagonal d ^ j) (j : K)) r (weight e)) (a : Fin (n + 2) → K)
    (ha : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.range r, a i + j ≠ 0) :
    ∑ j ∈ Finset.range r, ∏ i, (a i + j) ^ joined e i = 0 := by
  let c := a 0
  let b (i : Fin n) := a (inner i) - c
  let g (i : Fin n) := e (inner i)
  let f := Function.update g v 0
  let w (j : ℕ) := (c+j) ^ (∑ i, e i)
  let t (j : ℕ) := (c+(j:K))⁻¹
  let M (j : ℕ) := Matrix.transvection u v (t j) * diagonal d ^ j
  have hc (j) (hj : j ∈ Finset.range r) : c+j ≠ 0 := ha _ (Finset.mem_univ _) _ hj
  have hM (j : ℕ) (_ : j ∈ Finset.range r) : (M j).det = 1 := by
    unfold M; rw [det_mul,det_pow,det_transvection_of_ne _ _ (show u ≠ v by omega),
      ht,one_pow,one_mul]
  have hL (A B : Mat n K) : ∑ j ∈ Finset.range r, w j * weight f (A * M j * B) = 0 := by
    apply erase_det _ g w M hM v hl _ A B
    intro X Y
    simpa only [special_t u v d hdv,w,M,t,g] using
      (border_relation (fun j => diagonal d ^ j) e he hs u v c hc X Y)
  have hx (i : Fin n) (j : ℕ) (hj : j ∈ Finset.range r) :
      b i * t j + 1 = (a (inner i) + j) / (c+j) := by
    unfold b t; have h := hc j hj; field_simp; ring
  have hh := linear_forms u v hu hu' hl d hd hdu hdv f (Function.update_self _ _ _) r w t hL b
    (fun _ => 1) (fun i hi j hj => by
      rw [hx _ _ hj]; exact div_ne_zero (ha _ (Finset.mem_univ _) _ hj) (hc j hj))
  refine (Finset.sum_congr rfl ?_).trans hh
  intro j hj
  have hodd : v.val%2 ≠ 0 := by omega
  have hprod : (∏ i ∈ oddCuts n, (b i * t j + 1) ^ f i) =
      (∏ i ∈ oddCuts n, (a (inner i) + j)^g i) / (c+j)^(∑ i ∈ oddCuts n, g i) := by
    rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ v := fun h => hodd (h ▸ (Finset.mem_filter.mp hi).2)
    unfold f; rw [Function.update_of_ne hne,hx _ _ hj,div_pow]
  rw [hprod,Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have hlast : joined e (Fin.last (n+1)) = 0 := by simp [joined,he]
  have hfirst : joined e 0 = ∑ i ∈ oddCuts (n+2), e i := by simp [joined]
  rw [hlast,pow_zero,mul_one]
  change (c+j)^joined e 0 * (∏ i : Fin n, (a (inner i)+j)^joined e (inner i)) = _
  rw [hfirst]
  unfold w
  rw [diam e he,pow_add,mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (hc j hj))]
  congr 1
  rw [oddCuts,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  have hi : (inner i).val = i.val+1 := rfl
  have hne : inner i ≠ 0 := by intro he; have : i.val+1=0 := congrArg Fin.val he; omega
  rw [joined,ite_eq_right hne]
  unfold g; split_ifs <;> first | rfl | omega | simp

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Border
