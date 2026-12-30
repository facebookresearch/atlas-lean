/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProductsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS belongs to NP

Proves `nonDivisibilityOfCyclotomicTypeProducts_mem_NP`. A certificate `(d, qa, bCert)` gives a
positive divisor `d`, a list `qa` aligned with `a` (nonzero entries certify `d * q = aᵢ`; zero
entries make no divisibility claim), and a list `bCert` of pairs `(r, q)` aligned with `b`
(nonzero remainders certify `0 < r < d` and `d * q + r = bⱼ`; zero remainders count against `d`
and leave their quotient unchecked).
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProducts

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Cert := ℕ × List ℕ × List (ℕ × ℕ)

/-! ### Cyclotomic characterization of divisibility -/

-- For positive exponents, each factor `z^a - 1` is monic and factors in `ℚ[z]` as the product
-- of pairwise coprime cyclotomic polynomials `Φ_d(z)` over all divisors `d` of `a`, so
-- `∏ᵢ (z^{aᵢ} - 1)` fails to divide `∏ⱼ (z^{bⱼ} - 1)` in `ℤ[z]` iff some positive integer `d`
-- divides strictly more entries of `a` than of `b`.

private theorem binomialProduct_monic {l : List ℕ} (hl : ∀ a ∈ l, 0 < a) :
    (binomialProduct l).Monic := by
  induction l with
  | nil => simp [binomialProduct]
  | cons a l ih =>
    simp only [binomialProduct, List.map_cons, List.prod_cons]
    have ha : (Polynomial.X ^ a - 1 : Polynomial ℤ).Monic := by
      rw [← Polynomial.C_1]
      exact Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt (hl a List.mem_cons_self))
    exact ha.mul (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem map_binomialProduct_rat {S : Finset ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, 0 < a) (hS : ∀ a ∈ l, a.divisors ⊆ S) :
    (binomialProduct l).map (Int.castRingHom ℚ) =
      ∏ d ∈ S, (Polynomial.cyclotomic d ℚ) ^ (l.countP fun a => decide (d ∣ a)) := by
  induction l with
  | nil => simp [binomialProduct]
  | cons a l ih =>
    have ha : 0 < a := hl a List.mem_cons_self
    have hsub : a.divisors ⊆ S := hS a List.mem_cons_self
    have hfilt : S.filter (fun d => d ∣ a) = a.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨_, hd⟩ => ⟨hd, ha.ne'⟩, fun h => ⟨hsub (Nat.mem_divisors.mpr h), h.1⟩⟩
    have hhead : (Polynomial.X ^ a - 1 : Polynomial ℚ) =
        ∏ d ∈ S, (Polynomial.cyclotomic d ℚ) ^ (if decide (d ∣ a) then 1 else 0) := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one ha ℚ, ← hfilt, Finset.prod_filter]
      refine Finset.prod_congr rfl fun d _ => ?_
      by_cases h : d ∣ a <;> simp [h]
    rw [show binomialProduct (a :: l) = (Polynomial.X ^ a - 1) * binomialProduct l from rfl,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one,
      ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
         (fun x hx => hS x (List.mem_cons_of_mem _ hx)),
      hhead, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [← pow_add, List.countP_cons]
    by_cases h : d ∣ a <;> simp [h, Nat.add_comm]

private theorem dvd_binomialProduct_iff {as bs : List ℕ} (hw : WellFormed (as, bs)) :
    binomialProduct as ∣ binomialProduct bs ↔
      ∀ d : ℕ, 0 < d →
        as.countP (fun a => decide (d ∣ a)) ≤ bs.countP (fun b => decide (d ∣ b)) := by
  let S : Finset ℕ := (as ++ bs).toFinset.biUnion Nat.divisors
  have hSa : ∀ a ∈ as, a.divisors ⊆ S := fun a ha =>
    Finset.subset_biUnion_of_mem Nat.divisors (List.mem_toFinset.mpr (List.mem_append_left _ ha))
  have hSb : ∀ b ∈ bs, b.divisors ⊆ S := fun b hb =>
    Finset.subset_biUnion_of_mem Nat.divisors (List.mem_toFinset.mpr (List.mem_append_right _ hb))
  rw [← Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective
        (binomialProduct_monic hw.1),
      map_binomialProduct_rat hw.1 hSa, map_binomialProduct_rat hw.2 hSb]
  constructor
  · intro hdvd d hd
    by_cases hmem : d ∈ S
    · have hda : (Polynomial.cyclotomic d ℚ) ^ (as.countP fun a => decide (d ∣ a)) ∣
          ∏ k ∈ S, (Polynomial.cyclotomic k ℚ) ^ (bs.countP fun b => decide (k ∣ b)) :=
        (Finset.dvd_prod_of_mem _ hmem).trans hdvd
      rw [← Finset.mul_prod_erase _ _ hmem] at hda
      have hcop : IsCoprime
          ((Polynomial.cyclotomic d ℚ) ^ (as.countP fun a => decide (d ∣ a)))
          (∏ k ∈ S.erase d,
            (Polynomial.cyclotomic k ℚ) ^ (bs.countP fun b => decide (k ∣ b))) :=
        IsCoprime.pow_left (IsCoprime.prod_right fun k hk =>
          (Polynomial.cyclotomic.isCoprime_rat (Finset.ne_of_mem_erase hk).symm).pow_right)
      have hpow := hcop.dvd_of_dvd_mul_right hda
      have hdeg := Polynomial.natDegree_le_of_dvd hpow
        (pow_ne_zero _ (Polynomial.cyclotomic_ne_zero d ℚ))
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        Polynomial.natDegree_cyclotomic] at hdeg
      exact Nat.le_of_mul_le_mul_right hdeg (Nat.totient_pos.mpr hd)
    · have hzero : as.countP (fun a => decide (d ∣ a)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha hda
        exact hmem (hSa a ha (Nat.mem_divisors.mpr ⟨of_decide_eq_true hda, (hw.1 a ha).ne'⟩))
      omega
  · intro h
    refine Finset.prod_dvd_prod_of_dvd _ _ fun d hd => ?_
    obtain ⟨_, _, hdx⟩ := Finset.mem_biUnion.mp hd
    exact pow_dvd_pow _ (h d (Nat.pos_of_mem_divisors hdx))

private theorem feasible_iff_exists_divisor {as bs : List ℕ} (hw : WellFormed (as, bs)) :
    NonDivisibilityOfCyclotomicTypeProductsFeasible (as, bs) ↔
      ∃ d : ℕ, 0 < d ∧
        bs.countP (fun b => decide (d ∣ b)) < as.countP (fun a => decide (d ∣ a)) := by
  unfold NonDivisibilityOfCyclotomicTypeProductsFeasible
  rw [dvd_binomialProduct_iff hw]
  push Not
  rfl

/-! ### The certificate check -/

-- The certificate `(d, qa, bCert)` of the instance `(a, b)` is accepted when all entries of `a`
-- and `b` and the divisor `d` are positive; `qa` is as long as `a`, and `q = 0` or `d * q = aᵢ` for
-- each of its entries `q`; `bCert` is as long as `b`, and `r = 0` or both `r < d` and
-- `d * q + r = bⱼ` for each of its entries `(r, q)`; and `bCert` has fewer zero remainders than
-- `qa` has nonzero entries.
private def verify (z : NonDivisibilityOfCyclotomicTypeProductsInstance × Cert) : Bool :=
  z.1.1.all (fun a => decide (0 < a)) && z.1.2.all (fun b => decide (0 < b)) &&
    decide (0 < z.2.1) &&
    decide (z.2.2.1.length = z.1.1.length) &&
    (z.2.2.1.zip z.1.1).all (fun p => decide (p.1 = 0) || decide (z.2.1 * p.1 = p.2)) &&
    decide (z.1.2.length = z.2.2.2.length) &&
    (z.1.2.zip z.2.2.2).all (fun p => decide (p.2.1 = 0) ||
      (decide (p.2.1 < z.2.1) && decide (z.2.1 * p.2.2 + p.2.1 = p.1))) &&
    decide (z.2.2.2.countP (fun p => decide (p.1 = 0)) < z.2.2.1.countP fun q => !decide (q = 0))

attribute [local fun_prop] PolyRaw.zip

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [List.countP_eq_length_filter]
  fun_prop

private theorem countP_le_of_zip {α β : Type} {l₁ : List α} {l₂ : List β}
    {p : α → Bool} {q : β → Bool} (hlen : l₁.length = l₂.length)
    (h : ∀ x ∈ l₁.zip l₂, p x.1 = true → q x.2 = true) :
    l₁.countP p ≤ l₂.countP q := by
  have h₁ := List.countP_map (p := p) (f := Prod.fst) (l := l₁.zip l₂)
  have h₂ := List.countP_map (p := q) (f := Prod.snd) (l := l₁.zip l₂)
  rw [List.map_fst_zip hlen.le] at h₁
  rw [List.map_snd_zip hlen.ge] at h₂
  rw [h₁, h₂]
  exact List.countP_mono_left h

private theorem sound {i : NonDivisibilityOfCyclotomicTypeProductsInstance} {c : Cert}
    (h : verify (i, c) = true) :
    WellFormed i ∧ NonDivisibilityOfCyclotomicTypeProductsFeasible i := by
  simp only [verify, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hd⟩, hlenA⟩, hokA⟩, hlenB⟩, hokB⟩, hlt⟩ := h
  refine ⟨⟨ha, hb⟩, (feasible_iff_exists_divisor ⟨ha, hb⟩).mpr ⟨c.1, hd, ?_⟩⟩
  refine ((countP_le_of_zip hlenB fun p hp hdb => ?_).trans_lt hlt).trans_le
    (countP_le_of_zip hlenA fun p hp hq => ?_)
  · rw [decide_eq_true_eq] at hdb ⊢
    rcases hokB p hp with h0 | ⟨hrlt, heq⟩
    · exact h0
    · rw [← heq, Nat.dvd_add_right (Nat.dvd_mul_right _ _)] at hdb
      exact Nat.eq_zero_of_dvd_of_lt hdb hrlt
  · rcases hokA p hp with h0 | heq
    · simp [h0] at hq
    · exact decide_eq_true ⟨p.1, heq.symm⟩

/-! ### Certificate length bound -/

-- If `f` maps each number `n` to a value whose encoding, framed as a list entry, is at most `k`
-- times as long as that of `n`, then mapping `f` over a list makes its encoding at most `k` times
-- longer.
private theorem length_encode_map_le {α : Type} [BitstringEncoding α] {f : ℕ → α} {k : ℕ}
    (h : ∀ n, 2 * (bitEncode (f n)).length + 1 ≤ k * (2 * n.size + 1)) (l : List ℕ) :
    (bitEncode (l.map f)).length ≤ k * (bitEncode l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.map_cons, PolyTimeKit.length_bitEncode_cons, PolyTimeKit.length_bitEncode_cons,
      BinaryNatEncoding.length_bitEncode, Nat.mul_add]
    exact Nat.add_le_add (h a) ih

/-! ### Membership in NP -/

-- For a well-formed instance `(a, b)` whose first product does not divide the second, some positive
-- `d` divides more entries of `a` than of `b`. The certificate has `q = aᵢ / d` where `d ∣ aᵢ` and
-- `q = 0` elsewhere, and `(r, q) = (bⱼ % d, bⱼ / d)`. Since `d` divides some `aᵢ`, its encoding is
-- at most four times as long as that of the instance.
private theorem complete {i : NonDivisibilityOfCyclotomicTypeProductsInstance} (hw : WellFormed i)
    (hf : NonDivisibilityOfCyclotomicTypeProductsFeasible i) :
    ∃ c : Cert, verify (i, c) = true ∧ (bitEncode c).length ≤ 4 * (bitEncode i).length := by
  obtain ⟨as, bs⟩ := i
  obtain ⟨d, hd, hlt⟩ := (feasible_iff_exists_divisor hw).mp hf
  obtain ⟨a₀, ha₀, hda₀⟩ := List.countP_pos_iff.mp (Nat.zero_lt_of_lt hlt)
  let f : ℕ → ℕ := fun a => if d ∣ a then a / d else 0
  let g : ℕ → ℕ × ℕ := fun b => (b % d, b / d)
  refine ⟨(d, as.map f, bs.map g), ?_, ?_⟩
  · have hA : (as.map f).countP (fun q => !decide (q = 0)) = as.countP fun a => decide (d ∣ a) := by
      rw [List.countP_map]
      refine List.countP_congr fun a ha => ?_
      have := hw.1 a ha
      by_cases hda : d ∣ a
      · simp [f, hda, Nat.div_eq_zero_iff, hd.ne', Nat.le_of_dvd this hda]
      · simp [f, hda]
    have hB : (bs.map g).countP (fun p => decide (p.1 = 0)) =
        bs.countP fun b => decide (d ∣ b) := by
      simp only [List.countP_map, g, Function.comp_def, Nat.dvd_iff_mod_eq_zero]
    simp only [verify, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.length_map, ← List.map_prod_left_eq_zip, ← List.map_prod_right_eq_zip,
      List.forall_mem_map, hA, hB, hlt, hd, and_true]
    refine ⟨⟨hw, fun a _ => ?_⟩, fun b _ => .inr ⟨Nat.mod_lt b hd, Nat.div_add_mod b d⟩⟩
    by_cases hda : d ∣ a
    · exact .inr (by simp [f, hda, Nat.mul_div_cancel'])
    · exact .inl (by simp [f, hda])
  · have hA := length_encode_map_le (f := f) (k := 1) (fun n => by
      have h₁ : f n ≤ n := by
        dsimp only [f]
        split
        exacts [Nat.div_le_self n d, Nat.zero_le n]
      have h₂ := Nat.size_le_size h₁
      rw [BinaryNatEncoding.length_bitEncode]
      omega) as
    have hB := length_encode_map_le (f := g) (k := 3) (fun n => by
      have h₁ := Nat.size_le_size (Nat.mod_le n d)
      have h₂ := Nat.size_le_size (Nat.div_le_self n d)
      simp only [g, PolyTimeKit.length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega) bs
    have h₀ := PolyTimeKit.length_bitEncode_le_of_mem ha₀
    have h₁ := Nat.size_le_size (Nat.le_of_dvd (hw.1 a₀ ha₀) (of_decide_eq_true hda₀))
    simp only [PolyTimeKit.length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at h₀ ⊢
    omega

/-- **NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem nonDivisibilityOfCyclotomicTypeProducts_mem_NP :
    nonDivisibilityOfCyclotomicTypeProductsDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list hn) (polyCanonical_list hn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list hn)
      (polyCanonical_list (polyCanonical_prod hn hn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_list (polyDecodable_prod dn dn))))
    (P := fun i => WellFormed i ∧ NonDivisibilityOfCyclotomicTypeProductsFeasible i)
    (fun x => ?_) polyVerify (fun _ _ => sound) (4 * Polynomial.X) fun i h => ?_
  · cases h : bitDecode (α := NonDivisibilityOfCyclotomicTypeProductsInstance) x <;>
      simp [nonDivisibilityOfCyclotomicTypeProductsDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProducts
