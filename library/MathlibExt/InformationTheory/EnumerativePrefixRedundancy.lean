/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PrefixFree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
import MathlibExt.Data.BitEncoding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open MathlibExt.InformationTheory Real Finset

private lemma headers {A : Type*} (a b c d r : List A) (h : a ++ b ++ r = c ++ d)
    (len : a.length = c.length) : a = c := by
  have z := congrArg (List.take a.length) h
  rw [List.append_assoc] at z
  simpa only [List.take_left,← len,List.take_append_of_le_length (le_of_eq len),
    List.take_of_length_le (le_of_eq len.symm)] using z

-- The proof builds the code explicitly: a header of `Nat.clog 2 (n + 1)` bits holding `S.card`,
-- followed by the index of `S` in a fixed enumeration of the subsets of that size.
/-- **A prefix code with weight-class lengths and logarithmic redundancy.**
Identify a binary block of length $n$ with its set $S$ of one-positions, and let
$b=\lceil\log_2(n+1)\rceil$. There is a prefix-free binary code on these sets that gives each
$S$ a codeword of exactly $b+\lceil\log_2\binom n{|S|}\rceil$ bits; in particular, the empty
set (the all-zero block) receives a codeword of exactly $b$ bits. The same code satisfies the
following for every law $p$ on the sets that is nonnegative, sums to $1$ and gives equal mass
to sets of equal size: the mean codeword length $\sum_S p(S)\,\ell(S)$, where $\ell(S)$ is
the length of the codeword of $S$, is at most the entropy $\sum_S -p(S)\log_2 p(S)$ plus
$b+1$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.14(a,b), pp. 268–269. Part (a) asks to verify that
the weight-then-index code, whose codewords have exactly these lengths, is a prefix code;
part (b) asks for a mean-length bound when the bits are i.i.d. Bernoulli. The bound for every
finite law constant on weight classes is derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem enumerative_prefix_redundancy (n : ℕ) :
    ∃ code : Finset (Fin n) → List Bool, IsPrefixFree code ∧
      (∀ S, (code S).length = Nat.clog 2 (n + 1) + Nat.clog 2 (n.choose S.card)) ∧
      (code ∅).length = Nat.clog 2 (n + 1) ∧
      ∀ p : Finset (Fin n) → ℝ, (∀ S, 0 ≤ p S) → (∑ S, p S) = 1 →
        (∀ S T, S.card = T.card → p S = p T) →
        (∑ S, p S * (code S).length) ≤
          (∑ S, -p S * logb 2 (p S)) + Nat.clog 2 (n + 1) + 1 := by
  classical
  let C := fun k => (univ : Finset (Fin n)).powersetCard k
  have cardC (k : ℕ) : (C k).card = n.choose k := by simp [C]
  have member (S : Finset (Fin n)) : S ∈ C S.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  let idx := fun k => Fintype.equivFin ↥(C k)
  let head := fun k => Nat.toBitsBE (Nat.clog 2 (n+1)) k
  let tail := fun (k : ℕ) (S : C k) => Nat.toBitsBE (Nat.clog 2 (n.choose k)) (idx k S).val
  let code := fun S : Finset (Fin n) => head S.card ++ tail S.card ⟨S,member S⟩
  have sz S : (code S).length = Nat.clog 2 (n+1)+Nat.clog 2 (n.choose S.card) := by
    simp [code,head,tail]
  have getH S : Nat.ofBitsBE (head (card (α := Fin n) S))=S.card := by
    apply Nat.ofBitsBE_toBitsBE_of_lt
    have h : S.card ≤ n := by simpa using card_le_univ S
    exact (Nat.lt_succ_of_le h).trans_le (Nat.le_pow_clog (by decide : 1<2) _)
  have getT (k : ℕ) (S : C k) : Nat.ofBitsBE (tail k S) = (idx k S).val := by
    apply Nat.ofBitsBE_toBitsBE_of_lt
    have z := (idx k S).isLt
    have cc : Fintype.card ↥(C k) = n.choose k := by rw [Fintype.card_coe,cardC]
    exact (z.trans_le cc.le).trans_le (Nat.le_pow_clog (by decide : 1<2) _)
  have free : IsPrefixFree code := by
    intro S T ne h; obtain ⟨r,hr⟩ := h
    have he : head S.card=head T.card := headers _ _ _ _ r hr (by simp [head])
    have eq : S.card=T.card := by simpa only [getH] using congrArg Nat.ofBitsBE he
    have len := congrArg List.length hr
    simp only [List.length_append,sz,eq] at len
    have nil : r=[] := List.length_eq_zero_iff.mp (by omega)
    rw [nil,List.append_nil] at hr
    have te : tail T.card ⟨T,member T⟩ = tail S.card ⟨S,member S⟩ := by
      change head S.card ++ _ = head T.card ++ _ at hr
      rw [he] at hr;exact (List.append_cancel_left hr).symm
    have aux (k j : ℕ) (s : C k) (t : C j) (e : k=j) (h : tail k s=tail j t) : s.val=t.val := by
      subst j
      apply congrArg Subtype.val;apply (idx k).injective;apply Fin.ext
      simpa only [getT] using congrArg Nat.ofBitsBE h
    exact ne (aux _ _ _ _ eq te.symm)
  refine ⟨code,free,sz,by simp [sz],?_⟩
  intro p hp pn exch
  have point (S : Finset (Fin n)) : p S * (code S).length ≤
      -p S * logb 2 (p S) + p S*((Nat.clog 2 (n+1):ℝ)+1) := by
    rcases (hp S).eq_or_lt with z | pos
    · simp [← z]
    have bound : (n.choose S.card:ℝ)*p S ≤ 1 := by
      have e : (∑ T ∈ C S.card, p T)=(C S.card).card*p S := by
        calc _ = ∑ _T ∈ C S.card, p S := sum_congr rfl fun T ht =>
                    exch T S (mem_powersetCard.mp ht).2
             _ = _ := by simp [nsmul_eq_mul]
      rw [← pn,← cardC,← e];exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun T _ _ => hp T)
    have cp : 0<n.choose S.card := by rw [← cardC];exact card_pos.mpr ⟨S,member S⟩
    have c1 : (1:ℝ) ≤ n.choose S.card := by exact_mod_cast cp
    have logle : logb 2 (n.choose S.card) ≤ -logb 2 (p S) := by
      rw [← logb_inv];apply logb_le_logb_of_le (by norm_num) (by positivity)
      simpa only [one_div] using (le_div_iff₀ pos).mpr bound
    have ceil := Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ)<2) c1)
    have e : ⌈logb 2 (n.choose S.card)⌉₊ = Nat.clog 2 (n.choose S.card) :=
      natCeil_logb_natCast 2 _
    rw [e] at ceil;rw [sz];push_cast;nlinarith [mul_le_mul_of_nonneg_left logle pos.le,
      mul_le_mul_of_nonneg_left ceil.le pos.le]
  have b := sum_le_sum (s := univ) fun S _ => point S
  rw [sum_add_distrib,← sum_mul,pn,one_mul] at b;linarith

end InformationTheory
