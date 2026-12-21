/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.SecretSharing.Additive
public import Mathlib.Data.ZMod.ValMinAbs
import CSLibExt.Crypto.Framework.DifferenceLemma

/-!
# Local truncation of two-party additive shares

Let $x$ be a residue modulo $2^\ell$ that represents an integer of absolute value at most
$2^{\ell_x}$: its representative in $[0, 2^\ell)$ lies in $[0, 2^{\ell_x}]$ or in
$[2^\ell - 2^{\ell_x}, 2^\ell)$. Share it additively between two parties as $x_0 = x + r$ and
$x_1 = -r$. Without interaction, party zero truncates $x_0$ by $\ell_D$ bits as a nonnegative
number and party one truncates $x_1$ as a nonpositive one. Whenever
$2^{\ell_x} \le r < 2^\ell - 2^{\ell_x}$, the sum $x + r$ does not wrap modulo $2^\ell$ if
$x \le 2^{\ell_x}$ and wraps exactly once otherwise, and the truncated shares add up to the
truncation of $x$ plus a carry $c \in \{0, 1\}$ between low parts in the first case, and minus
such a carry in the second. At most $2^{\ell_x + 1}$ values of $r$ lie outside that interval, so the
reconstruction is the truncation of $x$ up to $\pm 1$ with probability at least
$1 - 2^{\ell_x + 1 - \ell}$ over the uniform seed of the additive sharing.

The lemmas that `local_share_truncation` uses need neither $\ell > \ell_x + 1$ nor
$\ell_D \le \ell_x$; `local_share_truncation` keeps both hypotheses to state the source's
theorem as written, and `truncTarget_eq_tdiv_valMinAbs` assumes $\ell \ge \ell_x + 1$.

## Main definitions

* `truncShare₀`, `truncShare₁`: the two parties' local truncations.
* `truncTarget`: the truncation of $x$, read as a signed number: for $\ell \ge \ell_x + 1$, in the
  range of $x$, it truncates the signed representative `ZMod.valMinAbs x` toward zero
  (`truncTarget_eq_tdiv_valMinAbs`).

## Main statement

* `local_share_truncation`: for $\ell > \ell_x + 1$, $\ell_D \le \ell_x$ and $x$ in
  $[0, 2^{\ell_x}] \cup [2^\ell - 2^{\ell_x}, 2^\ell)$, the reconstruction is the truncation of
  $x$ up to $\pm 1$ whenever $2^{\ell_x} \le r < 2^\ell - 2^{\ell_x}$, so with probability at
  least $1 - 2^{\ell_x + 1 - \ell}$ over the additive sharing of $x$.

## References

* Payman Mohassel and Yupeng Zhang, *SecureML: A System for Scalable Privacy-Preserving Machine
  Learning*, IEEE Symposium on Security and Privacy 2017: §II for additive sharing, and §IV-A,
  Theorem 1, with its proof in Appendix B.
-/

@[expose] public section

open Finset

namespace Cslib.Crypto.PPML.LocalShareTruncation

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
open Cslib.Crypto.Protocols.SecretSharing (additive_sharing_spec)

/-- **Local share truncation: party zero's truncated share.** For widths $\ell$, $\ell_D$ and a
residue $x_0$ modulo $2^\ell$, identified with its representative in $[0, 2^\ell)$, the residue
of $\lfloor x_0 / 2^{\ell_D} \rfloor$ modulo $2^\ell$.

Source: Mohassel and Zhang, *SecureML*, IEEE S&P 2017, §IV-A: $z = z_1 2^{\ell_D} + z_2$ with
$0 \le z_2 < 2^{\ell_D}$ truncates to $\lfloor z \rfloor = z_1$, and Theorem 1 truncates $x_0$ to
$\lfloor x_0 \rfloor$. -/
def truncShare₀ (ℓ ℓD : ℕ) (x₀ : ZMod (2 ^ ℓ)) : ZMod (2 ^ ℓ) :=
  (x₀.val / 2 ^ ℓD : ℕ)

/-- **Local share truncation: party one's truncated share.** For widths $\ell$, $\ell_D$ and a
residue $x_1$ modulo $2^\ell$, identified with its representative in $(0, 2^\ell]$ (so $x_1 = 0$
is read as $2^\ell$), the residue of $2^\ell - \lfloor (2^\ell - x_1) / 2^{\ell_D} \rfloor$
modulo $2^\ell$.

Source: Mohassel and Zhang, *SecureML*, IEEE S&P 2017, §IV-A, Theorem 1 (the truncated share
$2^\ell - \lfloor 2^\ell - x_1 \rfloor$); its proof in Appendix B takes $x_1 = 2^\ell - r$. -/
def truncShare₁ (ℓ ℓD : ℕ) (x₁ : ZMod (2 ^ ℓ)) : ZMod (2 ^ ℓ) :=
  (2 ^ ℓ - (2 ^ ℓ - (if x₁ = 0 then 2 ^ ℓ else x₁.val)) / 2 ^ ℓD : ℕ)

/-- **Local share truncation: the truncation target.** For widths $\ell$, $\ell_x$, $\ell_D$ and a
residue $x$ modulo $2^\ell$, identified with its representative in $[0, 2^\ell)$: the residue of
$\lfloor x / 2^{\ell_D} \rfloor$ modulo $2^\ell$ if $x \le 2^{\ell_x}$, and the residue of
$2^\ell - \lfloor (2^\ell - x) / 2^{\ell_D} \rfloor$ modulo $2^\ell$ otherwise.

Source: Mohassel and Zhang, *SecureML*, IEEE S&P 2017, §IV-A: $z = z_1 2^{\ell_D} + z_2$ with
$0 \le z_2 < 2^{\ell_D}$ truncates to $z_1$, a negative number $z$, represented as
$2^\ell - |z|$, truncates to $2^\ell - \lfloor |z| \rfloor$, and Theorem 1 takes $x$ in
$[0, 2^{\ell_x}] \cup [2^\ell - 2^{\ell_x}, 2^\ell)$. -/
def truncTarget (ℓ ℓx ℓD : ℕ) (x : ZMod (2 ^ ℓ)) : ZMod (2 ^ ℓ) :=
  if x.val ≤ 2 ^ ℓx then (x.val / 2 ^ ℓD : ℕ) else (2 ^ ℓ - (2 ^ ℓ - x.val) / 2 ^ ℓD : ℕ)

variable {ℓ ℓx ℓD : ℕ}

-- When `n ≤ 2 ^ ℓ`, the residue of the natural difference `2 ^ ℓ - n` is `-n`.
private theorem natCast_two_pow_sub {n : ℕ} (hn : n ≤ 2 ^ ℓ) :
    ((2 ^ ℓ - n : ℕ) : ZMod (2 ^ ℓ)) = -(n : ZMod (2 ^ ℓ)) := by
  rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub]

-- For `ℓ ≥ ℓx + 1`, in the range of `x`, the target truncates the signed representative
-- `ZMod.valMinAbs x`, which lies in `(-2 ^ ℓ / 2, 2 ^ ℓ / 2]`, toward zero by `ℓD` bits.
theorem truncTarget_eq_tdiv_valMinAbs (hℓ : ℓx + 1 ≤ ℓ) {x : ZMod (2 ^ ℓ)}
    (hx : x.val ≤ 2 ^ ℓx ∨ 2 ^ ℓ - 2 ^ ℓx ≤ x.val) :
    truncTarget ℓ ℓx ℓD x = ((x.valMinAbs.tdiv (2 ^ ℓD) : ℤ) : ZMod (2 ^ ℓ)) := by
  have h2 : 2 ^ ℓx * 2 ≤ 2 ^ ℓ :=
    calc 2 ^ ℓx * 2 = 2 ^ (ℓx + 1) := by ring
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  have hxlt : x.val < 2 ^ ℓ := ZMod.val_lt x
  rw [ZMod.valMinAbs_def_pos, truncTarget]
  by_cases h : x.val ≤ 2 ^ ℓx
  · rw [ite_eq_left h, ite_eq_left (by omega : x.val ≤ 2 ^ ℓ / 2), Int.natCast_tdiv_eq_ediv]
    norm_cast
  · have hneg : (x.val : ℤ) - ((2 ^ ℓ : ℕ) : ℤ) = -((2 ^ ℓ - x.val : ℕ) : ℤ) := by
      rw [Nat.cast_sub hxlt.le]
      ring
    rw [ite_eq_right h, ite_eq_right (by omega : ¬x.val ≤ 2 ^ ℓ / 2), hneg, Int.neg_tdiv,
      Int.natCast_tdiv_eq_ediv, natCast_two_pow_sub ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))]
    norm_cast
    rw [Int.cast_neg, Int.cast_natCast]

-- Party one truncates `-r` to `-⌊r / 2 ^ ℓD⌋`, for every `r`, including `r = 0`.
theorem truncShare₁_neg (r : ZMod (2 ^ ℓ)) :
    truncShare₁ ℓ ℓD (-r) = -((r.val / 2 ^ ℓD : ℕ) : ZMod (2 ^ ℓ)) := by
  have hr : 2 ^ ℓ - (if -r = 0 then 2 ^ ℓ else (-r).val) = r.val := by
    by_cases h : r = 0
    · simp [h]
    · have hr' : r.val < 2 ^ ℓ := ZMod.val_lt r
      rw [ite_eq_right (neg_ne_zero.mpr h), ZMod.neg_val, ite_eq_right h]
      omega
  rw [truncShare₁, hr, natCast_two_pow_sub ((Nat.div_le_self _ _).trans (ZMod.val_lt r).le)]

-- The carry of the low parts, as an integer that is `0` or `1`.
private theorem carry_mem (D a b : ℕ) :
    ((if D ≤ a % D + b % D then 1 else 0 : ℕ) : ℤ) ∈ ({0, 1} : Set ℤ) := by
  split_ifs <;> simp

-- Positive case: if `x ≤ 2 ^ ℓx` and `r < 2 ^ ℓ - 2 ^ ℓx`, then `x + r` does not wrap, and the
-- truncated shares of `x + r` and `-r` add up to the target plus the carry `c ∈ {0, 1}` between
-- the low parts of `x` and `r`.
theorem exists_carry_of_val_le {x r : ZMod (2 ^ ℓ)} (hx : x.val ≤ 2 ^ ℓx)
    (hr : r.val < 2 ^ ℓ - 2 ^ ℓx) :
    ∃ c ∈ ({0, 1} : Set ℤ),
      truncShare₀ ℓ ℓD (x + r) + truncShare₁ ℓ ℓD (-r) = truncTarget ℓ ℓx ℓD x + c := by
  have hsum : (x + r).val = x.val + r.val := ZMod.val_add_of_lt (by omega)
  refine ⟨_, carry_mem (2 ^ ℓD) x.val r.val, ?_⟩
  rw [truncShare₁_neg, truncShare₀, truncTarget, ite_eq_left hx, hsum,
    Nat.add_div (Nat.two_pow_pos ℓD)]
  push_cast
  ring

-- Negative case: if `2 ^ ℓx < x`, `2 ^ ℓ - 2 ^ ℓx ≤ x` and `2 ^ ℓx ≤ r`, then `x + r` wraps
-- exactly once, and the truncated shares of `x + r` and `-r` add up to the target minus the
-- carry `c ∈ {0, 1}` between the low parts of `x + r - 2 ^ ℓ` and `2 ^ ℓ - x`.
theorem exists_carry_of_lt_val {x r : ZMod (2 ^ ℓ)} (hx : 2 ^ ℓx < x.val)
    (hx' : 2 ^ ℓ - 2 ^ ℓx ≤ x.val) (hr : 2 ^ ℓx ≤ r.val) :
    ∃ c ∈ ({0, 1} : Set ℤ),
      truncShare₀ ℓ ℓD (x + r) + truncShare₁ ℓ ℓD (-r) + c = truncTarget ℓ ℓx ℓD x := by
  have hxlt : x.val < 2 ^ ℓ := ZMod.val_lt x
  have hsum : (x + r).val = r.val - (2 ^ ℓ - x.val) := by
    rw [ZMod.val_add_of_le (by omega)]
    omega
  have hr' : r.val = r.val - (2 ^ ℓ - x.val) + (2 ^ ℓ - x.val) := by omega
  refine ⟨_, carry_mem (2 ^ ℓD) (r.val - (2 ^ ℓ - x.val)) (2 ^ ℓ - x.val), ?_⟩
  rw [truncShare₁_neg, truncShare₀, truncTarget, ite_eq_right (not_le.mpr hx), hsum,
    natCast_two_pow_sub ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)), hr',
    Nat.add_div (Nat.two_pow_pos ℓD), Nat.add_sub_cancel]
  push_cast
  ring

-- The deterministic core: for `x` in `[0, 2 ^ ℓx] ∪ [2 ^ ℓ - 2 ^ ℓx, 2 ^ ℓ)` and
-- `2 ^ ℓx ≤ r < 2 ^ ℓ - 2 ^ ℓx`, the reconstruction is the target up to `e ∈ {-1, 0, 1}`.
theorem exists_error_of_mem {x r : ZMod (2 ^ ℓ)} (hx : x.val ≤ 2 ^ ℓx ∨ 2 ^ ℓ - 2 ^ ℓx ≤ x.val)
    (hr : 2 ^ ℓx ≤ r.val) (hr' : r.val < 2 ^ ℓ - 2 ^ ℓx) :
    ∃ e ∈ ({-1, 0, 1} : Set ℤ),
      truncShare₀ ℓ ℓD (x + r) + truncShare₁ ℓ ℓD (-r) = truncTarget ℓ ℓx ℓD x + e := by
  by_cases h : x.val ≤ 2 ^ ℓx
  · obtain ⟨c, hc, hc'⟩ := exists_carry_of_val_le (ℓD := ℓD) h hr'
    refine ⟨c, ?_, hc'⟩
    rcases hc with rfl | rfl <;> simp
  · obtain ⟨c, hc, hc'⟩ :=
      exists_carry_of_lt_val (ℓD := ℓD) (not_le.mp h) (hx.resolve_left h) hr
    refine ⟨-c, ?_, ?_⟩
    · rcases hc with rfl | rfl <;> simp
    · rw [← hc']
      push_cast
      ring

-- At most `2 ^ (ℓx + 1)` residues lie outside `[2 ^ ℓx, 2 ^ ℓ - 2 ^ ℓx)`.
private theorem two_pow_le_card_filter_add_two_pow (ℓ ℓx : ℕ) :
    2 ^ ℓ ≤ #{r : ZMod (2 ^ ℓ) | 2 ^ ℓx ≤ r.val ∧ r.val < 2 ^ ℓ - 2 ^ ℓx} + 2 ^ (ℓx + 1) := by
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (2 ^ ℓ))))
    fun r : ZMod (2 ^ ℓ) => 2 ^ ℓx ≤ r.val ∧ r.val < 2 ^ ℓ - 2 ^ ℓx
  rw [card_univ, ZMod.card] at hsplit
  have hout : #{r : ZMod (2 ^ ℓ) | ¬(2 ^ ℓx ≤ r.val ∧ r.val < 2 ^ ℓ - 2 ^ ℓx)} ≤
      2 ^ (ℓx + 1) :=
    calc _ ≤ #((range (2 ^ ℓx) ∪ Ico (2 ^ ℓ - 2 ^ ℓx) (2 ^ ℓ)).image
          fun n : ℕ => (n : ZMod (2 ^ ℓ))) := by
          refine card_le_card fun r hr => mem_image.mpr ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
          rw [mem_filter] at hr
          have hlt := ZMod.val_lt r
          simp only [mem_union, mem_range, mem_Ico]
          omega
      _ ≤ #(range (2 ^ ℓx) ∪ Ico (2 ^ ℓ - 2 ^ ℓx) (2 ^ ℓ)) := card_image_le
      _ ≤ #(range (2 ^ ℓx)) + #(Ico (2 ^ ℓ - 2 ^ ℓx) (2 ^ ℓ)) := card_union_le _ _
      _ ≤ 2 ^ (ℓx + 1) := by
          rw [card_range, Nat.card_Ico, pow_succ]
          omega
  omega

-- The probabilistic claim for a uniform residue `r`: for `x` in
-- `[0, 2 ^ ℓx] ∪ [2 ^ ℓ - 2 ^ ℓx, 2 ^ ℓ)`, the reconstruction is the target up to `e ∈ {-1, 0, 1}`
-- with probability at least `1 - 2 ^ (ℓx + 1) / 2 ^ ℓ`.
theorem one_sub_le_toReal_toOuterMeasure {x : ZMod (2 ^ ℓ)}
    (hx : x.val ≤ 2 ^ ℓx ∨ 2 ^ ℓ - 2 ^ ℓx ≤ x.val) :
    1 - (2 : ℝ) ^ (ℓx + 1) / 2 ^ ℓ ≤
      ((uniformOfFintype (ZMod (2 ^ ℓ))).toOuterMeasure {r | ∃ e ∈ ({-1, 0, 1} : Set ℤ),
        truncShare₀ ℓ ℓD (x + r) + truncShare₁ ℓ ℓD (-r) = truncTarget ℓ ℓx ℓD x + e}).toReal := by
  have hsub : {r : ZMod (2 ^ ℓ) | 2 ^ ℓx ≤ r.val ∧ r.val < 2 ^ ℓ - 2 ^ ℓx} ⊆
      {r | ∃ e ∈ ({-1, 0, 1} : Set ℤ),
        truncShare₀ ℓ ℓD (x + r) + truncShare₁ ℓ ℓD (-r) = truncTarget ℓ ℓx ℓD x + e} :=
    fun r hr => exists_error_of_mem hx hr.1 hr.2
  refine le_trans ?_ (ENNReal.toReal_mono ?_ (MeasureTheory.measure_mono hsub))
  · -- The probability of the interval under the uniform distribution, as a fraction.
    have hfrac : ((uniformOfFintype (ZMod (2 ^ ℓ))).toOuterMeasure
        {r | 2 ^ ℓx ≤ r.val ∧ r.val < 2 ^ ℓ - 2 ^ ℓx}).toReal =
        #{r : ZMod (2 ^ ℓ) | 2 ^ ℓx ≤ r.val ∧ r.val < 2 ^ ℓ - 2 ^ ℓx} /
          Fintype.card (ZMod (2 ^ ℓ)) := by
      rw [← Framework.winProb_map_decide_mem, Framework.winProb_map_uniform]
      simp
    rw [hfrac, ZMod.card]
    have hcard : (2 ^ ℓ : ℝ) ≤
        #{r : ZMod (2 ^ ℓ) | 2 ^ ℓx ≤ r.val ∧ r.val < 2 ^ ℓ - 2 ^ ℓx} + 2 ^ (ℓx + 1) := by
      exact_mod_cast two_pow_le_card_filter_add_two_pow ℓ ℓx
    have hpos : (0 : ℝ) < 2 ^ ℓ := by positivity
    push_cast
    rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    linarith
  · rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _

-- Party one's additive share, negated, is uniform: the privacy of additive sharing for the
-- coalition of party one alone.
private theorem map_neg_share_one (x : ZMod (2 ^ ℓ)) :
    (uniformOfFintype (Fin 1 → ZMod (2 ^ ℓ))).map
        (fun σ => -Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) 1) =
      uniformOfFintype (ZMod (2 ^ ℓ)) := by
  have hpriv : (uniformOfFintype (Fin 1 → ZMod (2 ^ ℓ))).map
      (fun σ (i : ({1} : Finset (Fin 2))) =>
        Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) i) =
      uniformOfFintype (({1} : Finset (Fin 2)) → ZMod (2 ^ ℓ)) :=
    (additive_sharing_spec (m := 1) x).2 {1} (by decide)
  let e : (({1} : Finset (Fin 2)) → ZMod (2 ^ ℓ)) ≃ ZMod (2 ^ ℓ) :=
    (Equiv.funUnique _ _).trans (Equiv.neg _)
  have hcomp : (fun σ : Fin 1 → ZMod (2 ^ ℓ) =>
      -Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) 1) =
      e ∘ fun σ (i : ({1} : Finset (Fin 2))) =>
        Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) i := by
    funext σ
    rfl
  rw [hcomp, ← PMF.map_comp, hpriv, uniformOfFintype_map_equiv]

/-- **Local truncation of two-party additive shares.** Let $\ell > \ell_x + 1$ and
$\ell_D \le \ell_x$, and let $x$ be a residue modulo $2^\ell$ whose representative in
$[0, 2^\ell)$ lies in $[0, 2^{\ell_x}] \cup [2^\ell - 2^{\ell_x}, 2^\ell)$. Write
$\tilde x_0$ for `truncShare₀`, the residue of $\lfloor x_0 / 2^{\ell_D} \rfloor$ ($x_0$ read in
$[0, 2^\ell)$), $\tilde x_1$ for `truncShare₁`, the residue of
$2^\ell - \lfloor (2^\ell - x_1) / 2^{\ell_D} \rfloor$ ($x_1$ read in $(0, 2^\ell]$), and
$\lfloor x \rfloor$ for `truncTarget`, the residue of $\lfloor x / 2^{\ell_D} \rfloor$ if
$x \le 2^{\ell_x}$ and of $2^\ell - \lfloor (2^\ell - x) / 2^{\ell_D} \rfloor$ otherwise.

1. For every residue $r$ modulo $2^\ell$ whose representative in $[0, 2^\ell)$ satisfies
   $2^{\ell_x} \le r < 2^\ell - 2^{\ell_x}$, the shares
   $x_0 = x + r$ and $x_1 = -r$ satisfy
   $\tilde x_0 + \tilde x_1 = \lfloor x \rfloor + e$ modulo $2^\ell$ for some
   $e \in \{-1, 0, 1\}$.
2. Share $x$ additively with a uniform seed $\sigma$, as in `additive_sharing_spec` with two
   parties: party zero holds $x_0 = \sigma_0$ and party one holds $x_1 = x - \sigma_0$, so
   $x_0 = x + r$ and $x_1 = -r$ for the uniform residue $r = \sigma_0 - x$. Then
   $\tilde x_0 + \tilde x_1 = \lfloor x \rfloor + e$ modulo $2^\ell$ for some
   $e \in \{-1, 0, 1\}$ with probability at least $1 - 2^{\ell_x + 1 - \ell}$.

Source: Payman Mohassel and Yupeng Zhang, *SecureML: A System for Scalable Privacy-Preserving
Machine Learning*, IEEE S&P 2017, §IV-A, Theorem 1, proved in Appendix B; additive sharing as
in their §II. -/
theorem local_share_truncation (_hℓ : ℓx + 1 < ℓ) (_hD : ℓD ≤ ℓx) {x : ZMod (2 ^ ℓ)}
    (hx : x.val ≤ 2 ^ ℓx ∨ 2 ^ ℓ - 2 ^ ℓx ≤ x.val) :
    (∀ r : ZMod (2 ^ ℓ), 2 ^ ℓx ≤ r.val → r.val < 2 ^ ℓ - 2 ^ ℓx →
      ∃ e ∈ ({-1, 0, 1} : Set ℤ),
        truncShare₀ ℓ ℓD (x + r) + truncShare₁ ℓ ℓD (-r) = truncTarget ℓ ℓx ℓD x + e) ∧
    1 - (2 : ℝ) ^ ((ℓx : ℤ) + 1 - ℓ) ≤
      ((uniformOfFintype (Fin 1 → ZMod (2 ^ ℓ))).toOuterMeasure {σ | ∃ e ∈ ({-1, 0, 1} : Set ℤ),
        truncShare₀ ℓ ℓD (Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) 0) +
          truncShare₁ ℓ ℓD (Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) 1) =
            truncTarget ℓ ℓx ℓD x + e}).toReal := by
  refine ⟨fun r hr hr' => exists_error_of_mem hx hr hr', ?_⟩
  have hpow : (2 : ℝ) ^ ((ℓx : ℤ) + 1 - ℓ) = 2 ^ (ℓx + 1) / 2 ^ ℓ := by
    rw [zpow_sub₀ two_ne_zero, show (ℓx : ℤ) + 1 = ((ℓx + 1 : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_natCast]
  -- Party zero's share is `x` minus party one's: the reconstruction of additive sharing.
  have hset : {σ : Fin 1 → ZMod (2 ^ ℓ) | ∃ e ∈ ({-1, 0, 1} : Set ℤ),
      truncShare₀ ℓ ℓD (Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) 0) +
        truncShare₁ ℓ ℓD (Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) 1) =
          truncTarget ℓ ℓx ℓD x + e} =
      (fun σ => -Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) 1) ⁻¹'
        {r | ∃ e ∈ ({-1, 0, 1} : Set ℤ),
          truncShare₀ ℓ ℓD (x + r) + truncShare₁ ℓ ℓD (-r) = truncTarget ℓ ℓx ℓD x + e} := by
    ext σ
    have hrec := (additive_sharing_spec (G := ZMod (2 ^ ℓ)) (m := 1) x).1 σ
    rw [Fin.sum_univ_two] at hrec
    have h0 : Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) 0 =
        x + -Fin.snoc (α := fun _ => ZMod (2 ^ ℓ)) σ (x - ∑ k, σ k) 1 := by
      rw [← sub_eq_add_neg]
      exact eq_sub_of_add_eq hrec
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, neg_neg, h0]
  rw [hpow, hset, ← PMF.toOuterMeasure_map_apply, map_neg_share_one]
  exact one_sub_le_toReal_toOuterMeasure hx

end Cslib.Crypto.PPML.LocalShareTruncation
