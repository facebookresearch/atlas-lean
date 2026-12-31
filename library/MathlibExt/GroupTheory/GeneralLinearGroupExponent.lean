/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.Ring

/-!
# Exponent of the general linear group over a prime field

For prime $p$ and $m \ge 1$, we compute the exponent of $\mathrm{GL}_m(\mathbb F_p)$
in terms of the least common multiple of $p^d-1$ for $1 \le d \le m$, then express that
least common multiple as a product of cyclotomic values. For the upper bound we work
with irreducible factors of the characteristic polynomial over $\mathbb F_p$.
-/

@[expose] public section

namespace MetaMathlibExt

section
open Polynomial

/-- For natural numbers $p$ and $k$, the absolute value of $\Phi_k(p)$. -/
private noncomputable abbrev cycVal (p k : ℕ) : ℕ := ((cyclotomic k ℤ).eval (p : ℤ)).natAbs

private theorem coe_cycVal {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (cycVal p k : ℤ) = (cyclotomic k ℤ).eval (p : ℤ) :=
  Int.natAbs_of_nonneg (cyclotomic_pos' k (by exact_mod_cast hp.one_lt)).le

private theorem prod_cycVal {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∏ k ∈ n.divisors, cycVal p k = p ^ n - 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_prod, Nat.cast_sub (Nat.one_le_pow n p hp.pos),
    Finset.prod_congr rfl fun k _ => coe_cycVal hp k, ← eval_prod,
    prod_cyclotomic_eq_X_pow_sub_one hn]
  simp

/-- For natural $p$ and positive $k$, if a prime $q$ divides $|\Phi_k(p)|$, then
$k = q^a l$ for some natural numbers $a,l$ such that $p$ is a primitive $l$-th root
of unity modulo $q$. -/
private theorem exists_eq_pow_mul {p q k : ℕ} [Fact q.Prime] (hk : k ≠ 0) (h : q ∣ cycVal p k) :
    ∃ a l, k = q ^ a * l ∧ IsPrimitiveRoot (p : ZMod q) l := by
  obtain ⟨a, l, hl, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk q (Fact.out : q.Prime).ne_one
  have : NeZero (l : ZMod q) := NeZero.of_not_dvd _ hl
  refine ⟨a, l, rfl, (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := q) (k := a)).1 ?_⟩
  rw [IsRoot, ← Int.cast_natCast, ← eq_intCast (Int.castRingHom _), cyclotomic.eval_apply,
    eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd.2 h

private theorem coprime_cycVal {p k n : ℕ} (hk : k ≠ 0) (hkn : k < n) (hdvd : ¬ k ∣ n) :
    (cycVal p k).Coprime (cycVal p n) := by
  refine Nat.coprime_of_dvd fun q hq h h' => hdvd ?_
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, l, rfl, hl⟩ := exists_eq_pow_mul hk h
  obtain ⟨b, m, rfl, hm⟩ := exists_eq_pow_mul (by omega) h'
  obtain rfl := hl.unique hm
  exact mul_dvd_mul_right (pow_dvd_pow q ((Nat.pow_lt_pow_iff_right hq.one_lt).1
    (lt_of_mul_lt_mul_right hkn (Nat.zero_le _))).le) _

private theorem lcm_eq_prod_cycVal {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (Finset.range m).lcm (fun i => p ^ (i + 1) - 1) = ∏ k ∈ Finset.Icc 1 m, cycVal p k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : (m + 1).divisors = insert (m + 1) ((Finset.Icc 1 m).filter (· ∣ m + 1)) :=
      (Nat.insert_self_properDivisors m.succ_ne_zero).symm
    have hc : (cycVal p (m + 1)).Coprime
        (∏ k ∈ (Finset.Icc 1 m).filter (¬ · ∣ m + 1), cycVal p k) :=
      Nat.Coprime.prod_right fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        exact (coprime_cycVal (by omega) (by omega) hk.2).symm
    rw [Finset.range_add_one, Finset.lcm_insert, ih, ← prod_cycVal hp m.succ_pos, hd,
      Finset.prod_insert (by simp), Finset.prod_Icc_succ_top (by omega),
      ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 m) (· ∣ m + 1), mul_comm (cycVal p _)]
    exact (Nat.lcm_mul_left _ _ _).trans (by rw [hc.lcm_eq_mul]; ring)

/-- Let $p$ be prime and let $m,L$ be natural numbers such that $p^d-1$ divides $L$ for
$1 \le d \le m$. If $f$ over $\mathbb F_p$ has nonzero constant term and degree at most
$m$, then $f$ divides $(X^L-1)^{\deg f}$. -/
private theorem dvd_X_pow_sub_one_pow {p m L : ℕ} [Fact p.Prime]
    (hL : ∀ d, d ≠ 0 → d ≤ m → p ^ d - 1 ∣ L) (f : (ZMod p)[X]) :
    ¬ X ∣ f → f.natDegree ≤ m → f ∣ (X ^ L - 1) ^ f.natDegree := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => exact fun _ _ => hu.dvd
  | mul a i ha hi ih =>
    intro hX hm
    have hd := hi.natDegree_pos
    rw [natDegree_mul hi.ne_zero ha] at hm ⊢
    rw [pow_add]
    refine mul_dvd_mul (dvd_pow ?_ hd.ne') (ih (fun h => hX (h.mul_left i)) (by omega))
    have h := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := i.natDegree)).1 dvd_rfl
    rw [Nat.card_zmod, show (X : (ZMod p)[X]) ^ p ^ i.natDegree - X =
      X * (X ^ (p ^ i.natDegree - 1) - 1) by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (NeZero.one_le)]] at h
    have hiX : ¬ i ∣ X := fun h => hX (((hi.dvd_comm irreducible_X).1 h).mul_right a)
    exact ((hi.prime.dvd_or_dvd h).resolve_left hiX).trans
      (dvd_pow_sub_one_of_dvd (hL _ hd.ne' (by omega)))

private theorem pow_eq_one {p m L : ℕ} [Fact p.Prime]
    (hL : ∀ d, d ≠ 0 → d ≤ m → p ^ d - 1 ∣ L) (g : Matrix.GeneralLinearGroup (Fin m) (ZMod p)) :
    g ^ (p ^ Nat.clog p m * L) = 1 := by
  have hdeg : g.val.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hX : ¬ X ∣ g.val.charpoly := by
    intro h
    have hdet := Matrix.det_eq_sign_charpoly_coeff g.val
    rw [X_dvd_iff.1 h, mul_zero] at hdet
    exact (g.isUnit.map Matrix.detMonoidHom).ne_zero hdet
  have h := dvd_X_pow_sub_one_pow hL g.val.charpoly hX hdeg.le
  rw [hdeg] at h
  obtain ⟨q, hq⟩ := h.trans (pow_dvd_pow _ (Nat.le_pow_clog (Fact.out : p.Prime).one_lt m))
  rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_comm] at hq
  replace hq := congrArg (aeval g.val) hq
  rw [map_mul, Matrix.aeval_self_charpoly, zero_mul, map_sub, map_pow, aeval_X, map_one,
    sub_eq_zero] at hq
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hq)

/-- Let $p$ be a prime and let $R$ be a ring equipped with a finite-dimensional
$\mathbb{F}_p$-algebra structure of dimension $m$. The order of every unit of $R$ divides the
exponent of $\mathrm{GL}_m(\mathbb{F}_p)$, since left multiplication embeds $R^\times$ into it. -/
private theorem orderOf_unit_dvd_exponent_GL {p m : ℕ} [Fact p.Prime] {R : Type*} [Ring R]
    [Algebra (ZMod p) R] [Module.Finite (ZMod p) R]
    (hfr : Module.finrank (ZMod p) R = m) (u : Rˣ) :
    orderOf u ∣ Monoid.exponent (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) := by
  let b := Module.finBasisOfFinrankEq (ZMod p) R hfr
  let f : R →* Matrix (Fin m) (Fin m) (ZMod p) :=
    (Algebra.leftMulMatrix b).toRingHom.toMonoidHom
  have hf : Function.Injective (Units.map f) :=
    Units.map_injective (Algebra.leftMulMatrix_injective b)
  rw [← orderOf_injective _ hf u]
  exact Monoid.order_dvd_exponent _

private theorem pow_sub_one_dvd_exponent {p m d : ℕ} [Fact p.Prime] (hd : d ≠ 0) (hdm : d ≤ m) :
    p ^ d - 1 ∣ Monoid.exponent (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) := by
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField p d)ˣ)
  have h := orderOf_unit_dvd_exponent_GL (p := p) (m := m)
    (R := GaloisField p d × (Fin (m - d) → ZMod p))
    (by rw [Module.finrank_prod, GaloisField.finrank p hd]; simp [hdm])
    (Units.map (MonoidHom.inl _ _) ζ)
  rwa [orderOf_injective _ (Units.map_injective fun _ _ h => congrArg Prod.fst h),
    hζ, Nat.card_units, GaloisField.card p d hd] at h

private theorem pow_clog_dvd_exponent {p m : ℕ} [hp : Fact p.Prime] (hm : 0 < m) :
    p ^ Nat.clog p m ∣ Monoid.exponent (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) := by
  obtain rfl | hm := Nat.eq_or_lt_of_le hm
  · rw [Nat.clog_one_right, pow_zero]
    exact one_dvd _
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos hp.out.one_lt hm).ne'
  have hlt := Nat.pow_pred_clog_lt_self p hm
  have hle := Nat.le_pow_clog hp.out.one_lt m
  rw [hc] at hlt hle ⊢
  have hmon : (X ^ m : (ZMod p)[X]).Monic := monic_X_pow m
  let R := AdjoinRoot (X ^ m : (ZMod p)[X])
  let x : R := AdjoinRoot.root _
  have hx (j : ℕ) : x ^ j = 0 ↔ m ≤ j := by
    change AdjoinRoot.root _ ^ j = 0 ↔ _
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero,
      pow_dvd_pow_iff X_ne_zero not_isUnit_X]
  have : Nontrivial R := AdjoinRoot.nontrivial _ (by rw [degree_X_pow]; exact_mod_cast (by omega))
  have : CharP R p := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod p) R)) p
  have := (AdjoinRoot.powerBasis' hmon).finite
  have hu : IsUnit (1 + x) := IsNilpotent.isUnit_one_add ⟨m, (hx m).2 le_rfl⟩
  have hpow (k : ℕ) : hu.unit ^ p ^ k = 1 ↔ m ≤ p ^ k := by
    rw [← hx, Units.ext_iff, Units.val_pow_eq_pow_val, hu.unit_spec, add_pow_char_pow]
    simp
  rw [← orderOf_eq_prime_pow (mt (hpow c).1 hlt.not_ge) ((hpow _).2 hle)]
  exact orderOf_unit_dvd_exponent_GL
    ((AdjoinRoot.powerBasis' hmon).finrank.trans (natDegree_X_pow m)) _

/-- **Exponent of the general linear group over a prime field.** Let $p$ be a prime and let
$m \ge 1$. The exponent of the group $\mathrm{GL}_m(\mathbb{F}_p)$ of invertible $m \times m$
matrices over $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ is

$$p^{\lceil \log_p m \rceil} \cdot \operatorname{lcm}(p - 1, p^2 - 1, \dots, p^m - 1),$$

and this number equals $p^{\lceil \log_p m \rceil} \prod_{k=1}^{m} \Phi_k(p)$, where $\Phi_k$
denotes the $k$-th cyclotomic polynomial.

Proves `Wanted` entry `generalLinearGroup_exponent_eq_lcm_eq_cyclotomicProduct`.

Source: Eugene Karolinsky and Dmytro Seliutin, *Carmichael Numbers for GL(m)*,
Journal of Integer Sequences 23 (2020), Article 20.10.6,
<https://cs.uwaterloo.ca/journals/JIS/VOL23/Karolinsky/kar2.tex>,
Theorem `fermat_matr` (quoting J. B. Marshall, *On the extension of Fermat's
theorem to matrices of order n*, Proc. Edinb. Math. Soc. 6 (1939), and
I. Niven, *Fermat's theorem for matrices*, Duke Math. J. 15 (1948)), lines
139-144; the lcm/cyclotomic identity is the paper's Proposition, lines
113-118.
-/
theorem generalLinearGroup_exponent_eq_lcm_eq_cyclotomicProduct
    (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    Monoid.exponent (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) =
        p ^ Nat.clog p m * (Finset.range m).lcm (fun i => p ^ (i + 1) - 1) ∧
      ((p ^ Nat.clog p m * (Finset.range m).lcm (fun i => p ^ (i + 1) - 1) : ℕ) : ℤ) =
        (p : ℤ) ^ Nat.clog p m *
          ∏ k ∈ Finset.Icc 1 m, (Polynomial.cyclotomic k ℤ).eval (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Nat.dvd_antisymm ?_ ?_, ?_⟩
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    apply pow_eq_one
    intro d hd hdm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    exact Finset.dvd_lcm (f := fun i => p ^ (i + 1) - 1) (Finset.mem_range.2 hdm)
  · have hc : (p ^ Nat.clog p m).Coprime ((Finset.range m).lcm fun i => p ^ (i + 1) - 1) := by
      refine Nat.Coprime.coprime_dvd_right (Finset.lcm_dvd_prod _ _) ?_
      refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.pow_left _ ?_
      refine Nat.Coprime.coprime_dvd_left (dvd_pow_self p i.succ_ne_zero) ?_
      exact (Nat.coprime_self_sub_right (Nat.one_le_pow _ _ hp.pos)).2 (Nat.coprime_one_right _)
    refine hc.mul_dvd_of_dvd_of_dvd (pow_clog_dvd_exponent hm) (Finset.lcm_dvd ?_)
    exact fun i hi => pow_sub_one_dvd_exponent i.succ_ne_zero (Finset.mem_range.1 hi)
  · rw [lcm_eq_prod_cycVal hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    exact congrArg _ (Finset.prod_congr rfl fun k _ => coe_cycVal hp k)

end
end MetaMathlibExt
