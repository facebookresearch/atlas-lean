/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Tactic

/-!
# Gcd layers in residue-class Eisenstein series

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Proposition 4.37.
-/

namespace EisensteinSeries
open UpperHalfPlane
variable {N : ℕ} [NeZero N]
private abbrev R := Fin 2 → ZMod N
private abbrev W := Fin 2 → ℤ
private def red (x : W) : R (N := N) := fun j => x j
private abbrev D (a v : R (N := N)) := {d : ℕ // 0 < d ∧ (d : ZMod N) • v = a}
private abbrev U (a : R (N := N)) := {v : W // v ≠ 0 ∧ red v = a}
omit [NeZero N] in
private lemma gcval {v : R (N := N)} (x : gammaSet N 1 v) (d : ℕ) :
    finGcdMap ((d : ℤ) • x.val) = d := by simpa using finGcdMap_smul (d : ℤ) x.2.2
omit [NeZero N] in
private lemma redscale (d : ℕ) (x : W) : red (N := N) ((d : ℤ) • x) = (d : ZMod N) • red x := by
  funext i; simp [red,Pi.smul_apply]
private noncomputable def collect (a : R (N := N)) :
    (Σ v : R (N := N), D a v × gammaSet N 1 v) → U a := fun ⟨v,d,x⟩ =>
  ⟨(d.val : ℤ) • x.val,by
    intro h; have g := gcval x d.val; rw [h] at g; simp [finGcdMap] at g; omega,
    by rw [redscale,show red x.val = v from x.2.1,d.2.2]⟩
omit [NeZero N] in
private lemma contentEquiv (a : R (N := N)) : Function.Bijective (collect a) := by
  constructor
  · rintro ⟨v,⟨d,hd,rd⟩,⟨x,rx,gx⟩⟩ ⟨v',⟨d',hd',rd'⟩,⟨x',rx',gx'⟩⟩ e
    have ex := congrArg Subtype.val e; change (d:ℤ) • x = (d':ℤ) • x' at ex
    have ed : d = d' := by
      have eg := congrArg finGcdMap ex
      rw [finGcdMap_smul _ gx,finGcdMap_smul _ gx'] at eg; simpa using eg
    subst d'; have exx : x = x' := by
      funext i; have ei := congrFun ex i; change (d:ℤ)*x i=(d:ℤ)*x' i at ei
      exact mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:ℤ)≠0) ei
    subst x'; have ev : v=v' := rx.symm.trans rx'; cases ev; rfl
  · rintro ⟨x,hx,rx⟩; let d := finGcdMap x
    have hd : 0 < d := by
      apply Nat.pos_of_ne_zero; intro e; apply hx
      have dg : (x 0).gcd (x 1) = 0 := e
      obtain ⟨h0,h1⟩ := Int.gcd_eq_zero_iff.mp dg
      funext i; fin_cases i <;> assumption
    let dpos : NeZero d := ⟨hd.ne'⟩
    have mem : x ∈ gammaSet 1 d 0 := (gammaSet_one_mem_iff _ _).mpr rfl
    let y := divIntMap d x; have xy := gammaSet_eq_gcd_mul_divIntMap mem
    have ypr : finGcdMap y = 1 := Int.isCoprime_iff_gcd_eq_one.mp (finGcdMap_div x rfl)
    have sc : (d : ZMod N) • red y = a := by rw [←redscale]; exact (congrArg red xy).symm.trans rx
    exact ⟨⟨red y,⟨d,hd,sc⟩,⟨y,rfl,ypr⟩⟩,Subtype.ext xy.symm⟩

/-- **A general level-N Eisenstein sum is a finite linear combination of primitive sums.**
For integers $N\ge1$ and $k\ge3$, $a\in(\mathbb Z/N\mathbb Z)^2$ and $\tau$ in the upper half-plane,
the sum of $(m\tau+n)^{-k}$ over the nonzero integer pairs $(m,n)\equiv a\pmod N$ converges
absolutely and equals $\sum_v c_v\,G_v(\tau)$. Here $G_v$ is the
corresponding sum over coprime pairs $(m,n)\equiv v$, and $c_v=\sum d^{-k}$ over the positive
integers $d$ with $dv\equiv a\pmod N$. Classes without a primitive representative contribute zero.
No parity factor is needed.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
version 1.31, Definition 4.36 and Proposition 4.37, p. 66. The explicit coefficients are derived
by partitioning rows according to their positive gcd; the argument also applies in odd weight. -/
public theorem _root_.ModularForm.general_eisenstein_as_restricted_residue_sums (N k : ℕ)
    [NeZero N] (hk : 3 ≤ k)
    (a : Fin 2 → ZMod N) (z : ℍ) :
    let rows := {x : Fin 2 → ℤ // x ≠ 0 ∧ (fun j => (x j : ZMod N)) = a}
    Summable (fun x : rows => ‖eisSummand k x.val z‖) ∧
      ∑' x : rows, eisSummand k x.val z = ∑ v : Fin 2 → ZMod N,
        (∑' d : {t : ℕ // 0 < t ∧ (t : ZMod N) • v = a}, ((d.val : ℂ) ^ k)⁻¹) *
          eisensteinSeries v k z := by
  classical
  intro rows; have hs := (summable_norm_eisSummand (by exact_mod_cast hk : 3 ≤ (k:ℤ)) z)
  have sum : Summable (fun x : rows => ‖eisSummand k x.val z‖) := hs.subtype _
  refine ⟨sum,?_⟩
  let e := Equiv.ofBijective (collect a) (contentEquiv a)
  let f (t : Σ v : R (N := N), D a v × gammaSet N 1 v) := eisSummand k (e t).val z
  have ss : Summable f := e.summable_iff.mpr sum.of_norm
  change (∑' x : U a, eisSummand k x.val z) = _
  rw [←e.tsum_eq (fun x => eisSummand k x.val z)]; change ∑' t, f t = _
  rw [ss.tsum_sigma,tsum_fintype]; apply Finset.sum_congr rfl; intro v _
  have w : Summable (fun d : D a v => ‖((d.val:ℂ)^k)⁻¹‖) := by
    have ks : 1 < k := by omega
    exact (show Summable (fun d : ℕ => ‖((d:ℂ)^k)⁻¹‖) by simp [ks]).subtype _
  rw [eisensteinSeries,tsum_mul_tsum_of_summable_norm w (hs.subtype _)]
  apply tsum_congr; intro t
  change eisSummand k ((t.1.val:ℤ) • t.2.val) z = _
  have eq : ((t.1.val:ℤ) • t.2.val) 0 * (z : ℂ) + ((t.1.val:ℤ) • t.2.val) 1 =
      (t.1.val:ℂ)*(t.2.val 0 * (z : ℂ) + t.2.val 1) := by
    simp [Pi.smul_apply]; ring
  unfold eisSummand; rw [eq,mul_zpow]; simp
end EisensteinSeries
