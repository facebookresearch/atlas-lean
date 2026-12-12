/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Exact uniform seed denominator for vertex paths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite graph transition rows, pp. 35–36; §2.5, Problem 2.2, p. 41. Vadhan relates walk
probabilities to transition multiplicities and asks about uniform integer draws. The fixed-horizon
path denominator is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.WalkPathTicketDenominator
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Ticket multiplicity of a vertex trajectory.** Starting at a fixed vertex,
multiply the numbers of labeled choices leading to each next vertex. Different labeled
walks with the same vertex sequence contribute separate tickets to that one sequence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite graph transition rows, pp. 35–36; §2.5, Problem 2.2, p. 41. Vadhan describes
transitions of a multigraph walk by edge multiplicities. The recursive product allows unequal
row totals; the theorem below assumes a common row budget. -/
def tickets (w : I → I → ℕ) : (n : ℕ) → I → (Fin n → I) → ℕ
  | 0,_,_ => 1
  | n+1,i,x => w i (x 0)*tickets w n (x 0) (fun j ↦ x j.succ)

private theorem realize {A : Type*} [Fintype A] [DecidableEq A] (c : A → ℕ) (M : ℕ)
    (sz : ∑ a, c a = M) : ∃ f : Fin M → A,∀ a,#{s | f s=a}=c a := by
  classical
  let e : Fin M ≃ (Σ a,Fin (c a)) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma,sz])
  refine ⟨fun s ↦ (e s).1,?_⟩; intro a
  rw [card_filter,← Equiv.sum_comp e.symm]; simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_sigma]; change (∑ b,∑ _ : Fin (c b),if b=a then 1 else 0)=c a
  have cell b : (∑ _ : Fin (c b),if b=a then 1 else 0)=if b=a then c a else 0 := by
    by_cases eq : b=a <;> simp [eq]
  simp_rw [cell]; simp

/-- **Least positive seed budget for exact trajectory sampling.** For a finite
nonnegative integer transition table with fresh uniform outgoing-label choices at each
step and every row summing to $D>0$, fix a start and a length $n$. Let $g$ be the gcd of
the ticket multiplicities of all vertex paths, zeros included. There exists a deterministic
sampler from $M>0$ equiprobable tickets with the correct full path law if and only if
$D^n/g$ divides $M$. This quotient itself is feasible and is
the least positive feasible budget. A tape of $b$ independent fair bits works exactly when
the quotient divides $2^b$. No computational complexity bound is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite graph transition rows, pp. 35–36; §2.5, Problem 2.2, p. 41. Vadhan considers
finite transitions and asks about using uniform integer draws. The exact one-shot path budget and
divisibility test are proved here. -/
theorem budget (w : I → I → ℕ) (D : ℕ) (pos : 0 < D) (row : ∀ i, (∑ j, w i j) = D)
    (n : ℕ) (i : I) :
    let t := tickets w n i; let H := D^n; let g := univ.gcd t; let q := H/g
    let exactAt := fun M ↦ ∃ f : Fin M → (Fin n → I),∀ x,H*#{s | f s=x}=M*t x
    0<g ∧ 0<q ∧ (∀ M,0<M → (exactAt M ↔ q ∣ M)) ∧ IsLeast {M | 0<M ∧ exactAt M} q ∧
      ∀ b,exactAt (2^b) ↔ q ∣ 2^b := by
  classical
  intro t H g q exactAt
  have total k j : (∑ x : Fin k → I,tickets w k j x)=D^k := by
    induction k generalizing j with
    | zero => simp [tickets]
    | succ k ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ I)),Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply,tickets,Fin.cons_zero,Fin.cons_succ,← mul_sum,ih,← sum_mul,row]
      ring
  have hp : 0<H := pow_pos pos _
  have divT x : g ∣ t x := gcd_dvd (mem_univ x)
  have dt : (∑ x,t x)=H := total n i
  have divH : g ∣ H := dt ▸ dvd_sum (fun x _ ↦ divT x)
  have gp : 0<g := Nat.pos_of_dvd_of_pos divH hp
  have split : q*g=H := Nat.div_mul_cancel divH
  have qp : 0<q := Nat.pos_of_ne_zero (fun h ↦ hp.ne' (by rw [← split,h,zero_mul]))
  have rule M : exactAt M ↔ q ∣ M := by
    constructor
    · rintro ⟨f,law⟩
      have all : H ∣ univ.gcd (fun x ↦ M*t x) := dvd_gcd_iff.mpr (fun x _ ↦ ⟨_,(law x).symm⟩)
      rw [Finset.gcd_mul_left,normalize_eq] at all; change H ∣ M*g at all; rw [← split] at all
      exact Nat.dvd_of_mul_dvd_mul_right gp all
    · intro div; have each x : H ∣ M*t x := by
        obtain ⟨k,hk⟩ := div; obtain ⟨r,hr⟩ := divT x; refine ⟨k*r,?_⟩; rw [hk,hr,← split]; ring
      let c := fun x ↦ M*t x/H; have mult x : H*c x=M*t x := by
        rw [Nat.mul_comm]; exact Nat.div_mul_cancel (each x)
      have sum : ∑ x,c x=M := by
        apply Nat.eq_of_mul_eq_mul_left hp; rw [mul_sum]; simp_rw [mult,← mul_sum]
        change M*(∑ x,t x)=_
        rw [show (∑ x,t x)=H from total n i]; exact Nat.mul_comm ..
      obtain ⟨f,hf⟩ := realize c M sum; exact ⟨f,fun x ↦ (by rw [hf,mult])⟩
  exact ⟨gp,qp,fun M _ ↦ rule M,⟨⟨qp,(rule q).mpr dvd_rfl⟩,
    fun M h ↦ Nat.le_of_dvd h.1 ((rule M).mp h.2)⟩,fun b ↦ rule _⟩

end MathlibExt.Probability.WalkPathTicketDenominator
