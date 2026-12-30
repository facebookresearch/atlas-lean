/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic

/-!
# Joint discriminant and closure residue-degree counts for prime-degree local fields
-/

namespace LocalPrimeCensus
open Finset
private def rdeg (n g j : ℕ) :=
  (n / ((n / (n / n.gcd j)).gcd g)) / (n / g)

private lemma simplifyR {n g : ℕ} (hn : 0 < n) (hg : g ∣ n) (j : ℕ) :
    rdeg n g j = g / g.gcd j := by
  have gp := Nat.pos_of_dvd_of_pos hg hn; have f := Nat.gcd_dvd_left n j
  have h0 := Nat.gcd_pos_of_pos_left j hn
  have eq : (n.gcd j).gcd g = g.gcd j := by
    rw [Nat.gcd_comm (n.gcd j), ← Nat.gcd_assoc, Nat.gcd_eq_left hg]
  rw [rdeg, Nat.div_div_self f hn.ne', eq]; let d := g.gcd j
  have dg : d ∣ g := Nat.gcd_dvd_left ..; have gEq := Nat.div_mul_cancel hg
  have dEq := Nat.div_mul_cancel dg; have kp := Nat.div_pos (Nat.le_of_dvd hn hg) gp
  change n / d / (n / g) = g / d
  have e : n / d = (n / g) * (g / d) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left j gp)
    rw [Nat.div_mul_cancel (dg.trans hg), mul_assoc, dEq, gEq]
  rw [e, Nat.mul_div_cancel_left _ kp]

private lemma baseCard (g r : ℕ) (pos : 0 < g) :
    ((range g).filter (fun j => g / g.gcd j = r)).card = if r ∣ g then r.totient else 0 := by
  by_cases h : r ∣ g
  · simp only [h, ite_true]
    have eq :
      ((range g).filter (fun j => g / g.gcd j = r)) =
        ((range g).filter (fun j => g.gcd j = g / r)) := by
      apply filter_congr; intro j _; constructor
      · intro e; rw [← e, Nat.div_div_self (Nat.gcd_dvd_left ..) pos.ne']
      · intro e; rw [e, Nat.div_div_self h pos.ne']
    rw [eq, ← Nat.totient_div_of_dvd (Nat.div_dvd_of_dvd h), Nat.div_div_self h pos.ne']
  · simp only [h, ite_false, card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr
    intro j m; exact h ((mem_filter.mp m).2 ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g j))

private lemma blocks (g r k : ℕ) :
    ((range (k * g)).filter (fun j => g / g.gcd j = r)).card =
      k * ((range g).filter (fun j => g / g.gcd j = r)).card := by
  let P (j : ℕ) : Prop := g / g.gcd j = r
  have per : Function.Periodic P g := by intro x; dsimp [P]; rw [Nat.gcd_add_self_right]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, range_eq_Ico, ←
      Ico_union_Ico_eq_Ico (Nat.zero_le (k * g)) (Nat.le_add_right ..), filter_union,
      card_union_of_disjoint
        ((Ico_disjoint_Ico_consecutive ..).mono (filter_subset ..) (filter_subset ..)),
      ← range_eq_Ico, ih, Nat.filter_Ico_card_eq_of_periodic (k * g) g P per,
      Nat.count_eq_card_filter_range, Nat.succ_mul]

private lemma freq (n g r : ℕ) (hn : 0 < n) (hg : g ∣ n) :
    ((range n).filter (fun j => rdeg n g j = r)).card =
      if r ∣ g then n / g * r.totient else 0 := by
  simp_rw [simplifyR hn hg]; have eq := blocks g r (n / g)
  rw [Nat.div_mul_cancel hg, baseCard g r (Nat.pos_of_dvd_of_pos hg hn)] at eq; rw [eq]
  split_ifs <;> simp

private abbrev Code (p : ℕ) :=
  Unit ⊕ (Fin (p - 1) × Fin (p - 1)) ⊕ Fin (p - 1) ⊕ Fin p

private def key (p : ℕ) : Code p → ℕ × ℕ
  | .inl _ => (0, p)
  | .inr (.inl (l, j)) =>
    let n := p - 1
    let c := p + l.val
    (c, rdeg n (n.gcd c) j.val)
  | .inr (.inr (.inl _)) => (2 * (p - 1), 1)
  | .inr (.inr (.inr _)) => (2 * p - 1, 1)

private def hit (u v : ℕ × ℕ) : ℕ :=
  if u = v then 1 else 0

private lemma sumBlock (p c r : ℕ) (hp : 2 < p) :
    (∑ a : Fin (p - 1),
        ∑ j : Fin (p - 1),
          hit (p + a.val, rdeg (p - 1) ((p - 1).gcd (p + a.val)) j.val) (c, r)) =
      if p ≤ c ∧ c < 2 * p - 1 ∧ r ∣ (p - 1).gcd c then
        (p - 1) / ((p - 1).gcd c) * r.totient
      else 0 := by
  classical
  have term (a : Fin (p - 1)) :
    (∑ j : Fin (p - 1),
        hit (p + a.val, rdeg (p - 1) ((p - 1).gcd (p + a.val)) j.val) (c, r)) =
      if p + a.val = c then
        (if r ∣ (p - 1).gcd c then (p - 1) / ((p - 1).gcd c) * r.totient else 0)
      else 0 := by
    by_cases e : p + a.val = c
    · simp only [e, ite_true]
      rw [Fin.sum_univ_eq_sum_range
          (fun j => hit (c, rdeg (p - 1) ((p - 1).gcd c) j) (c, r))]
      simp only [hit, Prod.mk.injEq, true_and, Finset.sum_boole]
      exact freq _ _ _ (by omega) (Nat.gcd_dvd_left ..)
    · simp [hit, Prod.mk.injEq, e]
  simp_rw [term]
  rw [Fin.sum_univ_eq_sum_range
      (fun a =>
        if p + a = c then
          (if r ∣ (p - 1).gcd c then (p - 1) / ((p - 1).gcd c) * r.totient else 0)
        else 0)]
  by_cases h : p ≤ c ∧ c < 2 * p - 1
  · have iff (a : ℕ) : p + a = c ↔ a = c - p := by omega
    simp_rw [iff]; rw [Finset.sum_ite_eq']
    simp only [mem_range, show c - p < p - 1 by omega, ite_true, h.1, h.2, true_and]
  · have zero (a : ℕ) (ha : a ∈ range (p - 1)) : p + a ≠ c := by
      rw [mem_range] at ha
      omega
    rw [Finset.sum_eq_zero (fun a ha => ite_eq_right (zero a ha))]; split_ifs <;> tauto

private def ans (p c r : ℕ) : ℕ :=
  let n := p - 1
  hit (0, p) (c, r) +
        (if p ≤ c ∧ c < 2 * p - 1 ∧ r ∣ n.gcd c then n / (n.gcd c) * r.totient else 0) +
      n * hit (2 * n, 1) (c, r) +
    p * hit (2 * p - 1, 1) (c, r)

private lemma transport {T : Type*} (p : ℕ) (hp : 2 < p) (e : T ≃ Code p) (D f : T → ℕ)
    (input : ∀ x, (D x, f x) = key p (e x)) (c r : ℕ) :
    Nat.card { x : T // D x = c ∧ f x = r } = ans p c r := by
  classical
    let E :=
    e.subtypeEquiv (p := fun x => D x = c ∧ f x = r) (q := fun z => key p z = (c, r))
      (fun x => by rw [← input, Prod.mk.injEq])
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have bo := Finset.sum_boole (R := ℕ) (fun x => key p x = (c, r)) univ
  rw [Nat.cast_id] at bo; rw [← bo]; change (∑ z : Code p, hit (key p z) (c, r)) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.card_unit, Nat.cast_id,
    one_mul, key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sumBlock p c r hp, ans]
  omega

private lemma total {T : Type*} (p : ℕ) (hp : 2 < p) (e : T ≃ Code p) :
    Nat.card T = p ^ 2 + 1 := by
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Code, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  have h : p = p - 1 + 1 := by omega
  nlinarith [congrArg (· ^ 2) h]

/-- **Local field counts by discriminant and closure residue degree.**
Use the complete three Eisenstein families for an odd prime $p$ and the unique
unramified field of degree $p$. In the first family take the discrete logarithm
$j$ of the unit $a\lambda$ and put $n=p-1$, $c=n+\lambda$, $g=\gcd(n,c)$.
The inertia and decomposition multipliers are $n/g$ and
$n/\gcd(n/m,g)$, where $m=n/\gcd(n,j)$. Count field isomorphism classes,
not embeddings. The excluded parameter $(\lambda,a)=(n,n)$ has $j=0$; use its place for one cyclic
field and add the other $p-1$ cyclic fields. The last family has $p$ fields with discriminant
exponent $2p-1$.

For $r$ dividing $g$ the unrestricted first-family count at closure residue
degree $r$ is $(n/g)\varphi(r)$, and otherwise it is zero. The exceptional
place and the other families give $p^2+1$ classes in all. For $p=13$ and
$c=24$ the counts at $r=1,2,3,4,6,12$ are $13,1,2,2,2,4$ respectively.
All thirteen classes at $c=25$ have closure residue degree one.

Source: J. W. Jones and D. P. Roberts, [A database of local fields](https://arxiv.org/pdf/math/0309309#page=4),
§2.3, Table 2.2, p. 4. The family and group data are inputs; the joint
multiplicities follow by counting the residue exponents. -/
public theorem prime_degree_local_fields_by_discriminant_and_closure_residue_degree :
    ∀ p : ℕ,
      p.Prime →
        p ≠ 2 →
          let n := p - 1
          let C := Unit ⊕ (Fin n × Fin n) ⊕ Fin n ⊕ Fin p
          let key : C → ℕ × ℕ :=
            Sum.elim (fun _ => (0, p))
              (Sum.elim
                (fun (w : Fin n × Fin n) =>
                  let c := p + w.1.val
                  let g := n.gcd c
                  let m := n / (n.gcd w.2.val)
                  (c, (n / ((n / m).gcd g)) / (n / g)))
                (Sum.elim (fun _ => (2 * n, 1)) (fun _ => (2 * p - 1, 1))))
          ∀ (T : Type*) (e : T ≃ C) (D f : T → ℕ),
            (∀ x, (D x, f x) = key (e x)) →
              Nat.card T = p ^ 2 + 1 ∧
                (∀ c r : ℕ,
                    let g := n.gcd c
                    Nat.card { x : T // D x = c ∧ f x = r } =
                      (if (0, p) = (c, r) then 1 else 0) +
                            (if p ≤ c ∧ c < 2 * p - 1 ∧ r ∣ g then n / g * r.totient
                            else 0) +
                          (if (2 * n, 1) = (c, r) then n else 0) +
                        (if (2 * p - 1, 1) = (c, r) then p else 0)) ∧
                  (p = 13 →
                    (∀ i : Fin 6,
                        Nat.card
                            { x : T //
                              D x = 24 ∧ f x = (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i } =
                          (![13, 1, 2, 2, 2, 4] : Fin 6 → ℕ) i) ∧
                      Nat.card { x : T // D x = 25 ∧ f x = 1 } = 13) := by
  intro p prime ne n C key T e D f h
  have hp : 2 < p := lt_of_le_of_ne prime.two_le ne.symm
  have inpt : ∀ x, (D x, f x) = LocalPrimeCensus.key p (e x) := by
    intro x; rw [h]
    rcases e x with u | ⟨a, j⟩ | u | u <;> rfl
  have eq := transport p hp e D f inpt; refine ⟨total p hp e, ?_, ?_⟩
  · intro c r g; rw [eq]; simp only [ans, hit, mul_ite, mul_one, mul_zero]; rfl
  · intro z; subst p; constructor
    · intro i; rw [eq]
      exact
        (by decide +kernel :
            ∀ i : Fin 6,
              ans 13 24 ((![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i) =
                (![13, 1, 2, 2, 2, 4] : Fin 6 → ℕ) i)
          i
    · rw [eq]; decide +kernel


end LocalPrimeCensus
