/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Ring

/-!
# Orders of finite groups and their automorphism groups

`pGroupOrderDividesAutOrder_refuted` refutes the divisibility conjecture for every prime.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.77
(well-known problem; A. I. Starostin) (not read; unverified). UnsolvedMath record UM-00700895 (`KOU-12.77`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PGroupOrderDividesAutKourovka12Problem77Wanted

/-- **Divisibility conjecture for orders of automorphism groups of $p$-groups (Kourovka 12.77).**
The statement that there is a prime $p$ such that for every finite non-cyclic $p$-group $P$ of
order greater than $p^2$, the order of $P$ divides the order of its automorphism group
$\mathrm{Aut}(P)$.

The source asks this for every prime $p$; stating it for some prime makes its refutation assert a
counterexample for every prime. -/
def pGroupOrderDividesAutOrder : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ¬ IsCyclic P →
    p ^ 2 < Nat.card P → Nat.card P ∣ Nat.card (MulAut P)

section Helpers

variable {p m n : ℕ} [NeZero p]

private abbrev Vertex (m : ℕ) := Bool × Fin m
private abbrev Edge (m : ℕ) := Σ i : Fin m, {j : Fin m // j ≠ i}
private abbrev R (p n : ℕ) := ZMod (p ^ n)
private abbrev V (p m n : ℕ) := Vertex m → ZMod p → R p n
private abbrev Z (p m n : ℕ) := Edge m → R p n

private def shift (t : ZMod p) (v : V p m n) : V p m n := fun i a ↦ v i (a + t)

private def pair (v w : V p m n) : Z p m n :=
  fun e ↦ ∑ a, v (false, e.1) a * w (true, e.2.val) a

omit [NeZero p] in
private lemma shift_add (t : ZMod p) (v w : V p m n) :
    shift t (v + w) = shift t v + shift t w := rfl

omit [NeZero p] in
private lemma shift_shift (s t : ZMod p) (v : V p m n) :
    shift s (shift t v) = shift (s + t) v := by
  funext i a
  simp [shift, add_assoc]

omit [NeZero p] in
@[simp] private lemma shift_zero (v : V p m n) : shift 0 v = v := by
  funext i a
  simp [shift]

@[simp] private lemma pair_zero (v : V p m n) : pair v 0 = 0 := by
  funext e
  simp [pair]

@[simp] private lemma zero_pair (v : V p m n) : pair 0 v = 0 := by
  funext e
  simp [pair]

private lemma pair_shift (t : ZMod p) (v w : V p m n) :
    pair (shift t v) (shift t w) = pair v w := by
  funext e
  exact Equiv.sum_comp (Equiv.addRight t) (fun a ↦ v (false, e.1) a * w (true, e.2.val) a)

@[ext] private structure G (p m n : ℕ) where
  t : ZMod p
  v : V p m n
  z : Z p m n

private instance : One (G p m n) := ⟨⟨0, 0, 0⟩⟩

private instance : Mul (G p m n) :=
  ⟨fun x y ↦ ⟨x.t + y.t, x.v + shift x.t y.v, x.z + y.z + pair x.v (shift x.t y.v)⟩⟩

private instance : Inv (G p m n) :=
  ⟨fun x ↦ ⟨-x.t, -shift (-x.t) x.v, -x.z + pair x.v x.v⟩⟩

private instance : Group (G p m n) := Group.ofLeftAxioms
  (by
    intro x y w
    have hl (a b c : V p m n) : pair (a + b) c = pair a c + pair b c := by
      funext e
      simp [pair, add_mul, Finset.sum_add_distrib]
    have hr (a b c : V p m n) : pair a (b + c) = pair a b + pair a c := by
      funext e
      simp [pair, mul_add, Finset.sum_add_distrib]
    apply G.ext
    · exact add_assoc _ _ _
    · change x.v + shift x.t y.v + shift (x.t + y.t) w.v = x.v + shift x.t (y.v + shift y.t w.v)
      rw [shift_add, shift_shift, add_assoc]
    · change x.z + y.z + pair x.v (shift x.t y.v) + w.z +
        pair (x.v + shift x.t y.v) (shift (x.t + y.t) w.v) =
        x.z + (y.z + w.z + pair y.v (shift y.t w.v)) + pair x.v (shift x.t (y.v + shift y.t w.v))
      rw [shift_add, hl, hr, ← shift_shift, pair_shift]
      ac_rfl)
  (by
    rintro ⟨t, v, z⟩
    change G.mk (0 + t) (0 + shift 0 v) (0 + z + pair 0 (shift 0 v)) = _
    simp)
  (by
    intro x
    have h (a : V p m n) : pair (-a) a = -pair a a := by
      funext e
      simp [pair, Finset.sum_neg_distrib]
    change G.mk (-x.t + x.t) (-shift (-x.t) x.v + shift (-x.t) x.v)
      (-x.z + pair x.v x.v + x.z + pair (-shift (-x.t) x.v) (shift (-x.t) x.v)) =
      G.mk 0 0 0
    simp [h, pair_shift, add_right_comm])

private def coords (p m n : ℕ) : G p m n ≃ ZMod p × V p m n × Z p m n where
  toFun x := (x.t, x.v, x.z)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Finite (G p m n) := Finite.of_equiv _ (coords p m n).symm

private def vec (i : Vertex m) (a : ZMod p) : V p m n :=
  fun j b ↦ if j = i then (if b = a then 1 else 0) - (if b = 0 then 1 else 0) else 0

private abbrev I (p m : ℕ) := ZMod p ⊕ (Vertex m × ZMod p)

private def gen : I p m → G p m n
  | .inl t => ⟨t, 0, 0⟩
  | .inr (i, a) => ⟨0, vec i a, 0⟩

private def H (p m n : ℕ) [NeZero p] := Subgroup.closure (Set.range (gen : I p m → G p m n))

private def g (i : I p m) : H p m n := ⟨gen i, Subgroup.subset_closure ⟨i, rfl⟩⟩


@[simp] private lemma mt (x y : G p m n) : (x * y).t = x.t + y.t := rfl
@[simp] private lemma mv (x y : G p m n) : (x * y).v = x.v + shift x.t y.v := rfl
@[simp] private lemma mz (x y : G p m n) :
    (x * y).z = x.z + y.z + pair x.v (shift x.t y.v) := rfl

private lemma balanced (x : H p m n) (i : Vertex m) : ∑ a, x.val.v i a = 0 := by
  have hs (t : ZMod p) (v : V p m n) :
      ∑ a, shift t v i a = ∑ a, v i a := Equiv.sum_comp (Equiv.addRight t) (v i)
  obtain ⟨x, hx⟩ := x
  change ∑ a, x.v i a = 0
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    cases b with
    | inl => simp [gen]
    | inr b =>
      by_cases h : i = b.1 <;> simp [gen, vec, h, Finset.sum_sub_distrib]
  | one => exact Finset.sum_eq_zero fun _ _ ↦ rfl
  | mul a b _ _ ha hb => simp only [mv, Pi.add_apply, Finset.sum_add_distrib, hs, ha, hb, add_zero]
  | inv a _ ha =>
    change ∑ b, -shift (-a.t) a.v i b = 0
    rw [Finset.sum_neg_distrib, hs, ha, neg_zero]

private def cen (z : Z p m n) : G p m n := ⟨0, 0, z⟩

private lemma cen_add (z w : Z p m n) : cen (z + w) = cen z * cen w := by
  apply G.ext <;> simp [cen]

private lemma cen_mem [Nontrivial (ZMod p)] (z : Z p m n) : cen (2 • z) ∈ H p m n := by
  classical
  have aux (e : Edge m) : cen (2 • (Pi.single e 1 : Z p m n)) ∈ H p m n := by
    let x : H p m n := g (.inr ((false, e.1), 1))
    let y : H p m n := g (.inr ((true, e.2.val), 1))
    have hp : pair x.val.v y.val.v = 2 • (Pi.single e 1 : Z p m n) := by
      funext d
      by_cases h : d = e
      · subst d
        simp [x, y, g, gen, pair, vec, mul_sub, Finset.sum_sub_distrib, two_smul]
      · have hn : d.1 ≠ e.1 ∨ d.2.val ≠ e.2.val := by
          obtain ⟨i, j, hj⟩ := d
          obtain ⟨k, l, hl⟩ := e
          by_cases hik : i = k
          · subst k
            exact Or.inr (by intro he; change j = l at he; subst l; exact h rfl)
          exact Or.inl hik
        rcases hn with hn | hn <;> simp [x, y, g, gen, pair, vec, hn, Pi.single_eq_of_ne h]
    have hr : pair y.val.v x.val.v = 0 := by
      funext d
      simp [x, y, g, gen, pair, vec]
    have eq : x.val * y.val = cen (2 • (Pi.single e 1 : Z p m n)) * (y.val * x.val) := by
      have hx : x.val.t = 0 := rfl
      have hy : y.val.t = 0 := rfl
      apply G.ext <;> simp [cen, hx, hy, hp, hr, add_comm, add_left_comm, add_assoc]
    rw [← div_eq_iff_eq_mul.mpr eq]
    exact (H p m n).div_mem (x * y).property (y * x).property
  have hmul (e : Edge m) (k : ℕ) :
      cen (2 • (k • (Pi.single e 1 : Z p m n))) ∈ H p m n := by
    induction k with
    | zero => simpa using (show cen (0 : Z p m n) ∈ H p m n from (H p m n).one_mem)
    | succ k ih =>
      rw [succ_nsmul _ k, smul_add, cen_add]
      exact (H p m n).mul_mem ih (aux e)
  have hz : z = ∑ e, (z e).val • (Pi.single e 1 : Z p m n) := by
    funext e
    rw [Finset.sum_apply, Finset.sum_eq_single e]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
    · intro b _ hb
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
    · simp
  rw [hz, Finset.smul_sum]
  generalize (Finset.univ : Finset (Edge m)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact (H p m n).one_mem
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, cen_add]
    exact (H p m n).mul_mem (hmul a _) ih




private lemma lower [Nontrivial (ZMod p)] (hp : 2 ≤ p) :
    (p ^ n) ^ Fintype.card (Edge m) ≤ Nat.card (H p m (n + 1)) := by
  let f (a : Edge m → Fin (p ^ n)) : H p m (n + 1) :=
    ⟨_, cen_mem (fun e ↦ ((a e).val : R p (n + 1)))⟩
  have hi : Function.Injective f := by
    intro a b h
    funext e
    apply Fin.ext
    have he := congrArg (fun x : H p m (n + 1) ↦ x.val.z e) h
    change 2 • (fun d ↦ ((a d).val : R p (n + 1))) e =
      2 • (fun d ↦ ((b d).val : R p (n + 1))) e at he
    have hh (u : Fin (p ^ n)) : u.val + u.val < p ^ (n + 1) := by
      rw [pow_succ]
      exact lt_of_lt_of_le (by omega : u.val + u.val < p ^ n * 2) (Nat.mul_le_mul_left _ hp)
    simp only [two_smul, ← Nat.cast_add] at he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hh _), Nat.mod_eq_of_lt (hh _)] at hv
    omega
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective f hi

private lemma pg : IsPGroup p (H p m n) := by
  apply IsPGroup.to_subgroup
  apply IsPGroup.of_card (n := 1 + n * (p * (2 * m)) + n * Fintype.card (Edge m))
  rw [Nat.card_congr (coords p m n)]
  simp [Nat.card_eq_fintype_card, V, Z, Vertex, R, ZMod.card,
    pow_add, pow_mul, mul_assoc]

private lemma edge_card (m : ℕ) : Fintype.card (Edge m) = m * (m - 1) := by
  have h (i : Fin m) : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
    simp
  simp [Edge, Fintype.card_sigma, h]



private def high (x : R p (n + 1)) : Fin p :=
  ⟨x.val / p ^ n, (Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos p) n)).mpr
    (by rw [mul_comm, ← pow_succ]; exact x.val_lt)⟩

private lemma recover {x y : R p (n + 1)} (hh : high x = high y)
    (he : (p : R p (n + 1)) * x = p * y) : x = y := by
  have h : p * x.val ≡ p * y.val [MOD p * p ^ n] := by
    rw [← pow_succ', ← ZMod.natCast_eq_natCast_iff]
    simpa using he
  have hr : x.val % p ^ n = y.val % p ^ n := Nat.ModEq.mul_left_cancel' (NeZero.ne p) h
  have hd : x.val / p ^ n = y.val / p ^ n := congrArg Fin.val hh
  apply ZMod.val_injective
  exact (Nat.mod_add_div _ (p ^ n)).symm.trans (by rw [hr, hd, Nat.mod_add_div])

private def low (x : R p n) : R p 2 := x.val

private lemma low_dvd {x y : R p n} (he : low x = low y) :
    (p : R p n) ^ 2 ∣ x - y := by
  have aux (a : R p n) : a = ((a.val % p ^ 2 : ℕ) : R p n) + (p : R p n) ^ 2 *
      ((a.val / p ^ 2 : ℕ) : R p n) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
  have h := (ZMod.natCast_eq_natCast_iff' x.val y.val (p ^ 2)).mp he
  refine ⟨((x.val / p ^ 2 : ℕ) : R p n) - ((y.val / p ^ 2 : ℕ) : R p n), ?_⟩
  have hx := aux x
  rw [h] at hx
  exact (congrArg₂ (· - ·) hx (aux y)).trans (by ring)

private def close (x y : G p m n) : Prop :=
  x.t = y.t ∧ ∀ i a, (p : R p n) ^ 2 ∣ x.v i a - y.v i a

private lemma extend_close (f h : MulAut (H p m n))
    (he : ∀ i, close (f (g i)).val (h (g i)).val) (x : H p m n) :
    close (f x).val (h x).val := by
  obtain ⟨x, hx⟩ := x
  induction hx using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact he i
  | one =>
    change close (f 1).val (h 1).val
    simp [close]
  | mul a b ha hb ia ib =>
    change close (f (⟨a, ha⟩ * ⟨b, hb⟩)).val (h (⟨a, ha⟩ * ⟨b, hb⟩)).val
    rw [map_mul, map_mul]
    simp only [close, Subgroup.coe_mul, mt, mv, shift, Pi.add_apply, ia.1, ib.1]
    refine ⟨trivial, fun i u ↦ ?_⟩
    rw [add_sub_add_comm]
    exact dvd_add (ia.2 i u) (ib.2 i _)
  | inv a ha ia =>
    change close (f (⟨a, ha⟩ : H p m n)⁻¹).val (h (⟨a, ha⟩ : H p m n)⁻¹).val
    rw [map_inv, map_inv]
    have ht (x : G p m n) : (x⁻¹).t = -x.t := rfl
    have hv (x : G p m n) : (x⁻¹).v = -shift (-x.t) x.v := rfl
    simp only [close, Subgroup.coe_inv, ht, hv, shift, Pi.neg_apply, ia.1]
    refine ⟨trivial, fun i u ↦ ?_⟩
    rw [← neg_sub']
    exact (dvd_neg.mpr (ia.2 i _))



private abbrev X (i : Vertex m) (a : ZMod p) : H p m n := g (.inr (i, a))
private abbrev T (a : ZMod p) : H p m n := g (.inl a)

private def linked (i j : Vertex m) : Prop := i.1 ≠ j.1 ∧ i.2 ≠ j.2

private lemma witness (hm : 3 ≤ m) {i k : Vertex m} (h : k ≠ i) :
    ∃ j, linked k j ∧ ¬ linked i j ∧ j ≠ i := by
  obtain ⟨b, u⟩ := i
  obtain ⟨c, v⟩ := k
  by_cases hb : c = b
  · subst c
    refine ⟨(!b, u), ?_⟩
    cases b <;> simp_all [linked]
  · have he : ∃ w : Fin m, w ≠ u ∧ w ≠ v := by
      by_contra! hh
      have h₀ := hh ⟨0, by omega⟩
      have h₁ := hh ⟨1, by omega⟩
      have h₂ := hh ⟨2, by omega⟩
      simp only [Ne, Fin.ext_iff] at h₀ h₁ h₂
      omega
    obtain ⟨w, hu, hv⟩ := he
    exact ⟨(b, w), ⟨hb, Ne.symm hv⟩, fun hn ↦ hn.1 rfl, fun hn ↦ hu (congrArg Prod.snd hn)⟩

private lemma pair_vanish {i j : Vertex m} (h : ¬ linked i j) (a b : ZMod p) :
    pair (vec i a : V p m n) (vec j b) = 0 := by
  funext e
  apply Finset.sum_eq_zero
  intro t _
  by_cases hi : (false, e.1) = i
  · subst i
    have hj : (true, e.2.val) ≠ j := by
      rintro rfl
      exact h ⟨Bool.false_ne_true, Ne.symm e.2.property⟩
    simp [vec, hj]
  · simp [vec, hi]

private lemma commute_X {i j : Vertex m} (h : ¬ linked i j) (a b : ZMod p) :
    (X i a : H p m n) * X j b = X j b * X i a := by
  have hr : ¬ linked j i := fun hs ↦ h ⟨Ne.symm hs.1, Ne.symm hs.2⟩
  apply Subtype.ext
  apply G.ext <;> simp [X, g, gen, pair_vanish h, pair_vanish hr, add_comm]

private lemma dot_eq {x y : H p m n} (hx : x.val.t = 0) (hy : y.val.t = 0)
    (he : x * y = y * x) {k j : Vertex m} (hk : linked k j) :
    ∑ a, x.val.v k a * y.val.v j a = ∑ a, y.val.v k a * x.val.v j a := by
  have hz := congrArg (fun z : H p m n ↦ z.val.z) he
  simp only [Subgroup.coe_mul, mz, hx, hy, shift_zero, add_comm y.val.z x.val.z,
    add_right_inj] at hz
  obtain ⟨b, u⟩ := k
  obtain ⟨c, v⟩ := j
  have hn := hk.2
  cases b <;> cases c
  · exact (hk.1 rfl).elim
  · exact congrFun hz ⟨u, v, Ne.symm hn⟩
  · simpa only [pair, mul_comm] using congrFun hz.symm ⟨v, u, hn⟩
  · exact (hk.1 rfl).elim

private def Near (f : MulAut (H p m n)) : Prop := ∀ x, close (f x).val x.val

private lemma off_diag (hm : 3 ≤ m) {f : MulAut (H p m n)} (hf : Near f)
    (i : Vertex m) (a : ZMod p) {k : Vertex m} (hk : k ≠ i) (b : ZMod p) :
    (p : R p n) * (f (X i a)).val.v k b = 0 := by
  let x := f (X i a)
  have step (q : R p n) (ih : ∀ u, u ≠ i → ∀ t, q * p ^ 2 * x.val.v u t = 0)
      (l : Vertex m) (hl : l ≠ i) (t : ZMod p) : q * p * x.val.v l t = 0 := by
    obtain ⟨w, hlw, hiw, hwi⟩ := witness hm hl
    have hc (d : ZMod p) : q * x.val.v l d = q * x.val.v l 0 := by
      let y := f (X w d)
      have he : x * y = y * x := by
        simpa only [map_mul] using congrArg f (commute_X hiw a d)
      have hd := dot_eq (show x.val.t = 0 from (hf _).1)
        (show y.val.t = 0 from (hf _).1) he hlw
      have kill (u : Vertex m) (hu : u ≠ i) (r : ZMod p) (s : R p n)
          (hs : (p : R p n) ^ 2 ∣ s) : q * (x.val.v u r * s) = 0 := by
        obtain ⟨z, rfl⟩ := hs
        rw [show q * (x.val.v u r * (p ^ 2 * z)) = q * p ^ 2 * x.val.v u r * z by ring,
          ih u hu, zero_mul]
      have hh : ∑ r, q * (x.val.v l r * (vec w d : V p m n) w r) = 0 := by
        calc
          _ = ∑ r, q * (x.val.v l r * y.val.v w r) := by
            apply Finset.sum_congr rfl
            intro r _
            symm
            rw [← sub_eq_zero, ← mul_sub, ← mul_sub]
            exact kill l hl r _ ((hf (X w d)).2 w r)
          _ = 0 := by
            rw [← Finset.mul_sum, hd, Finset.mul_sum]
            apply Finset.sum_eq_zero
            intro r _
            rw [mul_comm (y.val.v l r)]
            apply kill w hwi
            have hh := (hf (X w d)).2 l r
            simpa [y, X, g, gen, vec, show l ≠ w from fun h ↦ hlw.1 (congrArg Prod.fst h)]
              using hh
      simpa [vec, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hh
    have hsum := balanced x l
    have eq := congrArg (fun z : R p n ↦ q * z) hsum
    simp only [Finset.mul_sum, hc, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_zero] at eq
    rw [mul_right_comm, hc, mul_comm]
    exact eq
  have aux (d : ℕ) : ∀ u, u ≠ i → ∀ r, (p : R p n) ^ (n - d + 1) * x.val.v u r = 0 := by
    induction d with
    | zero =>
      simp [pow_succ, ← Nat.cast_pow, R]
    | succ d ih =>
      by_cases hd : d < n
      · rw [pow_succ]
        apply step
        rw [← pow_add, show n - (d + 1) + 2 = n - d + 1 by omega]
        exact ih
      · simpa [Nat.sub_eq_zero_of_le (show n ≤ d by omega),
          Nat.sub_eq_zero_of_le (show n ≤ d + 1 by omega)] using ih
  simpa using aux n k hk b



private lemma relation (i : Vertex m) (a b : ZMod p) :
    (T (-b) * X i a * T b * X i b : H p m n) = X i (a + b) := by
  have hv : shift (-b) (vec i a : V p m n) + vec i b = vec i (a + b) := by
    funext j c
    by_cases h : j = i
    · simp [shift, vec, h, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    · simp [shift, vec, h]
  have hz : pair (shift (-b) (vec i a : V p m n)) (vec i b) = 0 := by
    funext e
    apply Finset.sum_eq_zero
    intro r _
    by_cases h : (false, e.1) = i
    · subst i
      simp [vec]
    · simp [shift, vec, h]
  have hs (t : ZMod p) : shift t (0 : V p m n) = 0 := rfl
  apply Subtype.ext
  apply G.ext <;> simp [X, T, g, gen, hv, hz, hs]

private def agree (x y : H p m n) : Prop := x.val.t = y.val.t ∧ x.val.v = y.val.v

private def diff (x y : H p m n) := x.val.z - y.val.z

private lemma agree_mul {x y u v : H p m n} (h : agree x y) (k : agree u v) :
    agree (x * u) (y * v) := by
  simp [agree, h.1, h.2, k.1, k.2]

private lemma diff_mul {x y u v : H p m n} (h : agree x y) (k : agree u v) :
    diff (x * u) (y * v) = diff x y + diff u v := by
  simp [diff, h.1, h.2, k.2, add_sub_add_comm]

private lemma torsion {x y : H p m (n + 1)} (h : agree x y)
    (hh : ∀ e, high (x.val.z e) = high (y.val.z e)) (hd : p • diff x y = 0) :
    x = y := by
  apply Subtype.ext
  refine G.ext h.1 h.2 ?_
  funext e
  apply recover (hh e)
  have he := congrFun hd e
  rw [Pi.smul_apply, nsmul_eq_mul] at he
  exact sub_eq_zero.mp ((mul_sub _ _ _).symm.trans he)

private lemma shift_eq {x y : H p m (n + 1)} (h : agree x y)
    (hh : ∀ e, high (x.val.z e) = high (y.val.z e)) (hx : x ^ p = 1) (hy : y ^ p = 1) :
    x = y := by
  have aux (k : ℕ) : agree (x ^ k) (y ^ k) ∧ diff (x ^ k) (y ^ k) = k • diff x y := by
    induction k with
    | zero => simp [agree, diff]
    | succ k ih => rw [pow_succ, pow_succ, diff_mul ih.1 h, ih.2, succ_nsmul]
                   exact ⟨agree_mul ih.1 h, rfl⟩
  apply torsion h hh
  rw [← (aux p).2, hx, hy]
  exact sub_self _

private lemma T_pow (a : ZMod p) : (T a : H p m n) ^ p = 1 := by
  have aux (k : ℕ) : (T a : H p m n) ^ k = T (k • a) := by
    induction k with
    | zero => rw [pow_zero, zero_smul]; rfl
    | succ k ih =>
      rw [pow_succ, ih, succ_nsmul]
      apply Subtype.ext
      have hs (t : ZMod p) : shift t (0 : V p m n) = 0 := rfl
      apply G.ext <;> simp [T, g, gen, hs]
  rw [aux, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

private lemma central_eq {f h : MulAut (H p m (n + 1))}
    (ht : ∀ a, f (T a) = T a) (hu : ∀ a, h (T a) = T a)
    (i : Vertex m) (hv : ∀ a, agree (f (X i a)) (h (X i a)))
    (hh : ∀ a e, high ((f (X i a)).val.z e) = high ((h (X i a)).val.z e)) (a : ZMod p) :
    f (X i a) = h (X i a) := by
  let d (b : ZMod p) := diff (f (X i b)) (h (X i b))
  have hd (b c : ZMod p) : d (b + c) = d b + d c := by
    have ht' (r : ZMod p) : agree (T r : H p m (n + 1)) (T r) := ⟨rfl, rfl⟩
    dsimp only [d]
    rw [← relation]
    simp only [map_mul, ht, hu]
    rw [diff_mul (agree_mul (agree_mul (ht' _) (hv _)) (ht' _)) (hv _),
      diff_mul (agree_mul (ht' _) (hv _)) (ht' _), diff_mul (ht' _) (hv _)]
    simp [diff]
  have hz : d 0 = 0 := by simpa using (hd 0 0).symm
  have aux (k : ℕ) : d (k • a) = k • d a := by
    induction k with
    | zero => simp [hz]
    | succ k ih => rw [succ_nsmul, hd, ih, succ_nsmul]
  apply torsion (hv a) (hh a)
  change p • d a = 0
  rw [← aux, nsmul_eq_mul, ZMod.natCast_self, zero_mul, hz]



private abbrev First (p m n : ℕ) :=
  (I p m → ZMod p × V p m 2) ×
    (ZMod p → ZMod p × V p m (n + 1) × (Edge m → Fin p))

private abbrev Second (p m n : ℕ) :=
  Vertex m → ZMod p → (ZMod p → R p (n + 1)) ×
    (Vertex m → ZMod p → Fin p) × (Edge m → Fin p)

private def first (f : MulAut (H p m (n + 1))) : First p m n :=
  (fun i ↦ ((f (g i)).val.t, fun j a ↦ low ((f (g i)).val.v j a)),
   fun a ↦ ((f.symm (T a)).val.t, (f.symm (T a)).val.v,
     fun e ↦ high ((f.symm (T a)).val.z e)))

private def second (f : MulAut (H p m (n + 1))) : Second p m n :=
  fun i a ↦ ((f (X i a)).val.v i, fun j b ↦ high ((f (X i a)).val.v j b),
    fun e ↦ high ((f (X i a)).val.z e))

private lemma first_eq {f h : MulAut (H p m (n + 1))} (he : first f = first h) :
    Near (f * h⁻¹) ∧ ∀ a, (f * h⁻¹) (T a) = T a := by
  constructor
  · intro x
    have hc (i : I p m) : close (f (g i)).val (h (g i)).val := by
      have hi := congrFun (congrArg Prod.fst he) i
      exact ⟨congrArg Prod.fst hi, fun j a ↦
        low_dvd (congrFun (congrFun (congrArg Prod.snd hi) j) a)⟩
    have ha := extend_close f h hc (h.symm x)
    rw [h.apply_symm_apply] at ha
    exact ha
  · intro a
    have ha := congrFun (congrArg Prod.snd he) a
    have hb := congrArg Prod.snd ha
    have heq : f.symm (T a) = h.symm (T a) := by
      apply shift_eq ⟨congrArg Prod.fst ha, congrArg Prod.fst hb⟩
        (fun e ↦ congrFun (congrArg Prod.snd hb) e)
      · rw [← map_pow, T_pow, map_one]
      · rw [← map_pow, T_pow, map_one]
    change f (h.symm (T a)) = _
    rw [← heq, f.apply_symm_apply]

private lemma second_eq (hm : 3 ≤ m) {f h : MulAut (H p m (n + 1))}
    (hf : Near f ∧ ∀ a, f (T a) = T a) (hh : Near h ∧ ∀ a, h (T a) = T a)
    (he : second f = second h) : f = h := by
  have hg (i : I p m) : f (g i) = h (g i) := by
    cases i with
    | inl a => exact (hf.2 a).trans (hh.2 a).symm
    | inr s =>
      obtain ⟨i, a⟩ := s
      have hi (b : ZMod p) := congrFun (congrFun he i) b
      apply central_eq hf.2 hh.2 i _ _ a
      · intro b
        refine ⟨((hf.1 (X i b)).1).trans ((hh.1 (X i b)).1).symm, ?_⟩
        funext j c
        by_cases hj : j = i
        · subst j
          exact congrFun (congrArg Prod.fst (hi b)) c
        · apply recover (congrFun (congrFun (congrArg Prod.fst (congrArg Prod.snd (hi b))) j) c)
          rw [off_diag hm hf.1 i b hj, off_diag hm hh.1 i b hj]
      · exact fun b e ↦ congrFun (congrArg Prod.snd (congrArg Prod.snd (hi b))) e
  apply MulEquiv.ext
  rintro ⟨x, hx⟩
  induction hx using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hg i
  | one => change f 1 = h 1; simp
  | mul a b ha hb ia ib =>
    change f (⟨a, ha⟩ * ⟨b, hb⟩) = h (⟨a, ha⟩ * ⟨b, hb⟩)
    rw [map_mul, map_mul, ia, ib]
  | inv a ha ia =>
    change f (⟨a, ha⟩ : H p m (n + 1))⁻¹ = h (⟨a, ha⟩ : H p m (n + 1))⁻¹
    rw [map_inv, map_inv, ia]

set_option synthInstance.maxSize 4096 in
private lemma upper (hm : 3 ≤ m) :
    Nat.card (MulAut (H p m (n + 1))) ≤ Nat.card (First p m n × Second p m n) := by
  classical
  let rep := Function.invFun (first (p := p) (m := m) (n := n))
  let code (f : MulAut (H p m (n + 1))) := (first f, second (f * (rep (first f))⁻¹))
  apply Nat.card_le_card_of_injective code
  intro f h he
  have h1 : first f = first h := congrArg Prod.fst he
  have h2 : second (f * (rep (first f))⁻¹) = second (h * (rep (first h))⁻¹) := congrArg Prod.snd he
  rw [h1] at h2
  have hr : first (rep (first h)) = first h := Function.invFun_eq ⟨h, rfl⟩
  exact mul_right_cancel (second_eq hm (first_eq (h1.trans hr.symm)) (first_eq hr.symm) h2)



private def cost (p m n : ℕ) :=
  (1 + 2 * p * (2 * m)) * (p + 2 * m * p) +
    (1 + ((n + 1) * p * (2 * m) + m * (m - 1))) * p +
    ((n + 1) * p + (p * (2 * m) + m * (m - 1))) * p * (2 * m)

set_option synthInstance.maxSize 4096 in
private lemma count : Nat.card (First p m n × Second p m n) = p ^ cost p m n := by
  rw [Nat.card_eq_fintype_card]
  simp only [First, Second, I, V, R, Vertex, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, ZMod.card, edge_card]
  simp [cost, pow_add, pow_mul, mul_assoc]

private lemma not_cyclic [Nontrivial (ZMod p)] (hm : 3 ≤ m) (hn : 2 < p ^ n) :
    ¬ IsCyclic (H p m n) := by
  intro hc
  let i : Vertex m := (false, ⟨0, by omega⟩)
  let j : Vertex m := (true, ⟨1, by omega⟩)
  have hij : linked i j := ⟨Bool.false_ne_true, by simp [i, j, Fin.ext_iff]⟩
  have he : (X i 1 : H p m n) * X j 1 = X j 1 * X i 1 :=
    IsCyclic.isMulCommutative.is_comm.comm _ _
  have hz := dot_eq rfl rfl he hij
  have h2 : (2 : R p n) = 0 := by
    simpa [X, g, gen, i, j, vec, mul_sub, Finset.sum_sub_distrib, one_add_one_eq_two] using hz
  exact Nat.not_dvd_of_pos_of_lt (by decide) hn
    ((ZMod.natCast_eq_zero_iff 2 (p ^ n)).mp (by simpa using h2))

omit [NeZero p] in
private lemma choose_size (hp : 2 ≤ p) :
    ∃ m n : ℕ, 3 ≤ m ∧ 2 < n ∧ cost p m n < n * (m * (m - 1)) := by
  let m := 4 * p ^ 2 + 2
  let n := cost p m 0 + 3
  have hm : 3 ≤ m := by have := Nat.pow_le_pow_left hp 2; unfold m; omega
  have hn : 2 < n := by unfold n; omega
  refine ⟨m, n, hm, hn, ?_⟩
  have he : cost p m n = cost p m 0 + n * (4 * p ^ 2 * m) := by unfold cost; ring
  have hd : m * (m - 1) = 4 * p ^ 2 * m + m := by
    rw [show m - 1 = 4 * p ^ 2 + 1 by unfold m; omega]
    ring
  rw [he, hd, mul_add n (4 * p ^ 2 * m) m, add_comm (cost p m 0)]
  have hl : n ≤ n * m := Nat.le_mul_of_pos_right n (by omega)
  have : cost p m 0 < n := by unfold n; omega
  omega



end Helpers

/--
**Orders of $p$-groups need not divide orders of their automorphism groups.** For every prime $p$
there is a finite non-cyclic $p$-group $P$ of order greater than $p^2$ whose order does not divide
the order of its automorphism group $\mathrm{Aut}(P)$.

González-Sánchez and Jaikin-Zapirain construct, for each prime $p$, finite $p$-groups $G_i$ with
$|\mathrm{Aut}(G_i)| / |G_i| \to 0$; they are non-abelian, hence non-cyclic of order greater than
$p^2$, and eventually $|\mathrm{Aut}(G_i)| < |G_i|$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in
Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved
Problems, Problem 12.77 (well-known problem; A. I. Starostin) (not read; unverified); resolution: J. González-Sánchez and
A. Jaikin-Zapirain, Finite p-groups with small automorphism group, Forum Math. Sigma 3 (2015), Paper
No. e7, main theorem (abstract): for each prime p, finite p-groups G_i with |Aut(G_i)|/|G_i| → 0;
Kourovka Archive, Problem 12.77.
-/
public theorem pGroupOrderDividesAutOrder_refuted : ¬ pGroupOrderDividesAutOrder
    := by
  rintro ⟨p, hp, h⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, n, hm, hn, hc⟩ := choose_size hp.two_le
  have hl := lower (m := m) (n := n) hp.two_le
  rw [edge_card, ← pow_mul] at hl
  have hu := upper (p := p) (n := n) hm
  rw [count] at hu
  have hs : p ^ 2 < Nat.card (H p m (n + 1)) := by
    refine lt_of_lt_of_le (Nat.pow_lt_pow_right hp.one_lt ?_) hl
    exact lt_of_lt_of_le hn (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega)))
  have hnc : ¬ IsCyclic (H p m (n + 1)) := by
    apply not_cyclic hm
    exact lt_of_le_of_lt hp.two_le (by
      simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < n + 1 by omega))
  have hd := h (H p m (n + 1)) pg hnc hs
  exact (not_lt_of_ge (Nat.le_of_dvd Nat.card_pos hd))
    (lt_of_le_of_lt hu (lt_of_lt_of_le (Nat.pow_lt_pow_right hp.one_lt hc) hl))

end MathlibExt.GroupTheory.PGroupOrderDividesAutKourovka12Problem77Wanted
