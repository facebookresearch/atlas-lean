/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OnPropertyT
public import MathlibExt.GroupTheory.OutFreeGroupSharedDefs
import MathlibExt.GroupTheory.OzawaPropertyT

/-!
# `Out(F_n)` has Kazhdan's property (T) for `n ≥ 5`

`Out(F_n)` is `MathlibExt.GroupTheory.OutFreeGroupShared.OutFreeGroup n`, the automorphism group of
the free group on `n` generators modulo the normal closure of the inner automorphisms. Property (T)
is `MathlibExt.GroupTheory.OnPropertyTWanted.OnPropertyT.PropertyT`: for a finite symmetric
generating set and a `λ > 0` the element `Δ² - λΔ` of the real group ring is a sum of hermitian
squares, where `Δ` is the Laplacian of the generating set. The declarations of this module are in
the namespace
`MathlibExt.GroupTheory.OutFreeGroupPropertyTAIMGeometricGroupTheoryProblem152Wanted`; there the
definition `outFreeGroupHasPropertyT` states property (T) of `Out(F_n)` for every `n ≥ 5`.

## Main results

* `outFreeGroupHasPropertyT_holds`: `Out(F_n)` has property (T) for every `n ≥ 5`.

## The proof

Let `W` be the finite group of signed permutations of the generators of the free group and let `S`
be the set of transvections `x_i ↦ x_i x_j^{±1}` and `x_i ↦ x_j^{±1} x_i`. Nielsen reduction shows
that `W` and `S` generate `Aut(F_n)`, so their images are a finite symmetric generating set of
`Out(F_n)`.

The main step is a spectral gap: for a constant `ε > 0` the cocycle `b` of every affine isometric
action of `Aut(F_n)` on a real inner product space satisfies
`‖∑_{t ∈ S} b(t)‖² ≥ ε ∑_{t ∈ S} ‖b(t)‖²`, provided that `W` fixes the origin. Moving the origin
along the gradient of the energy `∑_{t ∈ S} ‖b(t)‖²` then decreases the energy by a constant factor
and moves the origin by at most the square root of the energy. On a complete space these steps
converge to a point fixed by the group, and its distance from the origin is at most a constant times
the largest displacement of the origin by the elements of `W` and `S`. For a unitary representation
of `Out(F_n)` with an almost invariant unit vector, taken as the origin, the point is a nonzero
invariant vector. So `Out(F_n)` has a Kazhdan pair, and Ozawa's theorem
`MathlibExt.GroupTheory.OzawaPropertyTWanted.OzawaPropertyT.ozawa_propertyT_iff_sum_of_squares`
gives the sum of hermitian squares.

The spectral gap follows from two certificates, for all `n ≥ 4`. For automorphisms `g` of the first
four generators and weights `m_g ≥ 0`, the sum of `m_g ⟨∑_{t ∈ S} b(t), b(g)⟩` splits according to
how many of the two indices of `t` are among the first four. The part with both indices is at least
a positive multiple of `‖b(t)‖²`, by the certificate for four generators; the part with one index is
`n - 4` times the same sum for the fifth generator, which is nonnegative by the certificate for five
generators; the part with no index is nonnegative because `t` and `g` commute. A certificate is a
sum of squares, written in blocks of a character of the sign changes and a signed group of
permutations, whose coefficients are integers. The squared distances `‖b(g) - b(h)‖²` depend only
on the double coset of `g⁻¹h` modulo `W`, so a certificate is an identity between linear forms in
the double cosets, up to a small error that the margin absorbs. The kernel checks the
identification of the double cosets, the blocks and the identity, with the linear forms packed into
natural numbers.

Using the invariance under a finite group in this way is an idea of Martin Nitsche, Computer proofs
for Property (T), and SDP duality, arXiv:2009.05134v3 (2022), https://arxiv.org/abs/2009.05134.
Splitting the sum by indices to treat all ranks is an idea of M. Kaluba, D. Kielak and P. W. Nowak,
On property (T) for Aut(F_n) and SL_n(Z), Ann. of Math. 193 (2021), no. 2, 539-562,
arXiv:1812.03456.

## References

* The geometry of the outer automorphism group of a free group, AIM workshop problem list (ed.
  J. Mangahas), Problem 3.1, https://aimath.org/WWN/outerauto/outerauto.pdf. UnsolvedMath record
  UM-20001643 (`AIM-GEOMETRIC_GROUP_THEORY-0152`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.OutFreeGroupPropertyTAIMGeometricGroupTheoryProblem152Wanted

@[expose] public section

open MathlibExt.GroupTheory.OnPropertyTWanted.OnPropertyT (PropertyT)
open MathlibExt.GroupTheory.OutFreeGroupShared (OutFreeGroup)

/-- The outer automorphism group `Out(F_n)` (`OutFreeGroup n`) has Kazhdan's property (T)
(`PropertyT`, the Ozawa characterization used by Kaluba-Kielak-Nowak) for every `n ≥ 5`. -/
def outFreeGroupHasPropertyT : Prop :=
  ∀ n : ℕ, 5 ≤ n → PropertyT (OutFreeGroup n)

end

open MathlibExt.GroupTheory.OnPropertyTWanted.OnPropertyT (PropertyT)

set_option maxRecDepth 100000

-- The kernel checks of the certificates need several gigabytes each, so they run one by one.
set_option Elab.async false

/-! ### Nielsen transformations generate the automorphism group -/

section

namespace Nielsen
open FreeGroup
variable {n : ℕ}
local notation "Fr" => FreeGroup (Fin n)
local notation "Ls" => List (Fin n × Bool)

/-- maximal cancellation -/
private lemma cancel_list : ∀ (k : ℕ) (L M : Ls), L.length ≤ k → IsReduced L → IsReduced M →
    ∃ p q r : Ls, L = p ++ invRev r ∧ M = r ++ q ∧ IsReduced (p ++ q) := by
  intro k
  induction k with
  | zero =>
    intro L M h _ hM
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact ⟨[], M, [], by simp, by simp, by simpa using hM⟩
  | succ k ih =>
    intro L M h hL hM
    by_cases hr : IsReduced (L ++ M)
    · exact ⟨L, M, [], by simp, by simp, hr⟩
    rcases List.eq_nil_or_concat L with rfl | ⟨L', a, rfl⟩
    · exact absurd (by simpa using hM) hr
    cases M with
    | nil => exact absurd (by simpa using hL) hr
    | cons b M' =>
      have hL' : IsReduced L' := hL.infix ⟨[], [a], by simp⟩
      have hM' : IsReduced M' := hM.infix ⟨[b], [], by simp⟩
      have hab : a.1 = b.1 ∧ a.2 ≠ b.2 := by
        by_contra hcon
        apply hr
        have h1 : IsReduced ([a] ++ (b :: M')) := by
          rw [List.singleton_append, FreeGroup.IsReduced, List.isChain_cons_cons]
          exact ⟨fun h1 => by by_contra h2; exact hcon ⟨h1, h2⟩, hM⟩
        have := IsReduced.append_overlap (L₁ := L') (L₂ := [a]) (L₃ := b :: M') (by simpa using hL)
          h1 (by simp)
        simpa using this
      obtain ⟨p, q, r, h1, h2, h3⟩ := ih L' M' (by simp at h; omega) hL' hM'
      refine ⟨p, q, b :: r, ?_, by simp [h2], h3⟩
      have hb : invRev [b] = [a] := by
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        obtain ⟨rfl, h5⟩ := hab
        simp only [invRev, List.map_cons, List.map_nil, List.reverse_singleton]
        cases a2 <;> cases b2 <;> simp_all
      rw [invRev_cons, hb, h1]; simp

private lemma cancel (x y : Fr) : ∃ p q r : Ls, x.toWord = p ++ invRev r ∧ y.toWord = r ++ q ∧
    (x * y).toWord = p ++ q := by
  obtain ⟨p, q, r, h1, h2, h3⟩ :=
    cancel_list _ x.toWord y.toWord le_rfl isReduced_toWord isReduced_toWord
  refine ⟨p, q, r, h1, h2, ?_⟩
  have : x * y = mk (p ++ q) := by
    rw [← mk_toWord (x := x), ← mk_toWord (x := y), h1, h2, ← mul_mk, ← mul_mk, ← mul_mk,
      ← inv_mk]
    group
  rw [this, toWord_mk, h3.reduce_eq]

/-- numerical value of a word, big-endian -/
private def val : Ls → ℕ
  | [] => 0
  | a :: l => (2 * a.1.val + a.2.toNat) * (2 * n + 1) ^ l.length + val l

private lemma dig_lt (a : Fin n × Bool) : 2 * a.1.val + a.2.toNat < 2 * n + 1 := by
  have := a.1.isLt
  have : a.2.toNat ≤ 1 := by cases a.2 <;> simp
  omega

private lemma val_lt : ∀ l : Ls, val l < (2 * n + 1) ^ l.length
  | [] => by simp [val]
  | a :: l => by
    have h1 := val_lt l
    have h2 := dig_lt a
    rw [val, List.length_cons, pow_succ']
    calc _ < (2 * a.1.val + a.2.toNat) * (2 * n + 1) ^ l.length + (2 * n + 1) ^ l.length := by omega
      _ = (2 * a.1.val + a.2.toNat + 1) * (2 * n + 1) ^ l.length := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2

private lemma val_append : ∀ l m : Ls, val (l ++ m) = val l * (2 * n + 1) ^ m.length + val m
  | [], m => by simp [val]
  | a :: l, m => by
    rw [List.cons_append, val, val, val_append l m, List.length_append, pow_add]; ring

private lemma val_inj : ∀ {l m : Ls}, l.length = m.length → val l = val m → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: m, h, hv => by
    have hl : l.length = m.length := by simpa using h
    have h1 := val_lt l
    have h2 := val_lt m
    rw [val, val, hl] at hv
    rw [hl] at h1
    have hp : 0 < (2 * n + 1) ^ m.length := Nat.pow_pos (by omega)
    have hd : 2 * a.1.val + a.2.toNat = 2 * b.1.val + b.2.toNat := by
      have h3 := congrArg (· / (2 * n + 1) ^ m.length) hv
      rwa [mul_comm, Nat.mul_add_div hp, mul_comm (2 * b.1.val + b.2.toNat), Nat.mul_add_div hp,
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at h3
    rw [hd] at hv
    have hlm := val_inj hl (Nat.add_left_cancel hv)
    have hab : a = b := by
      obtain ⟨⟨a1, ha⟩, a2⟩ := a
      obtain ⟨⟨b1, hb⟩, b2⟩ := b
      cases a2 <;> cases b2 <;> simp at hd ⊢ <;> omega
    rw [hab, hlm]

/-- the first half of a word -/
private def half (x : Fr) : Ls := x.toWord.take (x.norm / 2)

/-- secondary measure: the values of the first halves of a word and of its inverse -/
private def mu (x : Fr) : ℕ := val (half x) + val (half x⁻¹)

private lemma mu_inv (x : Fr) : mu x⁻¹ = mu x := by rw [mu, mu, inv_inv, add_comm]

/-- the length of the cancelled part -/
private def cn (x y : Fr) : ℕ := (x.norm + y.norm - (x * y).norm) / 2

private lemma cancel' (x y : Fr) : ∃ p q r : Ls, x.toWord = p ++ invRev r ∧ y.toWord = r ++ q ∧
    (x * y).toWord = p ++ q ∧ r.length = cn x y := by
  obtain ⟨p, q, r, h1, h2, h3⟩ := cancel x y
  refine ⟨p, q, r, h1, h2, h3, ?_⟩
  simp only [cn, FreeGroup.norm, h1, h2, h3, List.length_append, invRev_length]
  omega

private lemma norm_mul_eq (x y : Fr) : (x * y).norm + 2 * cn x y = x.norm + y.norm := by
  obtain ⟨p, q, r, h1, h2, h3, h4⟩ := cancel' x y
  simp only [FreeGroup.norm, h1, h2, h3, List.length_append, invRev_length]
  omega

private lemma cn_self {x : Fr} (hx : x ≠ 1) : 2 * cn x x < x.norm := by
  obtain ⟨p, q, r, e1, e2, -, e4⟩ := cancel' x x
  by_contra hcon
  have hN : x.norm = x.toWord.length := rfl
  have hpos : x.norm ≠ 0 := fun h => hx (FreeGroup.norm_eq_zero.mp h)
  have hrl : r.length ≤ x.norm := by rw [hN, e2]; simp
  have hpl : x.norm = p.length + r.length := by rw [hN, e1]; simp
  have key : ∀ k (hk : k < r.length), ∃ (h1 : k < x.toWord.length)
      (h2 : x.norm - 1 - k < x.toWord.length),
      (x.toWord[k]).1 = (x.toWord[x.norm - 1 - k]).1 ∧
      (x.toWord[k]).2 = !(x.toWord[x.norm - 1 - k]).2 := by
    intro k hk
    have h1 : k < x.toWord.length := by omega
    have h2 : x.norm - 1 - k < x.toWord.length := by omega
    refine ⟨h1, h2, ?_⟩
    have g1 : x.toWord[k] = r[k] := by
      simp only [e2]; exact List.getElem_append_left hk
    have g2 : x.toWord[x.norm - 1 - k] = ((r[k]).1, !(r[k]).2) := by
      have : x.toWord[x.norm - 1 - k]? = some ((r[k]).1, !(r[k]).2) := by
        rw [e1, List.getElem?_append_right (by omega), invRev,
          List.getElem?_reverse (by simp; omega), List.length_map]
        have : r.length - 1 - (x.norm - 1 - k - p.length) = k := by omega
        rw [this]
        simp [hk]
      rw [List.getElem?_eq_getElem h2] at this
      exact Option.some.inj this
    rw [g1, g2]; simp
  have hred : FreeGroup.IsReduced x.toWord := isReduced_toWord
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem] at hred
  rcases Nat.even_or_odd' x.norm with ⟨m, hm | hm⟩
  · obtain ⟨h1, h2, h3, h4⟩ := key (m - 1) (by omega)
    have h5 : x.norm - 1 - (m - 1) = m - 1 + 1 := by omega
    simp only [h5] at h3 h4
    have := hred (m - 1) (by omega) h3
    rw [h4] at this
    simp at this
  · obtain ⟨h1, h2, h3, h4⟩ := key m (by omega)
    have h5 : x.norm - 1 - m = m := by omega
    simp only [h5] at h4
    simp at h4

/-- tie-breaking -/
private lemma mu_lt {x y : Fr} (h2 : 2 * cn x y = y.norm) (h3 : y.norm ≤ x.norm)
    (hv : val (half y⁻¹) < val (half y)) :
    (x * y).norm = x.norm ∧ mu (x * y) < mu x := by
  obtain ⟨p, q, r, e1, e2, e3, e4⟩ := cancel' x y
  have hn := norm_mul_eq x y
  refine ⟨by omega, ?_⟩
  have ln : y.norm = r.length + q.length := by simp [FreeGroup.norm, e2]
  have lx : x.norm = p.length + r.length := by simp [FreeGroup.norm, e1]
  have hq : q.length = r.length := by omega
  have hhy : half y = r := by
    have : y.norm / 2 = r.length := by omega
    rw [half, this, e2, List.take_left']; rfl
  have hhy' : half y⁻¹ = invRev q := by
    have : y⁻¹.norm / 2 = (invRev q).length := by rw [norm_inv_eq, invRev_length]; omega
    rw [half, this, toWord_inv, e2, invRev_append, List.take_left']; rfl
  rw [hhy, hhy'] at hv
  have hxy : (x * y).norm = x.norm := by omega
  -- halves of x and x*y
  have h4 : half (x * y) = half x := by
    rw [half, half, hxy, e3, e1, List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
  have h5 : half x⁻¹ = r ++ (invRev p).take (x.norm / 2 - r.length) := by
    rw [half, norm_inv_eq, toWord_inv, e1, invRev_append, invRev_invRev, List.take_append,
      List.take_of_length_le (by omega)]
  have h6 : half (x * y)⁻¹ = invRev q ++ (invRev p).take (x.norm / 2 - r.length) := by
    rw [half, norm_inv_eq, hxy, toWord_inv, e3, invRev_append, List.take_append,
      List.take_of_length_le (by rw [invRev_length]; omega), invRev_length, hq]
  rw [mu, mu, h4, h5, h6, val_append, val_append]
  have h7 : 0 < (2 * n + 1) ^ ((invRev p).take (x.norm / 2 - r.length)).length :=
    Nat.pow_pos (by omega)
  have := Nat.mul_lt_mul_of_pos_right hv h7
  omega

/-- opposite letter -/
private def opp (a : Fin n × Bool) : Fin n × Bool := (a.1, !a.2)

private lemma growth (v : Fin n × Bool → Fr)
    (h1 : ∀ a b, b ≠ opp a → 2 * cn (v a) (v b) ≤ (v a).norm)
    (h1' : ∀ a b, b ≠ opp a → 2 * cn (v a) (v b) ≤ (v b).norm)
    (h2 : ∀ a b d, b ≠ opp a → d ≠ opp b → cn (v a) (v b) + cn (v b) (v d) < (v b).norm)
    (hne : ∀ a, 0 < (v a).norm) : ∀ (L : Ls) (a : Fin n × Bool), FreeGroup.IsReduced (a :: L) →
    ∃ s s' w : Ls, (v a * (L.map v).prod).toWord = s ++ w ∧ (v a).toWord = s ++ s' ∧
      L.length ≤ w.length ∧ s ≠ [] ∧ ∀ e, a ≠ opp e → cn (v e) (v a) < s.length
  | [], a, _ => by
    refine ⟨(v a).toWord, [], [], by simp, by simp, by simp, ?_, fun e he => ?_⟩
    · intro h; have := hne a; rw [FreeGroup.norm, h] at this; simp at this
    · have := h1' e a he
      have := hne a
      change _ < (v a).norm; omega
  | b :: L, a, hr => by
    have hab : b ≠ opp a := by
      rintro rfl
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hr
      have := hr.1 rfl
      simp [opp] at this
    have hr' : FreeGroup.IsReduced (b :: L) := hr.infix ⟨[a], [], by simp⟩
    obtain ⟨s, s', w, i1, i2, i3, -, i5⟩ := growth v h1 h1' h2 hne L b hr'
    have hc := i5 a hab
    obtain ⟨p, q, r, e1, e2, e3, e4⟩ := cancel' (v a) (v b)
    rw [← e4] at hc
    rw [i2] at e2
    obtain ⟨t, rfl⟩ : ∃ t, s = r ++ t := by
      have h3 : r = s.take r.length := by
        have := congrArg (List.take r.length) e2
        rw [List.take_append_of_le_length hc.le, List.take_left'] at this
        · exact this.symm
        · rfl
      exact ⟨s.drop r.length, by conv_rhs => rw [h3]
                                 rw [List.length_take, min_eq_left hc.le, List.take_append_drop]⟩
    rw [List.append_assoc] at e2
    have hq := List.append_cancel_left e2
    have ht : t ≠ [] := by rintro rfl; simp at hc
    have hred : FreeGroup.IsReduced (p ++ (t ++ w)) := by
      rw [← List.append_assoc]
      refine IsReduced.append_overlap ?_ ?_ ht
      · have : FreeGroup.IsReduced (p ++ q) := e3 ▸ isReduced_toWord
        rw [← hq] at this
        exact this.infix ⟨[], s', by simp⟩
      · have : FreeGroup.IsReduced (r ++ t ++ w) := i1 ▸ isReduced_toWord
        exact this.infix ⟨r, [], by simp⟩
    refine ⟨p, invRev r, t ++ w, ?_, e1, ?_, ?_, fun e he => ?_⟩
    · have : v a * ((b :: L).map v).prod = mk (p ++ (t ++ w)) := by
        rw [List.map_cons, List.prod_cons, ← mk_toWord (x := v b * _), i1, ← mk_toWord (x := v a),
          e1]
        simp only [← mul_mk, ← inv_mk]
        group
      rw [this, toWord_mk, hred.reduce_eq]
    · have : 0 < t.length := List.length_pos_iff.mpr ht
      rw [List.length_cons, List.length_append]; omega
    · intro hp
      have h3 := h1 a b hab
      have h4 := hne a
      have h5 : (v a).norm = p.length + r.length := by simp [FreeGroup.norm, e1]
      rw [hp] at h5; simp at h5; omega
    · have h3 := h2 e a b he hab
      have h5 : (v a).norm = p.length + r.length := by simp [FreeGroup.norm, e1]
      omega

/-- the group element of a letter -/
private def lt (a : Fin n × Bool) : Fr := mk [a]

private lemma lt_opp (a : Fin n × Bool) : lt (opp a) = (lt a)⁻¹ := by
  rw [lt, lt, inv_mk]; simp [invRev, opp]

private lemma mk_eq_prod (L : Ls) : mk L = (L.map lt).prod := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, List.prod_cons, ← ih, lt, mul_mk]; rfl

/-- endomorphism sending `x_i` to `x_i a` or `a x_i` and fixing other generators (a transvection
when `a.1 ≠ i`) -/
private def tvHom (i : Fin n) (a : Fin n × Bool) (side : Bool) : Fr →* Fr :=
  FreeGroup.lift fun k => if k = i then (if side then of i * lt a else lt a * of i) else of k

private lemma tvHom_lt {i : Fin n} {a : Fin n × Bool} (h : a.1 ≠ i) (b : Fin n × Bool)
    (side : Bool) :
    tvHom i b side (lt a) = lt a := by
  obtain ⟨j, c⟩ := a
  have h' : j ≠ i := h
  cases c
  · change tvHom i _ side (of j)⁻¹ = (of j)⁻¹
    simp [tvHom, h']
  · change tvHom i _ side (of j) = of j
    simp [tvHom, h']

private lemma tvHom_of (i : Fin n) (a : Fin n × Bool) (side : Bool) (k : Fin n) :
    tvHom i a side (of k) =
      if k = i then (if side then of i * lt a else lt a * of i) else of k := by
  simp [tvHom]

private lemma tvHom_comp {i : Fin n} {a : Fin n × Bool} (h : a.1 ≠ i) (side : Bool) :
    (tvHom i (opp a) side).comp (tvHom i a side) = MonoidHom.id _ := by
  ext k
  rw [MonoidHom.comp_apply, tvHom_of, MonoidHom.id_apply]
  by_cases hk : k = i
  · subst hk
    cases side
    · rw [ite_eq_left rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [_root_.map_mul, tvHom_lt h, tvHom_of, lt_opp]; simp
    · rw [ite_eq_left rfl]
      simp only [↓reduceIte]
      rw [_root_.map_mul, tvHom_lt h, tvHom_of, lt_opp]; simp
  · rw [ite_eq_right hk, tvHom_of, ite_eq_right hk]

open scoped Classical in
/-- transvection `x_i ↦ x_i a` or `a x_i` when `a.1 ≠ i`, and `1` when `a.1 = i` -/
private def tv (i : Fin n) (a : Fin n × Bool) (side : Bool) : MulAut Fr :=
  if h : a.1 ≠ i then
    MonoidHom.toMulEquiv (tvHom i a side) (tvHom i (opp a) side) (tvHom_comp h side) (by
      have := tvHom_comp (a := opp a) h side
      simpa [opp] using this)
  else 1

private lemma tv_of {i : Fin n} {a : Fin n × Bool} (h : a.1 ≠ i) (side : Bool) (x : Fr) :
    tv i a side x = tvHom i a side x := by
  rw [tv, dite_eq_left h]; rfl

/-- the inverse of an automorphism permuting the letters permutes the letters -/
private lemma inv_letter {φ : MulAut Fr} (hφ : ∀ i, ∃ a, φ (of i) = lt a) (j : Fin n) :
    ∃ a, φ⁻¹ (of j) = lt a := by
  choose a ha using hφ
  have hinj : Function.Injective fun i => (a i).1 := by
    intro i j hij
    have h1 : φ (of i) = φ (of j) ∨ φ (of i) = φ (of j)⁻¹ := by
      rw [_root_.map_inv, ha, ha, ← lt_opp]
      have hij' : (a i).1 = (a j).1 := hij
      by_cases h2 : (a i).2 = (a j).2
      · exact Or.inl (congrArg lt (Prod.ext hij' h2))
      · refine Or.inr (congrArg lt (Prod.ext hij' ?_))
        change _ = !(a j).2
        revert h2; cases (a i).2 <;> cases (a j).2 <;> simp
    rcases h1 with h1 | h1
    · exact of_injective (φ.injective h1)
    · have := φ.injective h1
      have := congrArg toWord this
      rw [toWord_inv, toWord_of, toWord_of] at this
      simp [invRev] at this
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj j
  refine ⟨(i, (a i).2), ?_⟩
  have h1 := ha i
  have h2 : a i = (j, (a i).2) := Prod.ext hi rfl
  apply φ.injective
  rw [MulAut.apply_inv_self]
  rw [h2] at h1
  cases hc : (a i).2
  · rw [hc] at h1
    change _ = φ (of i)⁻¹
    rw [_root_.map_inv, h1, ← lt_opp]; rfl
  · rw [hc] at h1
    exact h1.symm

/-- signed permutations -/
private def W (n : ℕ) : Subgroup (MulAut (FreeGroup (Fin n))) where
  carrier := {φ | ∀ i, ∃ a, φ (of i) = lt a}
  one_mem' i := ⟨(i, true), rfl⟩
  mul_mem' := by
    intro φ ψ hφ hψ i
    obtain ⟨⟨j, c⟩, h⟩ := hψ i
    obtain ⟨a, h'⟩ := hφ j
    rw [MulAut.mul_apply, h]
    cases c
    · refine ⟨opp a, ?_⟩
      change φ (of j)⁻¹ = _
      rw [_root_.map_inv, h', lt_opp]
    · exact ⟨a, h'⟩
  inv_mem' hφ := inv_letter hφ

private instance : Finite (W n) := by
  classical
  have h : ∀ φ : W n, ∀ i, ∃ a, φ.1 (of i) = lt a := fun φ => φ.2
  choose f hf using h
  refine Finite.of_injective f fun φ ψ hφψ => ?_
  ext1
  apply MulEquiv.toMonoidHom_injective
  ext i
  change φ.1 (of i) = ψ.1 (of i)
  rw [hf, hf, hφψ]

/-- the set of transvections -/
private noncomputable def S (n : ℕ) : Finset (MulAut (FreeGroup (Fin n))) := by
  classical
  exact ((Finset.univ : Finset (Fin n × (Fin n × Bool) × Bool)).filter
    fun p => p.2.1.1 ≠ p.1).image fun p => tv p.1 p.2.1 p.2.2

private lemma tv_mem_S {i : Fin n} {a : Fin n × Bool} (h : a.1 ≠ i) (side : Bool) :
    tv i a side ∈ S n := by
  classical
  exact Finset.mem_image.mpr ⟨(i, a, side), by simpa using h, rfl⟩

private lemma tv_inv {i : Fin n} {a : Fin n × Bool} (h : a.1 ≠ i) (side : Bool) :
    (tv i a side)⁻¹ = tv i (opp a) side := by
  rw [inv_eq_iff_mul_eq_one]
  ext x
  rw [MulAut.mul_apply, tv_of (a := opp a) h, tv_of h]
  have := DFunLike.congr_fun (tvHom_comp (a := opp a) h side) x
  simpa [opp] using this

/-- lexicographic measure -/
private def meas (u : Fin n → Fr) : ℕ ×ₗ ℕ := toLex (∑ i, (u i).norm, ∑ i, mu (u i))

private lemma meas_lt {u u' : Fin n → Fr} (i : Fin n) (h : ∀ k, k ≠ i → u' k = u k)
    (h1 : (u' i).norm < (u i).norm ∨ ((u' i).norm = (u i).norm ∧ mu (u' i) < mu (u i))) :
    meas u' < meas u := by
  classical
  have e : ∀ f : Fr → ℕ, ∑ k, f (u' k) = f (u' i) + ∑ k ∈ Finset.univ.erase i, f (u k) := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.ne_of_mem_erase hk)]
  have e' : ∀ f : Fr → ℕ, ∑ k, f (u k) = f (u i) + ∑ k ∈ Finset.univ.erase i, f (u k) := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [meas, meas, Prod.Lex.toLex_lt_toLex]
  simp only [e norm, e' norm, e mu, e' mu]
  rcases h1 with h1 | ⟨h1, h2⟩
  · left; omega
  · right; omega

private theorem gen (φ : MulAut Fr) : φ ∈ Subgroup.closure ((W n : Set (MulAut Fr)) ∪ S n) := by
  set K := Subgroup.closure ((W n : Set (MulAut Fr)) ∪ S n) with hK
  obtain ⟨ψ, ⟨k0, hk0, rfl⟩, hmin⟩ := WellFounded.has_min
    (InvImage.wf (fun ψ : MulAut Fr => meas fun i => ψ (of i)) wellFounded_lt)
    {ψ | ∃ k ∈ K, ψ = φ * k} ⟨φ, 1, K.one_mem, by simp⟩
  set ψ := φ * k0 with hψ
  suffices ψ ∈ K by
    have h := K.mul_mem this (K.inv_mem hk0)
    rwa [hψ, mul_inv_cancel_right] at h
  -- images of letters
  set v : Fin n × Bool → Fr := fun a => ψ (lt a) with hv
  have vopp : ∀ a, v (opp a) = (v a)⁻¹ := fun a => by
    change ψ _ = (ψ _)⁻¹; rw [lt_opp, _root_.map_inv]
  have oppopp : ∀ a : Fin n × Bool, opp (opp a) = a := fun a => by simp [opp]
  have move : ∀ (i : Fin n) (b : Fin n × Bool) (side : Bool), b.1 ≠ i →
      ¬ (((if side then v (i, true) * v b else v b * v (i, true)).norm < (v (i, true)).norm) ∨
        ((if side then v (i, true) * v b else v b * v (i, true)).norm = (v (i, true)).norm ∧
        mu (if side then v (i, true) * v b else v b * v (i, true)) < mu (v (i, true)))) := by
    intro i b side hb hcon
    refine hmin (ψ * tv i b side) ⟨k0 * tv i b side, K.mul_mem hk0
      (Subgroup.subset_closure (Or.inr (tv_mem_S hb side))), by rw [hψ, mul_assoc]⟩ ?_
    refine meas_lt i (fun k hk => ?_) ?_
    · rw [MulAut.mul_apply, tv_of hb, tvHom_of, ite_eq_right hk]
    · have : (ψ * tv i b side) (of i) =
          if side then v (i, true) * v b else v b * v (i, true) := by
        rw [MulAut.mul_apply, tv_of hb, tvHom_of, ite_eq_left rfl]
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte, _root_.map_mul]; rfl
        · simp only [↓reduceIte, _root_.map_mul]; rfl
      rw [this]; exact hcon
  have P : ∀ a b, a.1 ≠ b.1 → (v a).norm ≤ (v a * v b).norm ∧
      ((v a * v b).norm = (v a).norm → mu (v a) ≤ mu (v a * v b)) := by
    rintro ⟨i, c⟩ b hab
    cases c
    · have h := move i (opp b) false (Ne.symm hab)
      have e : v (i, false) * v b = (v (opp b) * v (i, true))⁻¹ := by
        have : v (i, false) = (v (i, true))⁻¹ := vopp (i, true)
        rw [this, vopp]; group
      have e' : v (i, false) = (v (i, true))⁻¹ := vopp (i, true)
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [e, e', norm_inv_eq, norm_inv_eq, mu_inv, mu_inv]
      omega
    · have h := move i b true (Ne.symm hab)
      simp only [↓reduceIte] at h
      omega
  have vne : ∀ a, 0 < (v a).norm := by
    intro a
    rw [Nat.pos_iff_ne_zero, Ne, FreeGroup.norm_eq_zero]
    intro h
    have h2 : lt a = 1 := ψ.injective (h.trans (_root_.map_one ψ).symm)
    have h3 := congrArg toWord h2
    rw [lt, toWord_mk, toWord_one] at h3
    simp at h3
  have eqb : ∀ {a b : Fin n × Bool}, b ≠ opp a → a.1 = b.1 → a = b := by
    rintro ⟨i, c⟩ ⟨j, d⟩ h1 h2
    obtain rfl : i = j := h2
    cases c <;> cases d <;> first | rfl | exact absurd rfl h1
  have h1' : ∀ a b, b ≠ opp a → 2 * cn (v a) (v b) ≤ (v b).norm := by
    intro a b hab
    have h3 := norm_mul_eq (v a) (v b)
    by_cases h : a.1 = b.1
    · obtain rfl := eqb hab h
      exact (cn_self fun h => (vne a).ne' (FreeGroup.norm_eq_zero.mpr h)).le
    · have := (P a b h).1; omega
  have cninv : ∀ x y : Fr, cn y⁻¹ x⁻¹ = cn x y := by
    intro x y
    rw [cn, cn, ← mul_inv_rev, norm_inv_eq, norm_inv_eq, norm_inv_eq, add_comm]
  have oppne : ∀ {a b : Fin n × Bool}, b ≠ opp a → opp a ≠ opp (opp b) := by
    intro a b h h'; rw [oppopp] at h'; exact h h'.symm
  have h1 : ∀ a b, b ≠ opp a → 2 * cn (v a) (v b) ≤ (v a).norm := by
    intro a b hab
    have := h1' (opp b) (opp a) (oppne hab)
    rwa [vopp, vopp, cninv, norm_inv_eq] at this
  have h2 : ∀ a b d, b ≠ opp a → d ≠ opp b →
      cn (v a) (v b) + cn (v b) (v d) < (v b).norm := by
    intro a b d hab hbd
    have g1 := h1' a b hab
    have g2 := h1 b d hbd
    by_contra hcon
    have g3 : 2 * cn (v a) (v b) = (v b).norm := by omega
    have g4 : 2 * cn (v b) (v d) = (v b).norm := by omega
    have hb1 : v b ≠ 1 := fun h => (vne b).ne' (FreeGroup.norm_eq_zero.mpr h)
    have n1 : a.1 ≠ b.1 := fun h => by
      obtain rfl := eqb hab h
      exact (cn_self hb1).ne g3
    have n2 : d.1 ≠ b.1 := fun h => by
      obtain rfl := eqb hbd h.symm
      exact (cn_self hb1).ne g4
    rcases lt_trichotomy (val (half (v b)⁻¹)) (val (half (v b))) with hlt | heq | hgt
    · obtain ⟨m1, m2⟩ := mu_lt g3 (by have := h1 a b hab; omega) hlt
      have := (P a b n1).2 m1; omega
    · have hl : (half (v b)⁻¹).length = (half (v b)).length := by
        simp only [half, List.length_take, norm_inv_eq]
        have e1 : (v b)⁻¹.toWord.length = (v b).norm := norm_inv_eq
        have e2 : (v b).toWord.length = (v b).norm := rfl
        rw [e1, e2]
      have := val_inj hl heq
      obtain ⟨p, q, r, e1, e2, e3, e4⟩ := cancel' (v a) (v b)
      have hq : q.length = r.length := by
        have : (v b).norm = r.length + q.length := by simp [FreeGroup.norm, e2]
        omega
      have f1 : half (v b) = r := by
        have : (v b).norm / 2 = r.length := by omega
        rw [half, this, e2, List.take_left']; rfl
      have f2 : half (v b)⁻¹ = invRev q := by
        have : (v b)⁻¹.norm / 2 = (invRev q).length := by rw [norm_inv_eq, invRev_length]; omega
        rw [half, this, toWord_inv, e2, invRev_append, List.take_left']; rfl
      rw [f1, f2] at this
      apply hb1
      rw [← mk_toWord (x := v b), e2, ← this, ← mul_mk, ← inv_mk, inv_mul_cancel]
    · have g5 : 2 * cn (v d)⁻¹ (v b)⁻¹ = (v b)⁻¹.norm := by rw [cninv, norm_inv_eq]; exact g4
      obtain ⟨m1, m2⟩ := mu_lt g5 (by
        rw [norm_inv_eq, norm_inv_eq]; have := h1' b d hbd; omega) (by rwa [inv_inv])
      rw [← vopp, ← vopp] at m1 m2
      have := (P (opp d) (opp b) n2).2 m1; omega
  -- each generator is the image of a letter
  have key : ∀ j, ∃ a, ψ⁻¹ (of j) = lt a := by
    intro j
    have hw : (((ψ⁻¹ (of j)).toWord).map v).prod = of j := by
      have : ((ψ⁻¹ (of j)).toWord.map v).prod = ψ (((ψ⁻¹ (of j)).toWord.map lt).prod) := by
        rw [map_list_prod, List.map_map]; rfl
      rw [this, ← mk_eq_prod, mk_toWord, MulAut.apply_inv_self]
    have hr : FreeGroup.IsReduced (ψ⁻¹ (of j)).toWord := isReduced_toWord
    have hm : mk (ψ⁻¹ (of j)).toWord = ψ⁻¹ (of j) := mk_toWord
    generalize (ψ⁻¹ (of j)).toWord = L at hw hr hm
    cases L with
    | nil => simp at hw
    | cons a L =>
      obtain ⟨s, s', w, i1, i2, i3, i4, -⟩ := growth v h1 h1' h2 vne L a hr
      rw [← List.prod_cons, ← List.map_cons, hw, toWord_of] at i1
      have h3 := congrArg List.length i1
      have h4 : 0 < s.length := List.length_pos_iff.mpr i4
      rw [List.length_append, List.length_singleton] at h3
      have : L = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      exact ⟨a, hm.symm⟩
  have : ψ⁻¹ ∈ W n := key
  have := K.inv_mem (Subgroup.subset_closure (Or.inl this))
  rwa [inv_inv] at this

end Nielsen

end

/-! ### Affine isometric actions -/

section

open scoped InnerProductSpace

/-- An affine isometric action -/
private structure Coc (G : Type*) [Group G] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  π : G →* (E ≃ₗᵢ[ℝ] E)
  b : G → E
  map_mul : ∀ g h, b (g * h) = b g + π g (b h)

namespace Coc
variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc G E)

private lemma b_one : c.b 1 = 0 := by simpa using c.map_mul 1 1

private lemma π_mul (g h : G) (x : E) : c.π (g * h) x = c.π g (c.π h x) := by
  rw [_root_.map_mul]; rfl

private lemma π_one (x : E) : c.π 1 x = x := by rw [_root_.map_one]; rfl

private lemma π_inv_b (g : G) : c.π g⁻¹ (c.b g) = - c.b g⁻¹ := by
  have h := c.map_mul g⁻¹ g
  rw [inv_mul_cancel, c.b_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

private lemma inner_π (g : G) (x y : E) : ⟪x, c.π g y⟫_ℝ = ⟪c.π g⁻¹ x, y⟫_ℝ := by
  rw [← (c.π g).inner_map_map (c.π g⁻¹ x) y, ← c.π_mul, mul_inv_cancel, c.π_one]

private lemma norm_b_inv (g : G) : ‖c.b g⁻¹‖ = ‖c.b g‖ := by
  rw [← norm_neg, ← c.π_inv_b, LinearIsometryEquiv.norm_map]

/-- change of base point -/
private def shift (v : E) : Coc G E where
  π := c.π
  b g := c.b g + (c.π g v - v)
  map_mul g h := by
    simp only [c.map_mul, c.π_mul, map_add, map_sub]; abel

private lemma shift_b (v : E) (g : G) : (c.shift v).b g = c.b g + (c.π g v - v) := rfl

private lemma shift_shift (v w : E) : (c.shift v).shift w = c.shift (v + w) := by
  have : ∀ g, ((c.shift v).shift w).b g = (c.shift (v + w)).b g := by
    intro g
    simp only [shift_b]
    change _ + (c.π g w - w) = _
    rw [map_add]; abel
  simp only [shift] at this ⊢
  congr 1
  funext g; exact this g

/-- A finite subgroup fixes a point, no farther from the origin than the subgroup moves it. -/
private lemma exists_shift_eq_zero (W : Subgroup G) [Finite W] {R : ℝ}
    (hR : ∀ w ∈ W, ‖c.b w‖ ≤ R) : ∃ v : E, ‖v‖ ≤ R ∧ ∀ w ∈ W, (c.shift v).b w = 0 := by
  classical
  have := Fintype.ofFinite W
  let N : ℝ := Fintype.card W
  have hN : N ≠ 0 := by simp [N, Fintype.card_ne_zero]
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N⁻¹ • ∑ w : W, c.b w, ?_, fun w hw => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN0)]
    have h1 : ‖∑ w : W, c.b w‖ ≤ N * R := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun (w : W) _ => hR w w.2).trans_eq ?_)
      simp [N]
    calc N⁻¹ * ‖∑ w : W, c.b w‖ ≤ N⁻¹ * (N * R) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN0)
      _ = R := inv_mul_cancel_left₀ hN R
  have h1 : ∑ u : W, c.b (w * u) = ∑ u : W, c.b u := by
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨w, hw⟩ : W)) _ _ fun u => ?_
    simp
  simp only [c.map_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at h1
  rw [← _root_.map_sum] at h1
  have h2 : N⁻¹ • (Fintype.card W • c.b w) = c.b w := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have h3 := congrArg (fun x => N⁻¹ • x) h1
  simp only [smul_add, h2] at h3
  rw [shift_b, _root_.map_smul, ← add_sub_assoc, h3, sub_self]

/-- energy decrease along the gradient -/
private lemma energy_shift (S : Finset G) (hS : ∀ t ∈ S, t⁻¹ ∈ S) (hne : 0 < S.card) :
    ∑ t ∈ S, ‖(c.shift ((2 * (S.card : ℝ))⁻¹ • ∑ t ∈ S, c.b t)).b t‖ ^ 2 ≤
      ∑ t ∈ S, ‖c.b t‖ ^ 2 - (S.card : ℝ)⁻¹ * ‖∑ t ∈ S, c.b t‖ ^ 2 := by
  set v := ∑ t ∈ S, c.b t with hv
  set N : ℝ := (S.card : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.mpr hne
  set τ : ℝ := (2 * N)⁻¹ with hτ
  have hinv : ∑ t ∈ S, c.b t⁻¹ = v :=
    Finset.sum_nbij' (fun t => t⁻¹) (fun t => t⁻¹) hS hS (by simp) (by simp) (by simp)
  have h1 : ∑ t ∈ S, ⟪c.b t, c.π t v - v⟫_ℝ = - 2 * ‖v‖ ^ 2 := by
    have : ∀ t ∈ S, ⟪c.b t, c.π t v - v⟫_ℝ = - ⟪c.b t⁻¹, v⟫_ℝ - ⟪c.b t, v⟫_ℝ := by
      intro t _
      rw [inner_sub_right, c.inner_π, c.π_inv_b, inner_neg_left]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← sum_inner, ← sum_inner, hinv, ← hv, real_inner_self_eq_norm_sq]
    ring
  have h2 : ∀ t ∈ S, ‖(c.shift (τ • v)).b t‖ ^ 2 ≤
      ‖c.b t‖ ^ 2 + 2 * τ * ⟪c.b t, c.π t v - v⟫_ℝ + τ ^ 2 * (4 * ‖v‖ ^ 2) := by
    intro t _
    have e : (c.shift (τ • v)).b t = c.b t + τ • (c.π t v - v) := by
      rw [shift_b, _root_.map_smul, smul_sub]
    rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow]
    have h3 : ‖c.π t v - v‖ ≤ 2 * ‖v‖ := by
      have := norm_sub_le (c.π t v) v
      rw [LinearIsometryEquiv.norm_map] at this; linarith
    have h4 : ‖c.π t v - v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg (c.π t v - v), norm_nonneg v]
    have h5 : ‖τ‖ ^ 2 = τ ^ 2 := by simp
    rw [h5]
    nlinarith [sq_nonneg τ, mul_le_mul_of_nonneg_left h4 (sq_nonneg τ)]
  refine (Finset.sum_le_sum h2).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const,
    nsmul_eq_mul, ← hN, hτ]
  field_simp
  ring

/-- one shift step preserving `W`-invariance bounds the `S`-energy by `q` times the old energy
(a contraction when `q < 1`) -/
private lemma exists_step (W : Subgroup G) (S : Finset G) (hS : ∀ t ∈ S, t⁻¹ ∈ S)
    (hWS : ∀ w ∈ W, ∀ t ∈ S, w * t * w⁻¹ ∈ S) {q : ℝ} (hc : ∀ w ∈ W, c.b w = 0)
    (hgap : (1 - q) * (S.card * ∑ t ∈ S, ‖c.b t‖ ^ 2) ≤ ‖∑ t ∈ S, c.b t‖ ^ 2) :
    ∃ v : E, (∀ w ∈ W, (c.shift v).b w = 0) ∧
      ∑ t ∈ S, ‖(c.shift v).b t‖ ^ 2 ≤ q * ∑ t ∈ S, ‖c.b t‖ ^ 2 ∧
      ‖v‖ ≤ √(∑ t ∈ S, ‖c.b t‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · refine ⟨0, fun w hw => by simp [shift_b, hc w hw], ?_, by simp⟩
    simp [Finset.card_eq_zero.mp h0]
  have hM : (0 : ℝ) < S.card := Nat.cast_pos.mpr hpos
  set e := ∑ t ∈ S, ‖c.b t‖ ^ 2 with he
  set v := ∑ t ∈ S, c.b t with hv
  have hle : ∀ t ∈ S, ‖c.b t‖ ≤ √e := fun t ht =>
    Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun t => ‖c.b t‖ ^ 2) (fun _ _ => by positivity) ht)
  refine ⟨(2 * (S.card : ℝ))⁻¹ • v, fun w hw => ?_, ?_, ?_⟩
  · have hb : ∀ t, c.π w (c.b t) = c.b (w * t * w⁻¹) := by
      intro t
      rw [c.map_mul, c.map_mul, hc w hw, hc _ (W.inv_mem hw)]; simp
    have : c.π w v = v := by
      rw [hv, _root_.map_sum]
      refine Finset.sum_nbij' (fun t => w * t * w⁻¹) (fun t => w⁻¹ * t * w)
        (hWS w hw) (fun t ht => ?_) (fun t _ => by group) (fun t _ => by group)
        (fun t _ => hb t)
      simpa using hWS _ (W.inv_mem hw) t ht
    rw [shift_b, _root_.map_smul, this, hc w hw]; simp
  · refine (c.energy_shift S hS hpos).trans ?_
    have h2 : (1 - q) * e ≤ (S.card : ℝ)⁻¹ * ‖v‖ ^ 2 := by
      calc (1 - q) * e = (S.card : ℝ)⁻¹ * ((1 - q) * (S.card * e)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)
    linarith
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖v‖ ≤ S.card * √e := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hle).trans_eq ?_)
      simp
    calc (2 * (S.card : ℝ))⁻¹ * ‖v‖ ≤ (2 * (S.card : ℝ))⁻¹ * (S.card * √e) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = √e / 2 := by field_simp
      _ ≤ _ := by linarith [Real.sqrt_nonneg e]

/-- An affine isometric action whose generators move the origin little has a fixed point close to
the origin, if the energy satisfies the gap inequality at the points fixed by the finite group. -/
private theorem exists_fixed_of_gap (W : Subgroup G) [Finite W] (S : Finset G)
    (hS : ∀ t ∈ S, t⁻¹ ∈ S) (hWS : ∀ w ∈ W, ∀ t ∈ S, w * t * w⁻¹ ∈ S)
    (hgen : Subgroup.closure ((W : Set G) ∪ S) = ⊤) {l : ℝ} (hl : 0 < l) :
    ∃ K : ℝ, 0 < K ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
      (∀ c : Coc G E, (∀ w ∈ W, c.b w = 0) →
        l * ∑ t ∈ S, ‖c.b t‖ ^ 2 ≤ ‖∑ t ∈ S, c.b t‖ ^ 2) →
      ∀ (c : Coc G E) (R : ℝ), (∀ g ∈ (W : Set G) ∪ S, ‖c.b g‖ ≤ R) →
        ∃ v : E, ‖v‖ ≤ K * R ∧ ∀ g, (c.shift v).b g = 0 := by
  classical
  set N : ℝ := (S.card : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by simp [hN]
  have hN0 : 0 < N := by linarith
  set q : ℝ := 1 - min l (N / 2) / N with hq
  have hq1 : q < 1 := by
    have : 0 < min l (N / 2) / N := by positivity
    linarith
  have hq0 : 0 < q := by
    have : min l (N / 2) / N ≤ 1 / 2 := by
      rw [div_le_iff₀ hN0]; linarith [min_le_right l (N / 2)]
    linarith
  set r : ℝ := √q with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by rw [hr, Real.sqrt_lt' one_pos]; simpa using hq1
  have hr2 : 0 < 1 - r := by linarith
  refine ⟨1 + 3 * √(S.card : ℝ) / (1 - r), by positivity, fun E _ _ _ hgap c R hR => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 1 (Or.inl W.one_mem))
  obtain ⟨v0, hv0, hW0⟩ := c.exists_shift_eq_zero W fun w hw => hR w (Or.inl hw)
  set c0 := c.shift v0 with hc0
  -- the energy at a point
  set e : E → ℝ := fun v => ∑ t ∈ S, ‖(c0.shift v).b t‖ ^ 2 with he
  have he0 : ∀ v, 0 ≤ e v := fun v => Finset.sum_nonneg fun _ _ => by positivity
  have step : ∀ v : {v : E // ∀ w ∈ W, (c0.shift v).b w = 0},
      ∃ u : {v : E // ∀ w ∈ W, (c0.shift v).b w = 0}, e u ≤ q * e v ∧ ‖(v : E) - u‖ ≤ √(e v) := by
    rintro ⟨v, hv⟩
    obtain ⟨u, h1, h2, h3⟩ := (c0.shift v).exists_step W S hS hWS (q := q) hv (by
      refine le_trans ?_ (hgap _ hv)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (he0 v)
      calc (1 - q) * S.card ≤ (1 - q) * N :=
            mul_le_mul_of_nonneg_left (by simp [hN]) (by linarith)
        _ = min l (N / 2) := by rw [hq, sub_sub_cancel, div_mul_cancel₀ _ hN0.ne']
        _ ≤ l := min_le_left _ _)
    rw [shift_shift] at h1 h2
    exact ⟨⟨v + u, h1⟩, h2, by simpa using h3⟩
  choose f hf1 hf2 using step
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → {v : E // ∀ w ∈ W, (c0.shift v).b w = 0},
      (x 0 : E) = 0 ∧ ∀ k, x (k + 1) = f (x k) :=
    ⟨fun k => f^[k] ⟨0, fun w hw => by simp [shift_b, hW0 w hw]⟩, rfl,
      fun k => Function.iterate_succ_apply' f k _⟩
  have hxe : ∀ k, √(e (x k)) ≤ √(e 0) * r ^ k := by
    intro k
    induction k with
    | zero => rw [hx0]; simp
    | succ k ih =>
      rw [hxs]
      calc √(e (f (x k))) ≤ √(q * e (x k)) := Real.sqrt_le_sqrt (hf1 _)
        _ = r * √(e (x k)) := by rw [Real.sqrt_mul hq0.le]
        _ ≤ r * (√(e 0) * r ^ k) := mul_le_mul_of_nonneg_left ih hr0
        _ = _ := by ring
  have hd : ∀ k, dist (x k : E) (x (k + 1)) ≤ √(e 0) * r ^ k := fun k => by
    rw [dist_eq_norm, hxs]
    exact (hf2 _).trans (hxe k)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr1 hd)
  have ha0 : ‖a‖ ≤ √(e 0) / (1 - r) := by
    have := dist_le_of_le_geometric_of_tendsto₀ r _ hr1 hd ha
    rwa [hx0, dist_zero_left] at this
  have hlim : ∀ g, Filter.Tendsto (fun k => (c0.shift (x k : E)).b g) Filter.atTop
      (nhds ((c0.shift a).b g)) := fun g => by
    simp only [shift_b]
    exact tendsto_const_nhds.add ((((c0.π g).continuous.tendsto a).comp ha).sub ha)
  have hfix : ∀ g, (c0.shift a).b g = 0 := by
    intro g
    have hg : g ∈ Subgroup.closure ((W : Set G) ∪ S) := by rw [hgen]; trivial
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      refine tendsto_nhds_unique (hlim y) ?_
      rcases hy with hy | hy
      · exact tendsto_const_nhds.congr fun k => ((x k).2 y hy).symm
      · refine squeeze_zero_norm (a := fun k => √(e 0) * r ^ k) (fun k => ?_) ?_
        · exact (Real.le_sqrt_of_sq_le (Finset.single_le_sum
            (f := fun t => ‖(c0.shift (x k : E)).b t‖ ^ 2) (fun _ _ => by positivity) hy)).trans
            (hxe k)
        · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (√(e 0))
    | one => exact b_one _
    | mul y z _ _ hy hz => rw [map_mul, hy, hz, _root_.map_zero, add_zero]
    | inv y _ hy =>
      have := (c0.shift a).norm_b_inv y
      rwa [hy, norm_zero, norm_eq_zero] at this
  refine ⟨v0 + a, ?_, fun g => ?_⟩
  · have h1 : √(e 0) ≤ √(S.card : ℝ) * (3 * R) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      refine (Finset.sum_le_card_nsmul S _ ((3 * R) ^ 2) fun t ht => ?_).trans_eq
        (nsmul_eq_mul _ _)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h2 : (c0.shift 0).b t = c.b t + (c.π t v0 - v0) := by simp [shift_b, hc0]
      have h3 := norm_sub_le (c.π t v0) v0
      rw [LinearIsometryEquiv.norm_map] at h3
      rw [h2]
      linarith [norm_add_le (c.b t) (c.π t v0 - v0), hR t (Or.inr ht)]
    calc ‖v0 + a‖ ≤ ‖v0‖ + ‖a‖ := norm_add_le _ _
      _ ≤ R + √(S.card : ℝ) * (3 * R) / (1 - r) :=
          add_le_add hv0 (ha0.trans (div_le_div_of_nonneg_right h1 hr2.le))
      _ = _ := by ring
  · rw [← shift_shift]; exact hfix g

end Coc

end

/-! ### From the spectral gap to property (T) -/

section

open MathlibExt.GroupTheory.OzawaPropertyTWanted.OzawaPropertyT (KazhdanPropertyT
  ozawa_propertyT_iff_sum_of_squares)
open scoped Pointwise

attribute [local instance] InnerProductSpace.complexToReal

/-- The affine isometric action of a unitary representation with a vector `v` as the origin. -/
private noncomputable def Coc.ofRep {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (v : E) : Coc G E where
  π :=
    { toFun := fun g =>
        { (ρ g).toLinearEquiv.restrictScalars ℝ with norm_map' := (ρ g).norm_map }
      map_one' := by ext x; simp
      map_mul' := fun g h => by
        ext x
        change ρ (g * h) x = ρ g (ρ h x)
        rw [_root_.map_mul]; rfl }
  b g := ρ g v - v
  map_mul g h := by
    change ρ (g * h) v - v = ρ g v - v + ρ g (ρ h v - v)
    rw [_root_.map_mul, _root_.map_sub]
    change ρ g (ρ h v) - v = _
    abel

/-- image of `W ∪ S` in `H` (generates `H` when `p` is surjective and `W ∪ S` generates `G`) -/
private noncomputable def gens {G H : Type*} [Group G] [Group H] (p : G →* H) (W : Subgroup G)
    [Finite W] (S : Finset G) : Finset H := by
  classical
  exact (Set.toFinite (W : Set G)).toFinset.image p ∪ S.image p

private lemma mem_gens {G H : Type*} [Group G] [Group H] (p : G →* H) (W : Subgroup G) [Finite W]
    (S : Finset G) (h : H) : h ∈ gens p W S ↔ ∃ g ∈ (W : Set G) ∪ S, p g = h := by
  classical
  simp only [gens, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_union,
    SetLike.mem_coe, or_and_right, exists_or]

/-- A surjective quotient `H` of `G` has property `(T)` when `W` is finite, `S` is symmetric and
`W`-conjugation-stable, `W ∪ S` generates `G`, and `W`-invariant cocycles satisfy the `S`-gap. -/
private theorem propertyT_of_gap {G H : Type} [Group G] [Group H] (p : G →* H)
    (hp : Function.Surjective p) (W : Subgroup G) [Finite W] (S : Finset G)
    (hS : ∀ t ∈ S, t⁻¹ ∈ S) (hWS : ∀ w ∈ W, ∀ t ∈ S, w * t * w⁻¹ ∈ S)
    (hgen : Subgroup.closure ((W : Set G) ∪ S) = ⊤) {l : ℝ} (hl : 0 < l)
    (hgap : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : Coc G E),
      (∀ w ∈ W, c.b w = 0) → l * ∑ t ∈ S, ‖c.b t‖ ^ 2 ≤ ‖∑ t ∈ S, c.b t‖ ^ 2) : PropertyT H := by
  classical
  have hset : (gens p W S : Set H) = p '' ((W : Set G) ∪ S) := by
    ext h; exact mem_gens p W S h
  have hsymm : (gens p W S : Set H)⁻¹ = gens p W S := by
    have h1 : ∀ h ∈ gens p W S, h⁻¹ ∈ gens p W S := by
      intro h hh
      rw [mem_gens] at hh ⊢
      obtain ⟨g, hg, rfl⟩ := hh
      exact ⟨g⁻¹, hg.imp (fun h => W.inv_mem h) (fun h => hS g h), _root_.map_inv p g⟩
    ext h
    rw [Set.mem_inv]
    exact ⟨fun h2 => by simpa using h1 _ h2, h1 h⟩
  have hclos : Subgroup.closure (gens p W S : Set H) = ⊤ := by
    rw [hset, ← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr hp
  have hFG : Group.FG H := Group.fg_iff.mpr ⟨_, hclos, Finset.finite_toSet _⟩
  have hK : KazhdanPropertyT.{0, 0} H := by
    obtain ⟨K, hK0, hK⟩ := Coc.exists_fixed_of_gap W S hS hWS hgen hl
    refine ⟨gens p W S, (K + 1)⁻¹, by positivity, ?_⟩
    rintro E _ _ _ ρ ⟨v, hv1, hv⟩
    obtain ⟨u, hu, hfix⟩ := hK E (fun c hc => hgap E c hc) (Coc.ofRep (ρ.comp p) v) (K + 1)⁻¹
      fun g hg => (hv (p g) ((mem_gens p W S _).mpr ⟨g, hg, rfl⟩)).le
    refine ⟨v + u, fun h => ?_, fun h => ?_⟩
    · have h1 : ‖v‖ = ‖u‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
      have h2 : K * (K + 1)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
      linarith
    · obtain ⟨g, rfl⟩ := hp h
      have h1 : ρ (p g) v - v + (ρ (p g) u - u) = 0 := hfix g
      rw [_root_.map_add, ← sub_eq_zero, ← h1]
      abel
  exact ⟨gens p W S, hsymm, hclos, (ozawa_propertyT_iff_sum_of_squares hFG _ hsymm hclos).mp hK⟩

end

/-! ### Words and automorphisms as numbers -/

section

namespace Cert
open FreeGroup Nielsen

/-! #### kernel-friendly primitives -/

/-- push a letter on a word -/
private noncomputable def push (s c : ℕ) : ℕ :=
  Bool.rec (Nat.add (Nat.mul s 16) c) (Nat.div s 16) (Nat.beq (Nat.mod s 16) (Nat.xor c 1))

/-- image of a letter -/
private noncomputable def img (w c : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight w (Nat.mul 4 c)) 16

/-- push the letters of a word (digits, least significant first), relabelled by the table `w` -/
private noncomputable def pushW (w fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ s => s)
    (fun _ ih x s => Bool.rec (ih (Nat.div x 16) (push s (img w (Nat.mod x 16)))) s
      (Nat.beq x 0)) fuel

/-- push the letters of a word (digits, least significant first) -/
private noncomputable def pushV (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ s => s)
    (fun _ ih x s => Bool.rec (ih (Nat.div x 16) (push s (Nat.mod x 16))) s (Nat.beq x 0)) fuel

/-- the word that a table of words attaches to the letter `c` -/
private noncomputable def slot (A c : ℕ) : ℕ := Nat.mod (Nat.shiftRight A (Nat.mul 16 c)) 65536

/-- images of the words of `D` (letters are digits `≥ 2`, `1` ends a word) -/
private noncomputable def imD (A w' : ℕ) (pw : ℕ → ℕ → ℕ) (fuel : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ) (fun _ _ l => l)
    (fun _ ih d s l =>
      Bool.rec
        (Bool.rec
          (ih (Nat.div d 16) (pw (slot A (img w' (Nat.mod d 16))) s) l)
          (ih (Nat.div d 16) 0 (s :: l))
          (Nat.beq (Nat.mod d 16) 1))
        l (Nat.beq d 0)) fuel

/-- whether `x` or `y` occurs in a list -/
private noncomputable def mem2 (x y : ℕ) (l : List ℕ) : Bool :=
  List.rec false (fun c _ ih => Bool.rec (Bool.rec ih true (Nat.beq c y)) true (Nat.beq c x)) l

/-- length of a list, by the recursor -/
private noncomputable def len (l : List ℕ) : ℕ := List.rec 0 (fun _ _ ih => Nat.succ ih) l

/-- tests that each of the first `fuel` 32-bit packed entries of `b` has at least one of its two
16-bit decoded halves in `C` -/
private noncomputable def chkB (pw : ℕ → ℕ → ℕ) (C : List ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih b => Bool.rec false (ih (Nat.shiftRight b 32))
      (mem2 (pw (Nat.mod b 65536) 0) (pw (Nat.mod (Nat.shiftRight b 16) 65536) 0) C)) fuel

/-- tests that `C` has length `m` and passes `chkB` on the first `m` packed entries of `B >> 32` -/
private noncomputable def chkC (m : ℕ) (pw : ℕ → ℕ → ℕ) (B : ℕ) (C : List ℕ) : Bool :=
  Bool.rec false (chkB pw C m (Nat.shiftRight B 32)) (Nat.beq (len C) m)

/-- witness test comparing `chkC` against the packed image `imD` using witness `w'` and flag `f`
(validity and support are checked separately) -/
private noncomputable def chk (m A B w D w' f : ℕ) : Bool :=
  Bool.rec (chkC m (pushV 4) A (imD B w' (pushW w 4) 32 D 0 []))
    (chkC m (pushW w 4) B (imD A w' (pushV 4) 32 D 0 [])) (Nat.beq f 0)

/-! #### semantics -/

variable {n : ℕ}

/-- letter with digit `c` -/
private def L (n c : ℕ) : FreeGroup (Fin n) :=
  if h : 2 ≤ c ∧ c / 2 - 1 < n then lt (⟨c / 2 - 1, h.2⟩, c % 2 == 0) else 1

private lemma xor_one_div (c : ℕ) : (c ^^^ 1) / 2 = c / 2 := by rw [Nat.xor_div_two]; simp

private lemma xor_one_mod (c : ℕ) : (c ^^^ 1) % 2 = 1 - c % 2 := by rw [Nat.xor_mod_two_eq]; omega

private lemma L_xor_one (c : ℕ) : L n (c ^^^ 1) = (L n c)⁻¹ := by
  have h1 := xor_one_div c
  have h2 := xor_one_mod c
  by_cases h : 2 ≤ c ∧ c / 2 - 1 < n
  · have h' : 2 ≤ c ^^^ 1 ∧ (c ^^^ 1) / 2 - 1 < n := ⟨by omega, by rw [h1]; exact h.2⟩
    rw [L, L, dite_eq_left h, dite_eq_left h', ← lt_opp]
    congr 1
    refine Prod.ext (Fin.ext (by simp [h1, opp])) ?_
    simp only [opp, h2]
    rcases Nat.mod_two_eq_zero_or_one c with h3 | h3 <;> simp [h3]
  · have h' : ¬ (2 ≤ c ^^^ 1 ∧ (c ^^^ 1) / 2 - 1 < n) := by
      rw [h1]; intro h3; exact h ⟨by omega, h3.2⟩
    rw [L, L, dite_eq_right h, dite_eq_right h', inv_one]

/-- value of a code -/
private def ev (n : ℕ) (s : ℕ) : FreeGroup (Fin n) :=
  if _h : s = 0 then 1 else ev n (s / 16) * L n (s % 16)
termination_by s
decreasing_by omega

private lemma ev_zero : ev n 0 = 1 := by rw [ev]; simp

private lemma L_zero : L n 0 = 1 := by simp [L]

private lemma ev_step (s : ℕ) : ev n s = ev n (s / 16) * L n (s % 16) := by
  by_cases h : s = 0
  · subst h; simp [ev_zero, L_zero]
  · conv_lhs => rw [ev, dite_eq_right h]

private lemma beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
private lemma beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := Nat.ne_of_beq_eq_false h

private lemma ev_push (s c : ℕ) (hc : c < 16) : ev n (push s c) = ev n s * L n c := by
  unfold push
  cases h : Nat.beq (Nat.mod s 16) (Nat.xor c 1) with
  | true =>
    have h1 : s % 16 = c ^^^ 1 := beq_true h
    change ev n (s / 16) = _
    rw [ev_step s, h1, L_xor_one, inv_mul_cancel_right]
  | false =>
    change ev n (s * 16 + c) = _
    rw [ev_step (s * 16 + c)]
    congr 2 <;> omega

/-- value of a little-endian word -/
private def wv (n : ℕ) : ℕ → ℕ → FreeGroup (Fin n)
  | 0, _ => 1
  | k + 1, x => if x = 0 then 1 else L n (x % 16) * wv n k (x / 16)

private lemma img_lt (w c : ℕ) : img w c < 16 := Nat.mod_lt _ (by norm_num)

/-- `φ` acts on letters by the code `w` -/
private def RepW (φ : MulAut (FreeGroup (Fin n))) (w : ℕ) : Prop :=
  ∀ c < 16, φ (L n c) = L n (img w c)

/-- `φ` acts on letters by the table `A` -/
private def RepA (φ : MulAut (FreeGroup (Fin n))) (A : ℕ) : Prop :=
  ∀ c < 16, φ (L n c) = wv n 4 (slot A c)

private lemma ev_pushW {φ : MulAut (FreeGroup (Fin n))} {w : ℕ} (h : RepW φ w) :
    ∀ (k x s : ℕ), ev n (pushW w k x s) = ev n s * φ (wv n k x) := by
  intro k
  induction k with
  | zero => intro x s; simp [pushW, wv]
  | succ k ih =>
    intro x s
    change ev n (Bool.rec (pushW w k (Nat.div x 16) (push s (img w (Nat.mod x 16)))) s
      (Nat.beq x 0)) = _
    cases h0 : Nat.beq x 0 with
    | true => rw [wv, ite_eq_left (beq_true h0)]; simp
    | false =>
      rw [wv, ite_eq_right (beq_false h0)]
      change ev n (pushW w k (x / 16) (push s (img w (x % 16)))) = _
      rw [ih, ev_push _ _ (img_lt _ _), _root_.map_mul, h _ (Nat.mod_lt _ (by norm_num)), mul_assoc]

private lemma ev_pushV : ∀ (k x s : ℕ), ev n (pushV k x s) = ev n s * wv n k x := by
  intro k
  induction k with
  | zero => intro x s; simp [pushV, wv]
  | succ k ih =>
    intro x s
    change ev n (Bool.rec (pushV k (Nat.div x 16) (push s (Nat.mod x 16))) s
      (Nat.beq x 0)) = _
    cases h0 : Nat.beq x 0 with
    | true => rw [wv, ite_eq_left (beq_true h0)]; simp
    | false =>
      rw [wv, ite_eq_right (beq_false h0)]
      change ev n (pushV k (x / 16) (push s (x % 16))) = _
      rw [ih, ev_push _ _ (Nat.mod_lt _ (by norm_num)), mul_assoc]

/-- the list of group elements coded by `D` -/
private def dl (n : ℕ) :
    ℕ → ℕ → FreeGroup (Fin n) → List (FreeGroup (Fin n)) → List (FreeGroup (Fin n))
  | 0, _, _, l => l
  | k + 1, d, g, l =>
    if d = 0 then l else
      if d % 16 = 1 then dl n k (d / 16) 1 (g :: l) else dl n k (d / 16) (g * L n (d % 16)) l

private lemma ev_imD {A w' : ℕ} {pw : ℕ → ℕ → ℕ} {Ψ : MulAut (FreeGroup (Fin n))}
    (h : ∀ d < 16, ∀ s, ev n (pw (slot A (img w' d)) s) = ev n s * Ψ (L n d)) :
    ∀ (k d s : ℕ) (l : List ℕ) (g : FreeGroup (Fin n)) (l' : List (FreeGroup (Fin n))),
      ev n s = Ψ g → l.map (ev n) = l'.map Ψ →
      (imD A w' pw k d s l).map (ev n) = (dl n k d g l').map Ψ := by
  intro k
  induction k with
  | zero => intro d s l g l' _ h2; simpa [imD, dl] using h2
  | succ k ih =>
    intro d s l g l' h1 h2
    change (Bool.rec (Bool.rec
      (imD A w' pw k (Nat.div d 16) (pw (slot A (img w' (Nat.mod d 16))) s) l)
      (imD A w' pw k (Nat.div d 16) 0 (s :: l)) (Nat.beq (Nat.mod d 16) 1)) l (Nat.beq d 0) :
        List ℕ).map (ev n) = _
    cases h0 : Nat.beq d 0 with
    | true => rw [dl, ite_eq_left (beq_true h0)]; exact h2
    | false =>
      rw [dl, ite_eq_right (beq_false h0)]
      cases h3 : Nat.beq (Nat.mod d 16) 1 with
      | true =>
        have h3' : d % 16 = 1 := beq_true h3
        rw [ite_eq_left h3']
        exact ih _ _ _ _ _ (by rw [ev_zero, _root_.map_one]) (by simp [h1, h2])
      | false =>
        have h3' : d % 16 ≠ 1 := beq_false h3
        rw [ite_eq_right h3']
        refine ih _ _ _ _ _ ?_ h2
        rw [_root_.map_mul, ← h1]
        exact h _ (Nat.mod_lt _ (by norm_num)) s

private lemma mem2_iff {x y : ℕ} {l : List ℕ} (h : mem2 x y l = true) : x ∈ l ∨ y ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [mem2])
  | cons c l ih =>
    change (Bool.rec (Bool.rec (mem2 x y l) true (Nat.beq c y)) true (Nat.beq c x) : Bool) =
      true at h
    cases h1 : Nat.beq c x with
    | true => left; rw [beq_true h1]; exact List.mem_cons_self
    | false =>
      rw [h1] at h
      cases h2 : Nat.beq c y with
      | true => right; rw [beq_true h2]; exact List.mem_cons_self
      | false =>
        rw [h2] at h
        rcases ih h with h3 | h3
        · exact Or.inl (List.mem_cons_of_mem _ h3)
        · exact Or.inr (List.mem_cons_of_mem _ h3)

private lemma len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => change Nat.succ (len l) = _; rw [ih]; rfl

private lemma chkB_spec {pw : ℕ → ℕ → ℕ} {C : List ℕ} : ∀ (k b : ℕ), chkB pw C k b = true → ∀ i < k,
    pw ((b >>> (32 * i)) % 65536) 0 ∈ C ∨ pw ((b >>> (32 * i + 16)) % 65536) 0 ∈ C := by
  intro k
  induction k with
  | zero => intro b _ i hi; omega
  | succ k ih =>
    intro b h i hi
    change (Bool.rec false (chkB pw C k (Nat.shiftRight b 32))
      (mem2 (pw (Nat.mod b 65536) 0) (pw (Nat.mod (Nat.shiftRight b 16) 65536) 0) C) : Bool) =
        true at h
    cases h1 : mem2 (pw (Nat.mod b 65536) 0) (pw (Nat.mod (Nat.shiftRight b 16) 65536) 0) C with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      cases i with
      | zero => exact mem2_iff h1
      | succ i =>
        have := ih _ h i (by omega)
        have e : ∀ j, (Nat.shiftRight b 32) >>> j = b >>> (32 + j) :=
          fun j => (Nat.shiftRight_add b 32 j).symm
        rw [e, e] at this
        have e1 : 32 * (i + 1) = 32 + 32 * i := by ring
        rw [e1, add_assoc]; exact this

/-- each of the first `m` generators maps under `ψ` to some entry of `l` or its inverse, while
generators of index `≥ m` are fixed -/
private def Good (m : ℕ) (ψ : MulAut (FreeGroup (Fin n))) (l : List (FreeGroup (Fin n))) : Prop :=
  (∀ i : Fin n, i.val < m → ∃ g ∈ l, ψ (of i) = g ∨ ψ (of i) = g⁻¹) ∧
    ∀ i : Fin n, m ≤ i.val → ψ (of i) = of i

private lemma L_gen (i : Fin n) : L n (2 * i.val + 2) = of i := by
  have h : 2 ≤ 2 * i.val + 2 ∧ (2 * i.val + 2) / 2 - 1 < n := ⟨by omega, by omega⟩
  rw [L, dite_eq_left h, lt]
  have h1 : (⟨(2 * i.val + 2) / 2 - 1, h.2⟩ : Fin n) = i := Fin.ext (by simp)
  have h2 : ((2 * i.val + 2) % 2 == 0) = true := by simp
  rw [h1, h2]; rfl

private lemma L_gen' (i : Fin n) : L n (2 * i.val + 3) = (of i)⁻¹ := by
  rw [← L_gen, ← L_xor_one]
  congr 1
  have : (2 * i.val + 2) ^^^ 1 = 2 * i.val + 2 + 1 := by
    have h1 := xor_one_div (2 * i.val + 2)
    have h2 := xor_one_mod (2 * i.val + 2)
    omega
  rw [this]

private lemma W_apply {φ : MulAut (FreeGroup (Fin n))} (h : φ ∈ W n) (a : Fin n × Bool) :
    ∃ b, φ (lt a) = lt b := by
  obtain ⟨i, c⟩ := a
  obtain ⟨b, hb⟩ := h i
  cases c
  · refine ⟨opp b, ?_⟩
    change φ (of i)⁻¹ = _
    rw [_root_.map_inv, hb, lt_opp]
  · exact ⟨b, hb⟩

private lemma of_eq_or {i j : Fin n} (h : of i = of j ∨ of i = (of j)⁻¹) : i = j := by
  rcases h with h | h
  · exact of_injective h
  · have := congrArg toWord h
    rw [toWord_inv, toWord_of, toWord_of] at this
    simp [invRev] at this

private lemma good_unique {m : ℕ} {ψ ψ' : MulAut (FreeGroup (Fin n))} {l : List (FreeGroup (Fin n))}
    (h : Good m ψ l) (h' : Good m ψ' l) (hl : l.length = m) (hm : m ≤ n) : ψ⁻¹ * ψ' ∈ W n := by
  classical
  have h1 : ∀ i : Fin m, ∃ g ∈ l, ψ (of (Fin.castLE hm i)) = g ∨ ψ (of (Fin.castLE hm i)) = g⁻¹ :=
    fun i => h.1 _ i.2
  choose f hf1 hf2 using h1
  have hinj : Function.Injective f := by
    intro i j hij
    have h3 : of (Fin.castLE hm i) = of (Fin.castLE hm j) ∨
        of (Fin.castLE hm i) = (of (Fin.castLE hm j))⁻¹ := by
      have e : ∀ x y : FreeGroup (Fin n), ψ x = ψ y → x = y := fun x y h => ψ.injective h
      rcases hf2 i with h4 | h4 <;> rcases hf2 j with h5 | h5
      · left; apply e; rw [h4, h5, hij]
      · right; apply e; rw [_root_.map_inv, h4, h5, hij, inv_inv]
      · right; apply e; rw [_root_.map_inv, h4, h5, hij]
      · left; apply e; rw [h4, h5, hij]
    exact Fin.castLE_injective hm (of_eq_or h3)
  have hsurj : ∀ g ∈ l, ∃ i, f i = g := by
    intro g hg
    have h3 : (Finset.univ.image f) = l.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_toFinset.mpr (hf1 i)
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        exact (List.toFinset_card_le l).trans hl.le
    have h4 : g ∈ Finset.univ.image f := by rw [h3]; exact List.mem_toFinset.mpr hg
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h4
    exact ⟨i, hi⟩
  intro i
  by_cases hi : i.val < m
  · obtain ⟨g, hg, h3⟩ := h'.1 i hi
    obtain ⟨j, rfl⟩ := hsurj g hg
    have key : ψ' (of i) = ψ (of (Fin.castLE hm j)) ∨ ψ' (of i) = ψ (of (Fin.castLE hm j))⁻¹ := by
      rw [_root_.map_inv]
      rcases hf2 j with h4 | h4 <;> rcases h3 with h5 | h5 <;> rw [h4, h5] <;> simp
    rcases key with h4 | h4
    · exact ⟨(Fin.castLE hm j, true), by
        rw [MulAut.mul_apply, h4, MulAut.inv_apply_self]; rfl⟩
    · exact ⟨(Fin.castLE hm j, false), by
        rw [MulAut.mul_apply, h4, MulAut.inv_apply_self]; rfl⟩
  · refine ⟨(i, true), ?_⟩
    rw [MulAut.mul_apply, h'.2 i (not_lt.mp hi), ← h.2 i (not_lt.mp hi), MulAut.inv_apply_self]
    rfl

private lemma chkC_good {m : ℕ} (hm : m ≤ 7) {pw : ℕ → ℕ → ℕ} {B : ℕ} {C : List ℕ}
    {Φ ρ Ψ : MulAut (FreeGroup (Fin n))} {l : List (FreeGroup (Fin n))}
    (hC : C.map (ev n) = l.map Ψ) (hB : RepA ρ B) (hpw : ∀ x, ev n (pw x 0) = Φ (wv n 4 x))
    (hfix : ∀ i : Fin n, m ≤ i.val → Φ (ρ (of i)) = Ψ (of i)) (h : chkC m pw B C = true) :
    Good m (Ψ⁻¹ * (Φ * ρ)) l ∧ l.length = m := by
  change (Bool.rec false (chkB pw C m (Nat.shiftRight B 32)) (Nat.beq (len C) m) : Bool) = true at h
  cases h0 : Nat.beq (len C) m with
  | false => rw [h0] at h; exact absurd h (by simp)
  | true =>
    rw [h0] at h
    have hlen : l.length = m := by
      have := congrArg List.length hC
      rw [List.length_map, List.length_map, ← len_eq, beq_true h0] at this
      exact this.symm
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, hlen⟩
    · have h1 := chkB_spec m _ h i.val hi
      have e : ∀ j, (Nat.shiftRight B 32) >>> j = B >>> (32 + j) :=
        fun j => (Nat.shiftRight_add B 32 j).symm
      rw [e, e] at h1
      have s1 : (B >>> (32 + 32 * i.val)) % 65536 = slot B (2 * i.val + 2) := by
        change _ = (B >>> (16 * (2 * i.val + 2))) % 65536
        congr 2; ring
      have s2 : (B >>> (32 + (32 * i.val + 16))) % 65536 = slot B (2 * i.val + 3) := by
        change _ = (B >>> (16 * (2 * i.val + 3))) % 65536
        congr 2; ring
      rw [s1, s2] at h1
      have mem : ∀ x ∈ C, ∃ g ∈ l, ev n x = Ψ g := by
        intro x hx
        have : ev n x ∈ l.map Ψ := by rw [← hC]; exact List.mem_map_of_mem hx
        obtain ⟨g, hg, h3⟩ := List.mem_map.mp this
        exact ⟨g, hg, h3.symm⟩
      have val : ∀ c < 16, ev n (pw (slot B c) 0) = Φ (ρ (L n c)) := fun c hc => by
        rw [hpw, hB c hc]
      rcases h1 with h1 | h1
      · obtain ⟨g, hg, h3⟩ := mem _ h1
        refine ⟨g, hg, Or.inl ?_⟩
        rw [val _ (by omega), L_gen] at h3
        rw [MulAut.mul_apply, MulAut.mul_apply, h3, MulAut.inv_apply_self]
      · obtain ⟨g, hg, h3⟩ := mem _ h1
        refine ⟨g, hg, Or.inr ?_⟩
        rw [val _ (by omega), L_gen', _root_.map_inv, _root_.map_inv, inv_eq_iff_eq_inv] at h3
        rw [MulAut.mul_apply, MulAut.mul_apply, h3, ← _root_.map_inv, MulAut.inv_apply_self]
    · rw [MulAut.mul_apply, MulAut.mul_apply, hfix i hi, MulAut.inv_apply_self]

/-- decoded class -/
private def cls (n D : ℕ) : List (FreeGroup (Fin n)) := dl n 32 D 1 []

/-- `φ` moves only the first `m` generators -/
private def Fix (m : ℕ) (φ : MulAut (FreeGroup (Fin n))) : Prop :=
  ∀ i : Fin n, m ≤ i.val → φ (of i) = of i

/-- soundness of the class check -/
private lemma chk_sound {m : ℕ} (hm : m ≤ 7) {A B w D w' f : ℕ}
    {r r' φ ω : MulAut (FreeGroup (Fin n))}
    (hr : RepA r A) (hr' : RepA r' B) (hφ : RepW φ w) (hω : RepW ω w') (fr : Fix m r)
    (fr' : Fix m r') (fφ : Fix m φ) (fω : Fix m ω) (h : chk m A B w D w' f = true) :
    (Good m ((r * ω)⁻¹ * (φ * r')) (cls n D) ∨ Good m ((φ * r' * ω)⁻¹ * r) (cls n D)) ∧
      (cls n D).length = m := by
  change (Bool.rec (chkC m (pushV 4) A (imD B w' (pushW w 4) 32 D 0 []))
    (chkC m (pushW w 4) B (imD A w' (pushV 4) 32 D 0 [])) (Nat.beq f 0) : Bool) = true at h
  cases h0 : Nat.beq f 0 with
  | true =>
    rw [h0] at h
    have h1 : (imD A w' (pushV 4) 32 D 0 []).map (ev n) = (cls n D).map (r * ω) := by
      refine ev_imD (Ψ := r * ω) (fun d hd s => ?_) 32 D 0 [] 1 [] ?_ rfl
      · rw [ev_pushV, MulAut.mul_apply, hω d hd, hr _ (img_lt _ _)]
      · rw [ev_zero, _root_.map_one]
    have h2 := chkC_good (Φ := φ) (ρ := r') hm h1 hr'
      (fun x => by rw [ev_pushW hφ, ev_zero, one_mul])
      (fun i hi => by rw [fr' i hi, fφ i hi, MulAut.mul_apply, fω i hi, fr i hi]) h
    exact ⟨Or.inl h2.1, h2.2⟩
  | false =>
    rw [h0] at h
    have h1 : (imD B w' (pushW w 4) 32 D 0 []).map (ev n) = (cls n D).map (φ * r' * ω) := by
      refine ev_imD (Ψ := φ * r' * ω) (fun d hd s => ?_) 32 D 0 [] 1 [] ?_ rfl
      · rw [ev_pushW hφ, MulAut.mul_apply, hω d hd, MulAut.mul_apply, hr' _ (img_lt _ _)]
      · rw [ev_zero, _root_.map_one]
    have h2 := chkC_good (Φ := 1) (ρ := r) hm h1 hr
      (fun x => by rw [ev_pushV, ev_zero, one_mul]; rfl)
      (fun i hi => by
        rw [fr i hi, MulAut.one_apply, MulAut.mul_apply, fω i hi, MulAut.mul_apply, fr' i hi,
          fφ i hi]) h
    exact ⟨Or.inr (by simpa using h2.1), h2.2⟩

/-! #### existence of automorphisms with given codes -/

/-- validity of a letter table `w` with inverse `v` -/
private noncomputable def validW (m w v : ℕ) : Bool :=
  (List.range 16).all fun c =>
    img v (img w c) == c && img w (img v c) == c && img w (c ^^^ 1) == (img w c ^^^ 1) &&
      (if c < 2 ∨ 2 * m + 2 ≤ c then img w c == c else decide (2 ≤ img w c ∧ img w c < 2 * m + 2))

/-- endomorphism sending generators of index `< m` via the positive-letter entries of `w` and
fixing generators of index `≥ m` -/
private noncomputable def homW (n m w : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i => if i.val < m then L n (img w (2 * i.val + 2)) else of i

private lemma L_lt {c : ℕ} (h : 2 ≤ c) (h' : c / 2 - 1 < n) :
    L n c = if c % 2 = 0 then of ⟨c / 2 - 1, h'⟩ else (of ⟨c / 2 - 1, h'⟩)⁻¹ := by
  rw [L, dite_eq_left ⟨h, h'⟩, lt]
  rcases Nat.mod_two_eq_zero_or_one c with h3 | h3
  · have : (c % 2 == 0) = true := by simp [h3]
    rw [this, ite_eq_left h3]; rfl
  · have : (c % 2 == 0) = false := by simp [h3]
    rw [this, ite_eq_right (by omega)]; rfl

private lemma L_ge {c : ℕ} (h : ¬ (2 ≤ c ∧ c / 2 - 1 < n)) : L n c = 1 := by rw [L, dite_eq_right h]

private lemma validW_iff {m w v : ℕ} (h : validW m w v = true) (c : ℕ) (hc : c < 16) :
    img v (img w c) = c ∧ img w (img v c) = c ∧ img w (c ^^^ 1) = img w c ^^^ 1 ∧
      (c < 2 ∨ 2 * m + 2 ≤ c → img w c = c) ∧
      (2 ≤ c → c < 2 * m + 2 → 2 ≤ img w c ∧ img w c < 2 * m + 2) := by
  have := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨h1, h2, h3, fun h5 => ?_, fun h5 h6 => ?_⟩
  · rw [ite_eq_left h5] at h4; exact beq_iff_eq.mp h4
  · rw [ite_eq_right (by omega)] at h4; exact of_decide_eq_true h4

private lemma homW_L {m w v : ℕ} (hn : m ≤ n) (h : validW m w v = true) (c : ℕ) (hc : c < 16) :
    homW n m w (L n c) = L n (img w c) := by
  obtain ⟨-, -, h3, h4, h5⟩ := validW_iff h c hc
  by_cases h6 : 2 ≤ c ∧ c / 2 - 1 < n
  · have hgen : homW n m w (of ⟨c / 2 - 1, h6.2⟩) =
        if c / 2 - 1 < m then L n (img w (2 * (c / 2 - 1) + 2)) else of ⟨c / 2 - 1, h6.2⟩ := by
      simp [homW]
    rw [L_lt h6.1 h6.2]
    rcases Nat.mod_two_eq_zero_or_one c with h7 | h7
    · rw [ite_eq_left h7, hgen]
      have e : 2 * (c / 2 - 1) + 2 = c := by omega
      rw [e]
      split_ifs with h8
      · rfl
      · rw [h4 (by omega), L_lt h6.1 h6.2, ite_eq_left h7]
    · rw [ite_eq_right (by omega), _root_.map_inv, hgen]
      have e : 2 * (c / 2 - 1) + 2 = c ^^^ 1 := by
        have h1 := xor_one_div c
        have h2 := xor_one_mod c
        omega
      rw [e]
      split_ifs with h8
      · rw [h3, L_xor_one, inv_inv]
      · rw [h4 (by omega), L_lt h6.1 h6.2, ite_eq_right (by omega)]
  · rw [L_ge h6, _root_.map_one]
    rcases lt_or_ge c 2 with h7 | h7
    · rw [h4 (Or.inl h7), L_ge h6]
    · rcases lt_or_ge c (2 * m + 2) with h8 | h8
      · exact absurd ⟨h7, by omega⟩ h6
      · rw [h4 (Or.inr h8), L_ge h6]

private lemma validW_symm {m w v : ℕ} (h : validW m w v = true) : validW m v w = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  have hc' : c < 16 := List.mem_range.mp hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := validW_iff h c hc'
  have hv := img_lt v c
  have h6 : img v (c ^^^ 1) = img v c ^^^ 1 := by
    obtain ⟨-, -, g3, -, -⟩ := validW_iff h _ hv
    have : img v c ^^^ 1 < 16 := Nat.xor_lt_two_pow (n := 4) hv (by norm_num)
    obtain ⟨g1, -, -, -, -⟩ := validW_iff h _ this
    rw [← g1, g3, h2]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨h2, h1⟩, h6⟩, ?_⟩
  split_ifs with h7
  · rw [beq_iff_eq]; have := h4 h7; rw [this] at h1; exact h1
  · rw [decide_eq_true_eq]
    obtain ⟨-, -, -, g4, -⟩ := validW_iff h _ hv
    rw [h2] at g4
    by_contra hcon
    have := g4 (by omega)
    omega

private lemma exists_repW {m w v : ℕ} (hm : m ≤ 7) (hn : m ≤ n) (h : validW m w v = true) :
    ∃ φ ∈ W n, RepW φ w ∧ RepW φ⁻¹ v ∧ Fix m φ := by
  have h' := validW_symm h
  have key : ∀ {w v : ℕ}, validW m w v = true →
      (homW n m v).comp (homW n m w) = MonoidHom.id _ := by
    intro w v h
    ext i
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    have e : homW n m w (of i) = if i.val < m then L n (img w (2 * i.val + 2)) else of i := by
      simp [homW]
    rw [e]
    split_ifs with hi
    · obtain ⟨h1, -⟩ := validW_iff h (2 * i.val + 2) (by omega)
      rw [homW_L hn (validW_symm h) _ (img_lt _ _), h1, L_gen]
    · simp [homW, hi]
  let φ : MulAut (FreeGroup (Fin n)) := MonoidHom.toMulEquiv (homW n m w) (homW n m v)
    (key h) (key h')
  have hφ : RepW φ w := fun c hc => homW_L hn h c hc
  have hφ' : RepW φ⁻¹ v := fun c hc => homW_L hn h' c hc
  refine ⟨φ, fun i => ?_, hφ, hφ', fun i hi => ?_⟩
  · change ∃ a, homW n m w (of i) = lt a
    have e : homW n m w (of i) = if i.val < m then L n (img w (2 * i.val + 2)) else of i := by
      simp [homW]
    rw [e]
    split_ifs with hi
    · obtain ⟨-, -, -, -, h5⟩ := validW_iff h (2 * i.val + 2) (by omega)
      have h6 := h5 (by omega) (by omega)
      exact ⟨_, by rw [L, dite_eq_left ⟨h6.1, by omega⟩]⟩
    · exact ⟨(i, true), rfl⟩
  · change homW n m w (of i) = _
    simp [homW, not_lt.mpr hi]

/-! #### sign changes -/

/-- the homomorphism inverting the generator of index `t` -/
private def flipHom (n t : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i => if i.val = t then (of i)⁻¹ else of i

private lemma flipHom_of (t : ℕ) (i : Fin n) :
    flipHom n t (of i) = if i.val = t then (of i)⁻¹ else of i := by simp [flipHom]

private lemma flipHom_comp (t : ℕ) : (flipHom n t).comp (flipHom n t) = MonoidHom.id _ := by
  ext i
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, flipHom_of]
  split_ifs with h
  · rw [_root_.map_inv, flipHom_of, ite_eq_left h, inv_inv]
  · rw [flipHom_of, ite_eq_right h]

/-- the automorphism inverting the generator of index `t` -/
private def flp (n t : ℕ) : MulAut (FreeGroup (Fin n)) :=
  MonoidHom.toMulEquiv (flipHom n t) (flipHom n t) (flipHom_comp t) (flipHom_comp t)

private lemma flp_of (t : ℕ) (i : Fin n) : flp n t (of i) = if i.val = t then (of i)⁻¹ else of i :=
  flipHom_of t i

private lemma mulAut_ext {φ ψ : MulAut (FreeGroup (Fin n))} (h : ∀ i, φ (of i) = ψ (of i)) :
    φ = ψ := by
  apply MulEquiv.toMonoidHom_injective
  ext i
  exact h i

private lemma flp_mem (t : ℕ) : flp n t ∈ W n := fun i => by
  rw [flp_of]
  split_ifs with h
  · exact ⟨(i, false), rfl⟩
  · exact ⟨(i, true), rfl⟩

private lemma flp_sq (t : ℕ) : flp n t * flp n t = 1 := mulAut_ext fun i => by
  rw [MulAut.mul_apply, MulAut.one_apply]
  exact DFunLike.congr_fun (flipHom_comp t) (of i)

private lemma flp_inv (t : ℕ) : (flp n t)⁻¹ = flp n t := inv_eq_of_mul_eq_one_right (flp_sq t)

private lemma lt_cases (a : Fin n × Bool) : lt a = of a.1 ∨ lt a = (of a.1)⁻¹ := by
  obtain ⟨i, c⟩ := a
  cases c
  · right; rfl
  · left; rfl

/-- index of the image of a generator -/
private lemma flp_mul {φ : MulAut (FreeGroup (Fin n))} (hφ : φ ∈ W n) {t : ℕ} {j u : Fin n}
    (hu : u.val = t) (h : φ (of j) = of u ∨ φ (of j) = (of u)⁻¹) :
    flp n t * φ = φ * flp n j.val := by
  refine mulAut_ext fun i => ?_
  rw [MulAut.mul_apply, MulAut.mul_apply, flp_of]
  have h0 : flp n t (of u) = (of u)⁻¹ := by rw [flp_of, ite_eq_left hu]
  split_ifs with hij
  · have : i = j := Fin.ext hij
    subst this
    rcases h with h | h
    · rw [_root_.map_inv, h, h0]
    · rw [_root_.map_inv, h, _root_.map_inv, h0]
  · obtain ⟨a, ha⟩ := hφ i
    have hne : a.1.val ≠ t := by
      intro hat
      have h1 : a.1 = u := Fin.ext (hat.trans hu.symm)
      apply hij
      have h2 : φ (of i) = φ (of j) ∨ φ (of i) = φ (of j)⁻¹ := by
        rw [_root_.map_inv]
        rcases lt_cases a with h3 | h3 <;> rw [h3, h1] at ha <;> rcases h with h | h <;>
          rw [ha, h] <;> simp
      exact congrArg Fin.val (of_eq_or (h2.imp (fun h => φ.injective h) (fun h => φ.injective h)))
    have h4 : flp n t (of a.1) = of a.1 := by rw [flp_of, ite_eq_right hne]
    rcases lt_cases a with h3 | h3 <;> rw [ha, h3]
    · exact h4
    · rw [_root_.map_inv, h4]

private lemma flp_comm (s t : ℕ) : flp n s * flp n t = flp n t * flp n s := mulAut_ext fun i => by
  have e : ∀ s t : ℕ, flp n s (if i.val = t then (of i)⁻¹ else of i) =
      if i.val = t then (if i.val = s then (of i)⁻¹ else of i)⁻¹
        else (if i.val = s then (of i)⁻¹ else of i) := by
    intro s t
    rw [← flp_of s i, ← _root_.map_inv]
    split_ifs <;> rfl
  rw [MulAut.mul_apply, MulAut.mul_apply, flp_of t, flp_of s, e, e]
  split_ifs <;> rfl

private lemma flp_L (t c : ℕ) (hc : 2 ≤ c) :
    flp n t (L n c) = if c / 2 = t + 1 then L n (c ^^^ 1) else L n c := by
  by_cases h : c / 2 - 1 < n
  · have e : flp n t (L n c) = if c / 2 - 1 = t then (L n c)⁻¹ else L n c := by
      rw [L_lt hc h]
      split_ifs <;> simp_all [flp_of]
    rw [e, L_xor_one]
    congr 1
    exact propext (by omega)
  · rw [L_xor_one, L_ge (by omega)]; simp

/-- letter table of the sign change at position `j` (to be combined by `xor`) -/
private noncomputable def sg (j : ℕ) : ℕ := Nat.shiftLeft 17 (Nat.add (Nat.mul 8 j) 8)

private lemma img_xor (w e c : ℕ) : img (w ^^^ e) c = img w c ^^^ img e c := by
  change ((w ^^^ e) >>> (4 * c)) % 16 = (w >>> (4 * c)) % 16 ^^^ (e >>> (4 * c)) % 16
  rw [Nat.shiftRight_xor_distrib]
  exact Nat.xor_mod_two_pow (n := 4)

private lemma img_sg : ∀ j < 7, ∀ c < 16, img (sg j) c = if c / 2 = j + 1 then 1 else 0 := by
  decide +kernel

private lemma repW_flp {φ : MulAut (FreeGroup (Fin n))} {w j : ℕ} (h : RepW φ w) (hj : j < 7)
    (h0 : img w 0 = 0) (h1 : img w 1 = 1) : RepW (φ * flp n j) (w ^^^ sg j) := by
  intro c hc
  rw [img_xor, img_sg j hj c hc, MulAut.mul_apply]
  rcases lt_or_ge c 2 with h2 | h2
  · have : c / 2 ≠ j + 1 := by omega
    rw [ite_eq_right this, Nat.xor_zero, L_ge (by omega), _root_.map_one, _root_.map_one,
      L_ge]
    interval_cases c
    · rw [h0]; omega
    · rw [h1]; omega
  · rw [flp_L _ _ h2]
    split_ifs with h3
    · rw [L_xor_one, _root_.map_inv, h c hc, L_xor_one]
    · rw [h c hc, Nat.xor_zero]

end Cert

end

/-! ### Positivity of the blocks -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc (MulAut (FreeGroup (Fin n))) E)

/-- the sign `-1` for `true` -/
private def sgr (b : Bool) : ℝ := if b then -1 else 1

private lemma sgr_mul_self (b : Bool) : sgr b * sgr b = 1 := by cases b <;> simp [sgr]

private lemma sgr_xor (a b : Bool) : sgr (a ^^ b) = sgr a * sgr b :=
    by cases a <;> cases b <;> simp [sgr]

/-- the linear part -/
private def pl (g : MulAut (FreeGroup (Fin n))) : E →ₗ[ℝ] E := (c.π g).toLinearEquiv.toLinearMap

private lemma pl_apply (g : MulAut (FreeGroup (Fin n))) (x : E) : pl c g x = c.π g x := rfl

private lemma pl_mul (g h : MulAut (FreeGroup (Fin n))) : pl c (g * h) = pl c g * pl c h := by
  ext x; exact c.π_mul g h x

private lemma pl_one : pl c 1 = 1 := by ext x; exact c.π_one x

/-- `1 ± flip` -/
private def T (χ : ℕ → Bool) (t : ℕ) : E →ₗ[ℝ] E := 1 + sgr (χ t) • pl c (flp n t)

private lemma T_comm (χ χ' : ℕ → Bool) (s t : ℕ) : T c χ s * T c χ' t = T c χ' t * T c χ s := by
  have h : pl c (flp n s) * pl c (flp n t) = pl c (flp n t) * pl c (flp n s) := by
    rw [← pl_mul, ← pl_mul, flp_comm]
  simp only [T, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h, smul_add,
    smul_smul, mul_comm (sgr (χ' t))]
  abel

private lemma pl_flp_comm_T (χ : ℕ → Bool) (s t : ℕ) :
    pl c (flp n s) * T c χ t = T c χ t * pl c (flp n s) := by
  have h : pl c (flp n s) * pl c (flp n t) = pl c (flp n t) * pl c (flp n s) := by
    rw [← pl_mul, ← pl_mul, flp_comm]
  simp only [T, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h]

private lemma flp_T (χ : ℕ → Bool) (t : ℕ) : pl c (flp n t) * T c χ t = sgr (χ t) • T c χ t := by
  have h : pl c (flp n t) * pl c (flp n t) = 1 := by rw [← pl_mul, flp_sq, pl_one]
  simp only [T, mul_add, mul_one, mul_smul_comm, h, smul_add, smul_smul, sgr_mul_self, one_smul]
  abel

/-- product over the letters of a list -/
private def ZA (χ : ℕ → Bool) (ts : List ℕ) : E →ₗ[ℝ] E := (ts.map (T c χ)).prod

private lemma ZA_nil (χ : ℕ → Bool) : ZA c χ [] = 1 := rfl

private lemma ZA_cons (χ : ℕ → Bool) (t : ℕ) (ts : List ℕ) :
    ZA c χ (t :: ts) = T c χ t * ZA c χ ts := by simp [ZA]

private lemma T_comm_ZA (χ : ℕ → Bool) (t : ℕ) (ts : List ℕ) :
    T c χ t * ZA c χ ts = ZA c χ ts * T c χ t := by
  induction ts with
  | nil => simp [ZA_nil]
  | cons s ts ih => rw [ZA_cons, ← mul_assoc, T_comm, mul_assoc, ih, mul_assoc]

private lemma flp_comm_ZA (χ : ℕ → Bool) (t : ℕ) (ts : List ℕ) :
    pl c (flp n t) * ZA c χ ts = ZA c χ ts * pl c (flp n t) := by
  induction ts with
  | nil => simp [ZA_nil]
  | cons s ts ih => rw [ZA_cons, ← mul_assoc, pl_flp_comm_T, mul_assoc, ih, mul_assoc]

private lemma flp_ZA (χ : ℕ → Bool) {t : ℕ} {ts : List ℕ} (h : t ∈ ts) :
    pl c (flp n t) * ZA c χ ts = sgr (χ t) • ZA c χ ts := by
  induction ts with
  | nil => simp at h
  | cons s ts ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rw [ZA_cons, ← mul_assoc, flp_T, smul_mul_assoc]
    · rw [ZA_cons, ← mul_assoc, pl_flp_comm_T, mul_assoc, ih h, mul_smul_comm]

private lemma ZA_perm (χ : ℕ → Bool) {ts ts' : List ℕ} (h : ts.Perm ts') :
    ZA c χ ts = ZA c χ ts' := by
  refine List.Perm.prod_eq' (h.map _) ?_
  rw [List.pairwise_map]
  exact List.pairwise_of_forall fun s t => T_comm c χ χ s t

private lemma inner_flp (t : ℕ) (x y : E) : ⟪pl c (flp n t) x, y⟫_ℝ = ⟪x, pl c (flp n t) y⟫_ℝ := by
  rw [pl_apply, pl_apply, c.inner_π, flp_inv]

private lemma inner_T (χ : ℕ → Bool) (t : ℕ) (x y : E) : ⟪T c χ t x, y⟫_ℝ = ⟪x, T c χ t y⟫_ℝ := by
  simp only [T, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_flp]

/-- absorption of the flips -/
private lemma inner_ZA_left (χ : ℕ → Bool) : ∀ (ts : List ℕ) (x z : E),
    (∀ t ∈ ts, pl c (flp n t) z = sgr (χ t) • z) →
      ⟪ZA c χ ts x, z⟫_ℝ = 2 ^ ts.length * ⟪x, z⟫_ℝ
  | [], x, z, _ => by simp [ZA_nil]
  | t :: ts, x, z, h => by
    rw [ZA_cons, mul_apply_eq_comp, inner_T]
    have h1 : T c χ t z = (2 : ℝ) • z := by
      rw [T, LinearMap.add_apply, LinearMap.smul_apply, h t List.mem_cons_self, smul_smul,
        sgr_mul_self, one_apply_eq_self, one_smul, two_smul]
    rw [h1, real_inner_smul_right, inner_ZA_left χ ts x z fun s hs =>
      h s (List.mem_cons_of_mem _ hs),
      List.length_cons]
    ring

/-- signed sum over a list of group elements -/
private def ZP (l : List (Bool × MulAut (FreeGroup (Fin n)))) : E →ₗ[ℝ] E :=
  (l.map fun p => sgr p.1 • pl c p.2).sum

private lemma ZP_perm {l l' : List (Bool × MulAut (FreeGroup (Fin n)))} (h : l.Perm l') :
    ZP c l = ZP c l' := (h.map _).sum_eq

private lemma ZP_apply (l : List (Bool × MulAut (FreeGroup (Fin n)))) (x : E) :
    ZP c l x = (l.map fun p => sgr p.1 • c.π p.2 x).sum := by
  induction l with
  | nil => simp [ZP]
  | cons a l ih =>
    simp only [ZP, List.map_cons, List.sum_cons, LinearMap.add_apply] at ih ⊢
    rw [ih]; rfl

private lemma pl_ZP {l : List (Bool × MulAut (FreeGroup (Fin n)))} {a :
    Bool × MulAut (FreeGroup (Fin n))}
    (h : (l.map fun p => (a.1 ^^ p.1, a.2 * p.2)).Perm l) :
    pl c a.2 * ZP c l = sgr a.1 • ZP c l := by
  have h1 : pl c a.2 * ZP c l = sgr a.1 • ZP c (l.map fun p => (a.1 ^^ p.1, a.2 * p.2)) := by
    clear h
    induction l with
    | nil => simp [ZP]
    | cons b l ih =>
      simp only [ZP, List.map_cons, List.sum_cons, mul_add, smul_add] at ih ⊢
      rw [ih, sgr_xor, smul_smul, ← mul_assoc, sgr_mul_self, one_mul, mul_smul_comm, ← pl_mul]
  rw [h1, ZP_perm c h]

/-- the full operator -/
private def Z (χ : ℕ → Bool) (ts : List ℕ) (l : List (Bool × MulAut (FreeGroup (Fin n)))) :
    E →ₗ[ℝ] E :=
  ZA c χ ts * ZP c l

/-- hypotheses on a block -/
private structure BlockOK (χ : ℕ → Bool) (ts : List ℕ) (l :
    List (Bool × MulAut (FreeGroup (Fin n)))) :
    Prop where
  perm : ∀ a ∈ l, (l.map fun p => (a.1 ^^ p.1, a.2 * p.2)).Perm l
  comm : ∀ a ∈ l, pl c a.2 * ZA c χ ts = ZA c χ ts * pl c a.2

private lemma inner_Z {χ : ℕ → Bool} {ts : List ℕ} {l : List (Bool × MulAut (FreeGroup (Fin n)))}
    (h : BlockOK c χ ts l) (x y : E) :
    ⟪Z c χ ts l x, Z c χ ts l y⟫_ℝ = (2 ^ ts.length * l.length) * ⟪x, Z c χ ts l y⟫_ℝ := by
  set z := Z c χ ts l y with hz
  have h1 : ∀ t ∈ ts, pl c (flp n t) z = sgr (χ t) • z := by
    intro t ht
    rw [hz, Z, ← mul_apply_eq_comp, ← mul_assoc, flp_ZA c χ ht, smul_mul_assoc]; rfl
  have h2 : ∀ a ∈ l, c.π a.2 z = sgr a.1 • z := by
    intro a ha
    rw [← pl_apply, hz, Z, ← mul_apply_eq_comp, ← mul_assoc, h.comm a ha, mul_assoc,
      pl_ZP c (h.perm a ha), mul_smul_comm]; rfl
  rw [Z, mul_apply_eq_comp, inner_ZA_left c χ ts _ z h1, mul_assoc]
  congr 1
  rw [ZP_apply]
  have h3 : ∀ l' : List (Bool × MulAut (FreeGroup (Fin n))), (∀ a ∈ l', a ∈ l) →
      ⟪(l'.map fun p => sgr p.1 • c.π p.2 x).sum, z⟫_ℝ = l'.length * ⟪x, z⟫_ℝ := by
    intro l' hl'
    induction l' with
    | nil => simp
    | cons a l' ih =>
      rw [List.map_cons, List.sum_cons, inner_add_left,
        ih fun b hb => hl' b (List.mem_cons_of_mem _ hb), real_inner_smul_left]
      have h4 := h2 a (hl' a List.mem_cons_self)
      have h5 : ⟪c.π a.2 x, z⟫_ℝ = sgr a.1 * ⟪x, z⟫_ℝ := by
        have h6 : z = sgr a.1 • c.π a.2 z := by rw [h4, smul_smul, sgr_mul_self, one_smul]
        conv_lhs => rw [h6]
        rw [real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
      rw [h5, ← mul_assoc, sgr_mul_self, List.length_cons]
      push_cast; ring
  exact h3 l fun a ha => ha

private lemma Z_nonneg {χ : ℕ → Bool} {ts : List ℕ} {l : List (Bool × MulAut (FreeGroup (Fin n)))}
    (h : BlockOK c χ ts l) (hl : l ≠ []) (x : E) : 0 ≤ ⟪x, Z c χ ts l x⟫_ℝ := by
  have h1 := inner_Z c h x x
  have h2 : (0 : ℝ) < 2 ^ ts.length * l.length := by
    have : 0 < l.length := List.length_pos_iff.mpr hl
    positivity
  have h3 : 0 ≤ ⟪Z c χ ts l x, Z c χ ts l x⟫_ℝ := real_inner_self_nonneg
  rw [h1] at h3
  exact nonneg_of_mul_nonneg_right h3 h2

private lemma Z_symm {χ : ℕ → Bool} {ts : List ℕ} {l : List (Bool × MulAut (FreeGroup (Fin n)))}
    (h : BlockOK c χ ts l) (hl : l ≠ []) (x y : E) :
    ⟪x, Z c χ ts l y⟫_ℝ = ⟪y, Z c χ ts l x⟫_ℝ := by
  have h2 : (0 : ℝ) < 2 ^ ts.length * l.length := by
    have : 0 < l.length := List.length_pos_iff.mpr hl
    positivity
  have h1 := inner_Z c h x y
  have h3 := inner_Z c h y x
  rw [real_inner_comm, h3] at h1
  exact (mul_left_cancel₀ h2.ne' h1).symm

end Cert

end

/-! ### Packed linear forms and the sum over sign changes -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

/-! #### packed linear forms -/

/-- a number packing the terms `(coefficient, position)` -/
private def enc (β : ℕ) (l : List (ℕ × ℕ)) : ℕ := (l.map fun p => p.1 * 2 ^ (β * p.2)).sum

/-- the value of the linear form -/
private def val (y : ℕ → ℝ) (l : List (ℕ × ℕ)) : ℝ := (l.map fun p => (p.1 : ℝ) * y p.2).sum

/-- coefficient of a position -/
private def coef (l : List (ℕ × ℕ)) (d : ℕ) : ℕ := (l.map fun p => if p.2 = d then p.1 else 0).sum

/-- total weight of the positions below `D` -/
private def wt (D : ℕ) (l : List (ℕ × ℕ)) : ℕ := (l.map fun p => if p.2 < D then p.1 else 0).sum

private lemma enc_append (β : ℕ) (l l' : List (ℕ × ℕ)) : enc β (l ++ l') = enc β l + enc β l' := by
  simp [enc]

private lemma val_append (y : ℕ → ℝ) (l l' : List (ℕ × ℕ)) :
    val y (l ++ l') = val y l + val y l' := by
  simp [val]

private lemma coef_append (l l' : List (ℕ × ℕ)) (d : ℕ) :
    coef (l ++ l') d = coef l d + coef l' d := by
  simp [coef]

private lemma wt_append (D : ℕ) (l l' : List (ℕ × ℕ)) : wt D (l ++ l') = wt D l + wt D l' := by
  simp [wt]

/-- all positions are at most `D` and the weight below `D` is at most the coefficient of `D` -/
private def Bal (D : ℕ) (l : List (ℕ × ℕ)) : Prop := (∀ p ∈ l, p.2 ≤ D) ∧ wt D l ≤ coef l D

private lemma Bal.append {D : ℕ} {l l' : List (ℕ × ℕ)} (h : Bal D l) (h' : Bal D l') :
    Bal D (l ++ l') := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases List.mem_append.mp hp with h1 | h1
    · exact h.1 p h1
    · exact h'.1 p h1
  · rw [wt_append, coef_append]; exact add_le_add h.2 h'.2

private lemma Bal.nil (D : ℕ) : Bal D [] := ⟨by simp, by simp [wt, coef]⟩

private lemma enc_eq {D : ℕ} (β : ℕ) : ∀ {l : List (ℕ × ℕ)}, (∀ p ∈ l, p.2 < D) →
    enc β l = ∑ d ∈ Finset.range D, coef l d * 2 ^ (β * d)
  | [], _ => by simp [enc, coef]
  | p :: l, h => by
    have ih := enc_eq β (l := l) fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    have e1 : enc β (p :: l) = p.1 * 2 ^ (β * p.2) + enc β l := by simp [enc]
    have e2 : ∀ d, coef (p :: l) d = (if p.2 = d then p.1 else 0) + coef l d := by simp [coef]
    rw [e1, ih]
    simp only [e2, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.range D) p.2, ite_eq_left (Finset.mem_range.mpr hp)]

private lemma val_eq {D : ℕ} (y : ℕ → ℝ) : ∀ {l : List (ℕ × ℕ)}, (∀ p ∈ l, p.2 < D) →
    val y l = ∑ d ∈ Finset.range D, (coef l d : ℝ) * y d
  | [], _ => by simp [val, coef]
  | p :: l, h => by
    have ih := val_eq y (l := l) fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    have e1 : val y (p :: l) = p.1 * y p.2 + val y l := by simp [val]
    have e2 : ∀ d, (coef (p :: l) d : ℝ) = (if p.2 = d then (p.1 : ℝ) else 0) + coef l d := by
      intro d; simp only [coef, List.map_cons, List.sum_cons]; push_cast; split_ifs <;> simp
    rw [e1, ih]
    simp only [e2, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.range D) p.2, ite_eq_left (Finset.mem_range.mpr hp)]

private lemma coef_le_wt {D d : ℕ} (hd : d < D) (l : List (ℕ × ℕ)) : coef l d ≤ wt D l := by
  induction l with
  | nil => simp [coef, wt]
  | cons p l ih =>
    simp only [coef, wt, List.map_cons, List.sum_cons] at ih ⊢
    refine add_le_add ?_ ih
    split_ifs <;> omega

private lemma digit_sum {β : ℕ} (f : ℕ → ℕ) (D : ℕ) (hf : ∀ d < D, f d < 2 ^ β) :
    ∑ d ∈ Finset.range D, f d * 2 ^ (β * d) < 2 ^ (β * D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun d hd => hf d (by omega)
    have h2 := hf D (by omega)
    have h3 : 2 ^ (β * (D + 1)) = 2 ^ β * 2 ^ (β * D) := by rw [← pow_add]; congr 1; ring
    rw [h3]
    calc _ < 2 ^ (β * D) + f D * 2 ^ (β * D) := by omega
      _ = (f D + 1) * 2 ^ (β * D) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2

/-- extraction of a digit -/
private lemma digit_eq {β D : ℕ} {f : ℕ → ℕ} (hf : ∀ d < D, f d < 2 ^ β) {d : ℕ} (hd : d < D) :
    (∑ e ∈ Finset.range D, f e * 2 ^ (β * e)) / 2 ^ (β * d) % 2 ^ β = f d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hd
  have e1 : ∑ e ∈ Finset.range (d + k + 1), f e * 2 ^ (β * e) =
      ∑ e ∈ Finset.range d, f e * 2 ^ (β * e) +
        2 ^ (β * d) * (f d + 2 ^ β * ∑ e ∈ Finset.range k, f (d + 1 + e) * 2 ^ (β * e)) := by
    rw [show d + k + 1 = d + 1 + k by ring, Finset.sum_range_add, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [mul_add, mul_comm (f d), Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show β * (d + 1 + e) = β * d + (β + β * e) by ring, pow_add, pow_add]; ring
  have h1 := digit_sum f d fun e he => hf e (by omega)
  rw [e1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf d (by omega))]

/-- the coefficients can be read off from the packed number -/
private lemma coef_eq {β D : ℕ} {l : List (ℕ × ℕ)} (h : Bal D l)
    (hN : enc β l / 2 ^ (β * D) < 2 ^ β)
    {d : ℕ} (hd : d < D) : enc β l / 2 ^ (β * d) % 2 ^ β = coef l d := by
  have hlt : ∀ p ∈ l, p.2 < D + 1 := fun p hp => Nat.lt_succ_of_le (h.1 p hp)
  have e := enc_eq β hlt
  have h0 : coef l D < 2 ^ β := by
    refine lt_of_le_of_lt ?_ hN
    rw [Nat.le_div_iff_mul_le (by positivity), e]
    exact Finset.single_le_sum (f := fun d => coef l d * 2 ^ (β * d)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self D))
  have hf : ∀ d < D + 1, coef l d < 2 ^ β := by
    intro d hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h1 | rfl
    · exact lt_of_le_of_lt ((coef_le_wt h1 l).trans h.2) h0
    · exact h0
  rw [e, digit_eq hf (by omega)]

/-! #### the evaluator for the sign changes -/

/-- add the contributions of all sign changes -/
private noncomputable def ph (β off : ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ idx s c acc =>
      Nat.add acc (Nat.shiftLeft c (Nat.mul β (Nat.add (Nat.mul 2 (Nat.add off idx)) s))))
    (fun _ ih mk cn idx s c acc =>
      Bool.rec
        (Bool.rec (ih (Nat.div mk 2) (Nat.div cn 2) idx s (Nat.mul 2 c) acc) acc
          (Nat.beq (Nat.mod cn 2) 1))
        (ih (Nat.div mk 2) (Nat.div cn 2) (Nat.succ (Nat.mul 2 idx)) (Nat.xor s (Nat.mod cn 2)) c
          (ih (Nat.div mk 2) (Nat.div cn 2) (Nat.mul 2 idx) s c acc))
        (Nat.beq (Nat.mod mk 2) 1)) k

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc (MulAut (FreeGroup (Fin n))) E)

/-- the cells below a node carry the squared distances -/
private def RowOK (x : E) (yc : ℕ → ℝ) (n0 off : ℕ) : ℕ → ℕ → ℕ → ℕ → E → Prop
  | 0, _, _, idx, u => off + idx < n0 ∧ ‖x - u‖ ^ 2 = yc (off + idx)
  | k + 1, t, mk, idx, u =>
    if mk % 2 = 1 then
      RowOK x yc n0 off k (t + 1) (mk / 2) (2 * idx) u ∧
        RowOK x yc n0 off k (t + 1) (mk / 2) (2 * idx + 1) (c.π (flp n t) u)
    else (c.π (flp n t) x = x ∨ c.π (flp n t) u = u) ∧ RowOK x yc n0 off k (t + 1) (mk / 2) idx u

/-- signed values at positions -/
private def sy (yc : ℕ → ℝ) (d : ℕ) : ℝ := sgr (d % 2 == 1) * yc (d / 2)

/-- product of the factors `1 ± 1` -/
private def fA (χ : ℕ → Bool) (ts : List ℕ) : ℝ := (ts.map fun t => 1 + sgr (χ t)).prod

private lemma inner_ZA_cons (χ : ℕ → Bool) (t : ℕ) (ts : List ℕ) (x u : E) :
    ⟪x, ZA c χ (t :: ts) u⟫_ℝ =
      ⟪x, ZA c χ ts u⟫_ℝ + sgr (χ t) * ⟪x, ZA c χ ts (c.π (flp n t) u)⟫_ℝ := by
  rw [ZA_cons, T_comm_ZA, mul_apply_eq_comp, T, LinearMap.add_apply, map_add, inner_add_right,
    LinearMap.smul_apply, map_smul, real_inner_smul_right, one_apply_eq_self]; rfl

private lemma inner_ZA_fix (χ : ℕ → Bool) (t : ℕ) (ts : List ℕ) (x u : E)
    (h : c.π (flp n t) x = x ∨ c.π (flp n t) u = u) :
    ⟪x, ZA c χ (t :: ts) u⟫_ℝ = (1 + sgr (χ t)) * ⟪x, ZA c χ ts u⟫_ℝ := by
  have h1 : ⟪x, ZA c χ ts (c.π (flp n t) u)⟫_ℝ = ⟪x, ZA c χ ts u⟫_ℝ := by
    rcases h with h | h
    · have h2 : ZA c χ ts (c.π (flp n t) u) = pl c (flp n t) (ZA c χ ts u) := by
        rw [← pl_apply, ← mul_apply_eq_comp, ← flp_comm_ZA]; rfl
      rw [h2, ← inner_flp, pl_apply, h]
    · rw [h]
  rw [inner_ZA_cons, h1]; ring

private lemma sgr_sign {s b : ℕ} (hs : s < 2) (hb : b < 2) :
    s ^^^ b < 2 ∧ sgr ((s ^^^ b) == 1) = sgr (s == 1) * sgr (b == 1) := by
  interval_cases s <;> interval_cases b <;> simp [sgr]

private lemma ph_spec (β off : ℕ) (x : E) (yc : ℕ → ℝ) (n0 : ℕ) (χ : ℕ → Bool) :
    ∀ (k t mk cn idx s co acc : ℕ) (u : E), RowOK c x yc n0 off k t mk idx u → s < 2 →
      (∀ i < k, χ (t + i) = (cn / 2 ^ i % 2 == 1)) →
      ∃ l : List (ℕ × ℕ), ph β off k mk cn idx s co acc = acc + enc β l ∧ (∀ p ∈ l, p.2 < 2 * n0) ∧
        (l.map Prod.fst).sum ≤ 2 ^ k * co ∧
        val (sy yc) l = sgr (s == 1) * co * (fA χ (List.range' t k) * (‖x‖ ^ 2 + ‖u‖ ^ 2) -
          2 * ⟪x, ZA c χ (List.range' t k) u⟫_ℝ) := by
  intro k
  induction k with
  | zero =>
    intro t mk cn idx s co acc u h hs _
    refine ⟨[(co, 2 * (off + idx) + s)], ?_, ?_, ?_, ?_⟩
    · change acc + co <<< (β * (2 * (off + idx) + s)) = _
      rw [Nat.shiftLeft_eq]; simp [enc]
    · intro p hp
      have := h.1
      rw [List.mem_singleton.mp hp]; change 2 * (off + idx) + s < _; omega
    · simp
    · have e1 : (2 * (off + idx) + s) % 2 = s := by omega
      have e2 : (2 * (off + idx) + s) / 2 = off + idx := by omega
      have h2 := norm_sub_sq_real x u
      rw [h.2] at h2
      simp only [val, sy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2,
        List.range'_zero, fA, List.prod_nil, ZA_nil, one_apply_eq_self, h2]
      ring
  | succ k ih =>
    intro t mk cn idx s co acc u h hs hχ
    have hχ' : ∀ i < k, χ (t + 1 + i) = (cn / 2 / 2 ^ i % 2 == 1) := by
      intro i hi
      rw [add_assoc, add_comm 1 i, hχ (i + 1) (by omega), Nat.div_div_eq_div_mul, pow_succ']
    have hχ0 : χ t = (cn % 2 == 1) := by simpa using hχ 0 (by omega)
    have hr : List.range' t (k + 1) = t :: List.range' (t + 1) k := rfl
    have hA : fA χ (t :: List.range' (t + 1) k) =
      (1 + sgr (χ t)) * fA χ (List.range' (t + 1) k) := by simp [fA]
    rw [RowOK] at h
    change ∃ l, (Bool.rec
        (Bool.rec (ph β off k (mk / 2) (cn / 2) idx s (2 * co) acc) acc (Nat.beq (cn % 2) 1))
        (ph β off k (mk / 2) (cn / 2) (2 * idx + 1) (s ^^^ (cn % 2)) co
          (ph β off k (mk / 2) (cn / 2) (2 * idx) s co acc)) (Nat.beq (mk % 2) 1) : ℕ) = _ ∧ _
    rw [hr, hA]
    cases h1 : Nat.beq (mk % 2) 1 with
    | true =>
      rw [ite_eq_left (beq_true h1)] at h
      obtain ⟨l1, a1, a2, a3, a4⟩ := ih (t + 1) (mk / 2) (cn / 2) (2 * idx) s co acc u h.1 hs hχ'
      obtain ⟨hs', hs2⟩ := sgr_sign hs (Nat.mod_lt cn (by norm_num : 2 > 0))
      obtain ⟨l2, b1, b2, b3, b4⟩ := ih (t + 1) (mk / 2) (cn / 2) (2 * idx + 1) (s ^^^ (cn % 2)) co
        (ph β off k (mk / 2) (cn / 2) (2 * idx) s co acc) (c.π (flp n t) u) h.2 hs' hχ'
      refine ⟨l1 ++ l2, ?_, ?_, ?_, ?_⟩
      · change ph β off k (mk / 2) (cn / 2) (2 * idx + 1) (s ^^^ (cn % 2)) co _ = _
        rw [b1, a1, enc_append, add_assoc]
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact a2 p hp
        · exact b2 p hp
      · rw [List.map_append, List.sum_append]
        exact (add_le_add a3 b3).trans_eq (by rw [pow_succ]; ring)
      · rw [val_append, a4, b4, inner_ZA_cons, hs2, hχ0, LinearIsometryEquiv.norm_map]; ring
    | false =>
      rw [ite_eq_right (beq_false h1)] at h
      rw [inner_ZA_fix c χ t _ x u h.1]
      cases h2 : Nat.beq (cn % 2) 1 with
      | true =>
        refine ⟨[], by simp [enc], by simp, by simp, ?_⟩
        have : χ t = true := by rw [hχ0]; simp [show cn % 2 = 1 from beq_true h2]
        rw [this]; simp [val, sgr]
      | false =>
        obtain ⟨l1, a1, a2, a3, a4⟩ :=
          ih (t + 1) (mk / 2) (cn / 2) idx s (2 * co) acc u h.2 hs hχ'
        refine ⟨l1, a1, a2, a3.trans_eq (by rw [pow_succ]; ring), ?_⟩
        have : χ t = false := by rw [hχ0]; simp [show cn % 2 ≠ 1 from beq_false h2]
        rw [a4, this]; simp only [sgr, Bool.false_eq_true, ↓reduceIte]; push_cast; ring

end Cert

end

/-! ### Permutations of the generators -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `r` moves only the generators of index `< l`, and inside the subgroup they generate -/
private def Sup (l : ℕ) (r : MulAut (FreeGroup (Fin n))) : Prop :=
  (∀ i : Fin n, l ≤ i.val → r (of i) = of i) ∧
    ∀ κ : MulAut (FreeGroup (Fin n)), (∀ j : Fin n, j.val < l → κ (of j) = of j) →
      ∀ i : Fin n, i.val < l → κ (r (of i)) = r (of i)

private lemma comm_of_fix {l : ℕ} {κ r : MulAut (FreeGroup (Fin n))} (hκ : κ ∈ W n)
    (hfix : ∀ i : Fin n, i.val < l → κ (of i) = of i) (hr : Sup l r) : κ * r = r * κ := by
  refine mulAut_ext fun i => ?_
  rw [MulAut.mul_apply, MulAut.mul_apply]
  rcases lt_or_ge i.val l with hi | hi
  · rw [hr.2 κ hfix i hi, hfix i hi]
  · rw [hr.1 i hi]
    obtain ⟨a, ha⟩ := hκ i
    have hal : l ≤ a.1.val := by
      by_contra hcon
      have h1 := hfix a.1 (not_le.mp hcon)
      have h2 : κ (of i) = κ (of a.1) ∨ κ (of i) = κ (of a.1)⁻¹ := by
        rw [_root_.map_inv, h1, ha]; exact lt_cases a
      have h3 := of_eq_or (h2.imp (fun h => κ.injective h) (fun h => κ.injective h))
      rw [h3] at hi; exact hcon hi
    have h4 := hr.1 a.1 hal
    rcases lt_cases a with h5 | h5 <;> rw [ha, h5]
    · exact h4.symm
    · rw [_root_.map_inv, h4]

variable (c : Coc (MulAut (FreeGroup (Fin n))) E)

private lemma b_mul_W (hW : ∀ w ∈ W n, c.b w = 0) (g : MulAut (FreeGroup (Fin n)))
    {w : MulAut (FreeGroup (Fin n))} (hw : w ∈ W n) : c.b (g * w) = c.b g := by
  rw [c.map_mul, hW w hw, map_zero, add_zero]

private lemma b_W_mul (hW : ∀ w ∈ W n, c.b w = 0) {w : MulAut (FreeGroup (Fin n))} (hw : w ∈ W n)
    (g : MulAut (FreeGroup (Fin n))) : c.b (w * g) = c.π w (c.b g) := by
  rw [c.map_mul, hW w hw, zero_add]

private lemma b_agree (hW : ∀ w ∈ W n, c.b w = 0) {l : ℕ} {φ φ' r : MulAut (FreeGroup (Fin n))}
    (hφ : φ ∈ W n) (hφ' : φ' ∈ W n) (h : ∀ i : Fin n, i.val < l → φ (of i) = φ' (of i))
    (hr : Sup l r) : c.π φ (c.b r) = c.π φ' (c.b r) := by
  have hκ : φ⁻¹ * φ' ∈ W n := (W n).mul_mem ((W n).inv_mem hφ) hφ'
  have h1 := comm_of_fix hκ (l := l) (fun i hi => by
    rw [MulAut.mul_apply, ← h i hi, MulAut.inv_apply_self]) hr
  rw [← b_W_mul c hW hφ, ← b_W_mul c hW hφ']
  have h2 : φ' * r = φ * r * (φ⁻¹ * φ') := by rw [mul_assoc, ← h1]; group
  rw [h2, b_mul_W c hW _ hκ]

/-- indexed family of permutation tables on the first `m` generators with multiplication, inverse,
and canonical-representative tables -/
private structure PermT (n m : ℕ) where
  /-- number of permutations -/
  N : ℕ
  /-- the automorphisms -/
  PA : ℕ → MulAut (FreeGroup (Fin n))
  /-- inverse table -/
  inv : ℕ → ℕ
  /-- multiplication table -/
  mt : ℕ → ℕ → ℕ
  /-- representative with the same first images -/
  can : ℕ → ℕ → ℕ
  /-- the permutation -/
  sig : ℕ → ℕ → ℕ
  hmn : m ≤ n
  memW : ∀ q < N, PA q ∈ W n
  sig_lt : ∀ q < N, ∀ j < m, sig q j < m
  sig_inj : ∀ q < N, ∀ i < m, ∀ j < m, sig q i = sig q j → i = j
  sig_spec : ∀ q < N, ∀ i j : Fin n, i.val < m → j.val = sig q i.val → PA q (of i) = of j
  fix : ∀ q < N, ∀ i : Fin n, m ≤ i.val → PA q (of i) = of i
  mt_lt : ∀ a < N, ∀ b < N, mt a b < N
  mt_spec : ∀ a < N, ∀ b < N, PA (mt a b) = PA a * PA b
  inv_lt : ∀ a < N, inv a < N
  inv_spec : ∀ a < N, PA (inv a) = (PA a)⁻¹
  can_lt : ∀ l ≤ m, ∀ a < N, can l a < N
  can_spec : ∀ l ≤ m, ∀ a < N, ∀ i : Fin n, i.val < l → PA (can l a) (of i) = PA a (of i)

variable {m : ℕ} (P : PermT n m)

private lemma PermT.sig_perm {q : ℕ} (hq : q < P.N) :
    ((List.range m).map (P.sig q)).Perm (List.range m) := by
  have h1 : ((List.range m).map (P.sig q)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj h
    exact P.sig_inj q hq i (List.mem_range.mp hi) j (List.mem_range.mp hj) h
  refine (h1.subperm fun x hx => ?_).perm_of_length_le (by simp)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact List.mem_range.mpr (P.sig_lt q hq i (List.mem_range.mp hi))

private lemma PermT.conj_T {q : ℕ} (hq : q < P.N) (χ χ' : ℕ → Bool) {j : ℕ} (hj : j < m)
    (h : χ' j = χ (P.sig q j)) :
    pl c (P.PA q) * T c χ' j = T c χ (P.sig q j) * pl c (P.PA q) := by
  have hjn : j < n := hj.trans_le P.hmn
  have hsn : P.sig q j < n := (P.sig_lt q hq j hj).trans_le P.hmn
  have h1 := flp_mul (P.memW q hq) (t := P.sig q j) (j := ⟨j, hjn⟩) (u := ⟨P.sig q j, hsn⟩) rfl
    (Or.inl (P.sig_spec q hq ⟨j, hjn⟩ ⟨_, hsn⟩ hj rfl))
  have h2 : pl c (flp n (P.sig q j)) * pl c (P.PA q) = pl c (P.PA q) * pl c (flp n j) := by
    rw [← pl_mul, ← pl_mul, h1]
  rw [T, T, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, h2, h]

private lemma PermT.conj_ZA {q : ℕ} (hq : q < P.N) (χ χ' : ℕ → Bool)
    (h : ∀ j < m, χ' j = χ (P.sig q j)) :
    pl c (P.PA q) * ZA c χ' (List.range m) = ZA c χ (List.range m) * pl c (P.PA q) := by
  have key : ∀ ts : List ℕ, (∀ j ∈ ts, j < m) →
      pl c (P.PA q) * ZA c χ' ts = ZA c χ (ts.map (P.sig q)) * pl c (P.PA q) := by
    intro ts
    induction ts with
    | nil => intro _; simp [ZA_nil]
    | cons t ts ih =>
      intro hts
      have ht := hts t List.mem_cons_self
      rw [ZA_cons, List.map_cons, ZA_cons, ← mul_assoc, P.conj_T c hq χ χ' ht (h t ht), mul_assoc,
        ih fun j hj => hts j (List.mem_cons_of_mem _ hj), mul_assoc]
  rw [key _ fun j hj => List.mem_range.mp hj, ZA_perm c χ (P.sig_perm hq)]

/-- the sign character with bit mask `x` -/
private def ch (x t : ℕ) : Bool := x / 2 ^ t % 2 == 1

/-- the group elements of a block -/
private def grp (l : List (ℕ × ℕ)) : List (Bool × MulAut (FreeGroup (Fin n))) :=
  l.map fun p => (p.1 == 1, P.PA p.2)

/-- decidable conditions on the character and the group of a block -/
private structure GrpOK (chi : ℕ) (l : List (ℕ × ℕ)) : Prop where
  lt : ∀ a ∈ l, a.1 < 2 ∧ a.2 < P.N
  perm : ∀ a ∈ l, (l.map fun p => (a.1 ^^^ p.1, P.mt a.2 p.2)).Perm l
  char : ∀ a ∈ l, ∀ j < m, ch chi j = ch chi (P.sig a.2 j)

private lemma GrpOK.block {chi : ℕ} {l : List (ℕ × ℕ)} (h : GrpOK P chi l) :
    BlockOK c (ch chi) (List.range m) (grp P l) where
  perm := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    have h1 := (h.perm a' ha').map fun p => (p.1 == 1, P.PA p.2)
    refine List.Perm.trans (List.Perm.of_eq ?_) h1
    rw [grp, List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨g1, g2⟩ := h.lt a' ha'
    obtain ⟨g3, g4⟩ := h.lt p hp
    have e : ((a'.1 ^^^ p.1) == 1) = ((a'.1 == 1) ^^ (p.1 == 1)) := by
      generalize a'.1 = x at g1; generalize p.1 = y at g3
      interval_cases x <;> interval_cases y <;> rfl
    simp only [Function.comp_apply, e, P.mt_spec _ g2 _ g4]
  comm := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    exact P.conj_ZA c (h.lt a' ha').2 _ _ (h.char a' ha')

end Cert

end

/-! ### Pairs of rows -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

/-- a row of a block: a permutation, a character mask and shifted integer entries -/
private structure RowD where
  sig : ℕ
  cn : ℕ
  L : List ℕ

/-- a block: character, signed permutations, constant, weight, rows by orbit -/
private structure Blk where
  chi : ℕ
  P : List (ℕ × ℕ)
  kP : ℕ
  wP : ℕ
  rows : List (List RowD)

/-- shifted dot product, in continuation form -/
private noncomputable def dotA (O2 : ℕ) (l1 : List ℕ) : List ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ) (fun _ s1 s2 k => k s1 s2)
    (fun a _ ih l2 s1 s2 k =>
      List.rec (motive := fun _ => ℕ) (k s1 s2)
        (fun b l2' _ => ih l2' (Nat.add s1 (Nat.add (Nat.mul a b) O2))
          (Nat.add s2 (Nat.add a b)) k) l2) l1

/-- the dot product of shifted lists -/
private def rdot (O : ℕ) : List ℕ → List ℕ → ℝ
  | a :: l, b :: l' => ((a : ℝ) - O) * (b - O) + rdot O l l'
  | _, _ => 0

private lemma dotA_spec {O O2 : ℕ} (h : O2 = O * O) (k : ℕ → ℕ → ℕ) :
    ∀ (l1 l2 : List ℕ) (s1 s2 : ℕ),
    ∃ a b : ℕ, dotA O2 l1 l2 s1 s2 k = k a b ∧
      (a : ℝ) - O * b = (s1 - O * s2) + rdot O l1 l2
  | [], l2, s1, s2 => ⟨s1, s2, rfl, by simp [rdot]⟩
  | a :: l1, [], s1, s2 => ⟨s1, s2, rfl, by simp [rdot]⟩
  | a :: l1, b :: l2, s1, s2 => by
    obtain ⟨p, q, h1, h2⟩ := dotA_spec h k l1 l2 (s1 + (a * b + O2)) (s2 + (a + b))
    refine ⟨p, q, h1, ?_⟩
    rw [h2, rdot, h]; push_cast; ring

/-- force the evaluation of a number -/
private noncomputable def fc {α : Type} (V : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun p _ => k (Nat.succ p)) V

private lemma fc_eq {α : Type} (V : ℕ) (k : ℕ → α) : fc V k = k V := by cases V <;> rfl

/-- fold with accumulator -/
private noncomputable def fo {α : Type} (f : α → ℕ → ℕ) (l : List α) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) (fun a _ ih acc => ih (f a acc)) l

private lemma fo_spec {α : Type} {β D : ℕ} {y : ℕ → ℝ} {f : α → ℕ → ℕ} {v : α → ℝ} : ∀ (l : List α),
    (∀ a ∈ l, ∀ acc, ∃ t, f a acc = acc + enc β t ∧ Bal D t ∧ val y t = v a) → ∀ acc,
      ∃ t, fo f l acc = acc + enc β t ∧ Bal D t ∧ val y t = (l.map v).sum
  | [], _, acc => ⟨[], by simp [fo, enc], Bal.nil D, by simp [val]⟩
  | a :: l, h, acc => by
    obtain ⟨t, h1, h2, h3⟩ := h a List.mem_cons_self acc
    obtain ⟨t', g1, g2, g3⟩ := fo_spec l (fun b hb => h b (List.mem_cons_of_mem _ hb)) (f a acc)
    refine ⟨t ++ t', ?_, h2.append g2, ?_⟩
    · change fo f l (f a acc) = _
      rw [g1, h1, enc_append, add_assoc]
    · rw [val_append, h3, g3, List.map_cons, List.sum_cons]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc (MulAut (FreeGroup (Fin n))) E) {m : ℕ} (P : PermT n m)

/-- contribution of one permutation: the sign changes are evaluated with coefficient `1` -/
private noncomputable def pS (β m cn s co off mk acc : ℕ) : ℕ :=
  fc mk fun mk => fc s fun s =>
    Nat.add acc (Nat.shiftLeft (Nat.mul co (ph β 0 m mk cn 0 s 1 0)) (Nat.mul β (Nat.mul 2 off)))

/-- sum over the permutations of a block -/
private noncomputable def pP (β m cn s co si sj : ℕ) (mt : ℕ → ℕ → ℕ) (can off msk : ℕ → ℕ)
    (l : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun p _ ih acc => ih (fc (can (mt si (mt p.2 sj))) fun q =>
      pS β m cn (Nat.xor s p.1) co (off q) (msk q) acc)) l

private lemma RowOK.shift {x : E} {yc : ℕ → ℝ} {n0 off : ℕ} : ∀ {k t mk idx : ℕ} {u : E},
    RowOK c x yc n0 off k t mk idx u → RowOK c x (fun i => yc (off + i))
        (n0 - off) 0 k t mk idx u := by
  intro k
  induction k with
  | zero =>
    intro t mk idx u h
    have := h.1
    exact ⟨by omega, by rw [h.2]; simp⟩
  | succ k ih =>
    intro t mk idx u h
    rw [RowOK] at h ⊢
    split_ifs at h ⊢
    · exact ⟨ih h.1, ih h.2⟩
    · exact ⟨h.1, ih h.2⟩

private lemma pS_spec (β off : ℕ) (x : E) (yc : ℕ → ℝ) (n0 : ℕ) (m mk cn s co acc : ℕ) (u : E)
    (h : RowOK c x yc n0 off m 0 mk 0 u) (hs : s < 2) :
    ∃ l : List (ℕ × ℕ), pS β m cn s co off mk acc = acc + enc β l ∧ (∀ p ∈ l, p.2 < 2 * n0) ∧
      (l.map Prod.fst).sum ≤ 2 ^ m * co ∧
      val (sy yc) l = sgr (s == 1) * co * (fA (ch cn) (List.range m) * (‖x‖ ^ 2 + ‖u‖ ^ 2) -
        2 * ⟪x, ZA c (ch cn) (List.range m) u⟫_ℝ) := by
  obtain ⟨l, a1, a2, a3, a4⟩ := ph_spec c β 0 x (fun i => yc (off + i)) (n0 - off)
    (ch cn) m 0 mk cn 0 s
    1 0 u h.shift hs (fun i _ => by simp [ch])
  refine ⟨l.map fun p => (co * p.1, p.2 + 2 * off), ?_, ?_, ?_, ?_⟩
  · rw [pS, fc_eq, fc_eq]
    change acc + (co * ph β 0 m mk cn 0 s 1 0) <<< (β * (2 * off)) = _
    rw [a1, Nat.shiftLeft_eq, zero_add]
    congr 1
    clear a1 a2 a3 a4
    induction l with
    | nil => simp [enc]
    | cons p l ih =>
      simp only [enc, List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih, mul_add, add_mul, show β * (p.2 + 2 * off) = β * p.2 + β * (2 * off) by ring,
        pow_add]
      ring
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := a2 q hq
    change q.2 + 2 * off < _
    omega
  · rw [List.map_map]
    have : ((l.map (Prod.fst ∘ fun p : ℕ × ℕ => (co * p.1, p.2 + 2 * off))).sum) =
        co * (l.map Prod.fst).sum := by rw [← List.sum_map_mul_left]; rfl
    rw [this, mul_comm]
    exact Nat.mul_le_mul_right _ (by simpa using a3)
  · have e1 : ∀ d, sy yc (d + 2 * off) = sy (fun i => yc (off + i)) d := by
      intro d
      have h1 : (d + 2 * off) % 2 = d % 2 := by omega
      have h2 : (d + 2 * off) / 2 = off + d / 2 := by omega
      rw [sy, sy, h1, h2]
    have e2 : val (sy yc) (l.map fun p => (co * p.1, p.2 + 2 * off)) =
        co * val (sy fun i => yc (off + i)) l := by
      rw [val, val, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      simp only [Function.comp_apply, e1]; push_cast; ring
    rw [e2, a4, ← List.range_eq_range']; push_cast; ring

/-- the cells of a pair of orbits carry the squared distances -/
private def CellsOK (x y : E) (yc : ℕ → ℝ) (n0 l2 : ℕ) (off msk : ℕ → ℕ) : Prop :=
  ∀ q < P.N, RowOK c x yc n0 (off (P.can l2 q)) m 0 (msk (P.can l2 q)) 0
    (c.π (P.PA (P.can l2 q)) y)

private lemma pP_spec (hW : ∀ w ∈ W n, c.b w = 0) {x : E} {r : MulAut (FreeGroup (Fin n))} {l2 : ℕ}
    (hl2 : l2 ≤ m) (hr : Sup l2 r) {yc : ℕ → ℝ} {n0 : ℕ} {off msk : ℕ → ℕ}
    (hc : CellsOK c P x (c.b r) yc n0 l2 off msk) (β cn s co : ℕ) (hs : s < 2) {si sj : ℕ}
    (hsi : si < P.N) (hsj : sj < P.N) : ∀ (l :
        List (ℕ × ℕ)), (∀ a ∈ l, a.1 < 2 ∧ a.2 < P.N) → ∀ acc,
    ∃ t : List (ℕ × ℕ), pP β m cn s co si sj P.mt (P.can l2) off msk l acc = acc + enc β t ∧
      (∀ p ∈ t, p.2 < 2 * n0) ∧ (t.map Prod.fst).sum ≤ l.length * 2 ^ m * co ∧
      val (sy yc) t = sgr (s == 1) * co *
        ((l.map fun a => sgr (a.1 == 1)).sum * fA (ch cn) (List.range m) *
          (‖x‖ ^ 2 + ‖c.b r‖ ^ 2) -
        2 * (l.map fun a => sgr (a.1 == 1) *
          ⟪x, ZA c (ch cn) (List.range m) (c.π (P.PA (P.mt si (P.mt a.2 sj))) (c.b r))⟫_ℝ).sum)
  | [], _, acc => ⟨[], by simp [pP, enc], by simp, by simp, by simp [val]⟩
  | a :: l, hl, acc => by
    obtain ⟨ha1, ha2⟩ := hl a List.mem_cons_self
    set q := P.mt si (P.mt a.2 sj) with hq
    have hqN : q < P.N := P.mt_lt _ hsi _ (P.mt_lt _ ha2 _ hsj)
    obtain ⟨hs', hs2⟩ := sgr_sign hs ha1
    obtain ⟨t1, a1, a2, a3, a4⟩ := pS_spec c β (off (P.can l2 q)) x yc n0 m
      (msk (P.can l2 q)) cn (s ^^^ a.1) co acc _ (hc q hqN) hs'
    obtain ⟨t2, b1, b2, b3, b4⟩ := pP_spec hW hl2 hr hc β cn s co hs hsi hsj l
      (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      (pS β m cn (s ^^^ a.1) co (off (P.can l2 q)) (msk (P.can l2 q)) acc)
    refine ⟨t1 ++ t2, ?_, ?_, ?_, ?_⟩
    · have e : pP β m cn s co si sj P.mt (P.can l2) off msk (a :: l) acc =
          pP β m cn s co si sj P.mt (P.can l2) off msk l (fc (P.can l2 q) fun q =>
            pS β m cn (s ^^^ a.1) co (off q) (msk q) acc) := rfl
      rw [e, fc_eq, b1, a1, enc_append, add_assoc]
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact a2 p hp
      · exact b2 p hp
    · rw [List.map_append, List.sum_append, List.length_cons]
      exact (add_le_add a3 b3).trans_eq (by ring)
    · have e1 : c.π (P.PA (P.can l2 q)) (c.b r) = c.π (P.PA q) (c.b r) :=
        b_agree c hW (P.memW _ (P.can_lt l2 hl2 q hqN)) (P.memW _ hqN)
          (fun i hi => P.can_spec l2 hl2 q hqN i hi) hr
      rw [val_append, a4, b4, hs2, e1, LinearIsometryEquiv.norm_map]
      simp only [List.map_cons, List.sum_cons]
      ring

private lemma fA_eq {cn m : ℕ} (h : cn < 2 ^ m) :
    fA (ch cn) (List.range m) = if cn = 0 then 2 ^ m else 0 := by
  split_ifs with h0
  · subst h0
    have : ∀ l : List ℕ, fA (ch 0) l = 2 ^ l.length := by
      intro l
      induction l with
      | nil => simp [fA]
      | cons a l ih =>
        have e : fA (ch 0) (a :: l) = (1 + sgr (ch 0 a)) * fA (ch 0) l := by simp [fA]
        rw [e, ih, List.length_cons, pow_succ]; simp [ch, sgr]; ring
    rw [this, List.length_range]
  · have h1 : ∃ t < m, ch cn t = true := by
      by_contra hcon
      apply h0
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      rcases lt_or_ge i m with hi | hi
      · have : ch cn i ≠ true := fun h => hcon ⟨i, hi, h⟩
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simpa [ch] using this
      · exact Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hi))
    obtain ⟨t, ht, h2⟩ := h1
    rw [fA]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, by rw [h2]; simp [sgr]⟩

/-- the bilinear form of a block on two rows -/
private def gf (b : Blk) (x y : E) (i j : RowD) : ℝ :=
  ⟪c.π (P.PA i.sig) x, Z c (ch b.chi) (List.range m) (grp P b.P) (c.π (P.PA j.sig) y)⟫_ℝ

/-- validity of a row -/
private def RowGood (b : Blk) (i : RowD) : Prop :=
  i.sig < P.N ∧ i.cn < 2 ^ m ∧ ∀ t < m, ch i.cn t = ch b.chi (P.sig i.sig t)

/-- validity of a block -/
private structure BlkOK (b : Blk) : Prop where
  grp : GrpOK P b.chi b.P
  ne : b.P ≠ []
  kP : (b.kP : ℝ) = (b.P.map fun a => sgr (a.1 == 1)).sum * 2 ^ m
  wP : b.wP = 2 * (b.P.length * 2 ^ m)
  rows : ∀ rs ∈ b.rows, ∀ i ∈ rs, RowGood P b i

private lemma gf_eq (b : Blk) (hb : BlkOK P b) (x y : E) {i j : RowD} (hi : RowGood P b i)
    (hj : RowGood P b j) : gf c P b x y i j = (b.P.map fun a => sgr (a.1 == 1) *
      ⟪x, ZA c (ch i.cn) (List.range m)
        (c.π (P.PA (P.mt (P.inv i.sig) (P.mt a.2 j.sig))) y)⟫_ℝ).sum := by
  have h1 := P.conj_ZA c hi.1 (ch b.chi) (ch i.cn) hi.2.2
  have key : ∀ w : E, ⟪c.π (P.PA i.sig) x, ZA c (ch b.chi) (List.range m) w⟫_ℝ =
      ⟪x, ZA c (ch i.cn) (List.range m) (c.π (P.PA i.sig)⁻¹ w)⟫_ℝ := by
    intro w
    have h2 : ZA c (ch b.chi) (List.range m) w =
        c.π (P.PA i.sig) (ZA c (ch i.cn) (List.range m) (c.π (P.PA i.sig)⁻¹ w)) := by
      have h3 := LinearMap.congr_fun h1 (c.π (P.PA i.sig)⁻¹ w)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, pl_apply, pl_apply, ← c.π_mul, mul_inv_cancel,
        c.π_one] at h3
      exact h3.symm
    rw [h2, LinearIsometryEquiv.inner_map_map]
  rw [gf, Z, mul_apply_eq_comp, ZP_apply, grp, List.map_map]
  have h4 : ∀ l : List (ℕ × ℕ), (∀ a ∈ l, a.2 < P.N) →
      ⟪c.π (P.PA i.sig) x, ZA c (ch b.chi) (List.range m) ((l.map
        ((fun p : Bool × MulAut (FreeGroup (Fin n)) => sgr p.1 • c.π p.2 (c.π (P.PA j.sig) y)) ∘
          fun p => (p.1 == 1, P.PA p.2))).sum)⟫_ℝ = (l.map fun a => sgr (a.1 == 1) *
      ⟪x, ZA c (ch i.cn) (List.range m)
        (c.π (P.PA (P.mt (P.inv i.sig) (P.mt a.2 j.sig))) y)⟫_ℝ).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      have ha := hl a List.mem_cons_self
      rw [List.map_cons, List.sum_cons, map_add, inner_add_right,
        ih fun b hb => hl b (List.mem_cons_of_mem _ hb), List.map_cons, List.sum_cons]
      congr 1
      rw [Function.comp_apply, map_smul, real_inner_smul_right, key,
        P.mt_spec _ (P.inv_lt _ hi.1) _ (P.mt_lt _ ha _ hj.1), P.inv_spec _ hi.1,
        P.mt_spec _ ha _ hj.1, c.π_mul, c.π_mul]
  exact h4 b.P fun a ha => (hb.grp.lt a ha).2

/-- the values attached to the positions -/
private def ycx (yc : ℕ → ℝ) (n0 : ℕ) (K : ℝ) (i : ℕ) : ℝ :=
  if i < n0 then yc i else if i = n0 then -K else 0

private lemma val_congr {y y' : ℕ → ℝ} : ∀ {t : List (ℕ × ℕ)}, (∀ p ∈ t, y p.2 = y' p.2) → val y t =
    val y' t
  | [], _ => rfl
  | p :: t, h => by
    have := val_congr (t := t) fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [val, List.map_cons, List.sum_cons] at this ⊢
    rw [this, h p List.mem_cons_self]

/-- contribution of a pair of rows with given coefficient -/
private noncomputable def fin (β m n0 : ℕ) (inv : ℕ → ℕ) (mt : ℕ → ℕ → ℕ) (can off msk : ℕ → ℕ)
    (b : Blk)
    (i j : RowD) (s co acc : ℕ) : ℕ :=
  fc i.cn fun cn => pP β m cn s co (inv i.sig) j.sig mt can off msk b.P
    (Nat.add
      (Bool.rec acc (Nat.add acc (Nat.shiftLeft (Nat.mul co b.kP)
        (Nat.mul β (Nat.add (Nat.mul 2 n0) s)))) (Nat.beq cn 0))
      (Nat.shiftLeft (Nat.mul co b.wP) (Nat.mul β (Nat.add (Nat.mul 2 n0) 2))))

private lemma wt_le_sum (D : ℕ) (t : List (ℕ × ℕ)) : wt D t ≤ (t.map Prod.fst).sum := by
  induction t with
  | nil => simp [wt]
  | cons p t ih =>
    simp only [wt, List.map_cons, List.sum_cons] at ih ⊢
    refine add_le_add ?_ ih
    split_ifs <;> omega

private lemma fin_spec (hW : ∀ w ∈ W n, c.b w = 0) {x : E} {r : MulAut (FreeGroup (Fin n))} {l2 : ℕ}
    (hl2 : l2 ≤ m) (hr : Sup l2 r) {yc : ℕ → ℝ} {n0 : ℕ} {off msk : ℕ → ℕ}
    (hc : CellsOK c P x (c.b r) yc n0 l2 off msk) (β : ℕ) {b : Blk} (hb : BlkOK P b) {i j : RowD}
    (hi : RowGood P b i) (hj : RowGood P b j) (s co : ℕ) (hs : s < 2) (acc : ℕ) :
    ∃ t, fin β m n0 P.inv P.mt (P.can l2) off msk b i j s co acc = acc + enc β t ∧
      Bal (2 * n0 + 2) t ∧ val (sy (ycx yc n0 (‖x‖ ^ 2 + ‖c.b r‖ ^ 2))) t =
        sgr (s == 1) * co * (-2 * gf c P b x (c.b r) i j) := by
  set K := ‖x‖ ^ 2 + ‖c.b r‖ ^ 2 with hK
  -- the constant term
  obtain ⟨t0, a1, a2, a3, a4⟩ : ∃ t0 : List (ℕ × ℕ),
      (Bool.rec acc (Nat.add acc (Nat.shiftLeft (Nat.mul co b.kP)
        (Nat.mul β (Nat.add (Nat.mul 2 n0) s)))) (Nat.beq i.cn 0) : ℕ) = acc + enc β t0 ∧
      (∀ p ∈ t0, p.2 < 2 * n0 + 2) ∧ (t0.map Prod.fst).sum ≤ b.P.length * 2 ^ m * co ∧
      val (sy (ycx yc n0 K)) t0 = sgr (s == 1) * co *
        (-((b.P.map fun a => sgr (a.1 == 1)).sum * fA (ch i.cn) (List.range m) * K)) := by
    rw [fA_eq hi.2.1]
    cases h0 : Nat.beq i.cn 0 with
    | false =>
      refine ⟨[], by simp [enc], by simp, by simp, ?_⟩
      rw [ite_eq_right (beq_false h0)]; simp [val]
    | true =>
      refine ⟨[(co * b.kP, 2 * n0 + s)], ?_, ?_, ?_, ?_⟩
      · change acc + (co * b.kP) <<< (β * (2 * n0 + s)) = _
        rw [Nat.shiftLeft_eq]; simp [enc]
      · intro p hp; rw [List.mem_singleton.mp hp]; change 2 * n0 + s < _; omega
      · have hle : (b.kP : ℝ) ≤ b.P.length * 2 ^ m := by
          rw [hb.kP]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ∀ l : List (ℕ × ℕ), (l.map fun a => sgr (a.1 == 1)).sum ≤ (l.length : ℝ) := by
            intro l
            induction l with
            | nil => simp
            | cons a l ih =>
              rw [List.map_cons, List.sum_cons, List.length_cons]
              have : sgr (a.1 == 1) ≤ 1 := by unfold sgr; split_ifs <;> norm_num
              push_cast; linarith
          exact this _
        have hle' : b.kP ≤ b.P.length * 2 ^ m := by exact_mod_cast hle
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [mul_comm co]; exact Nat.mul_le_mul_right _ hle'
      · rw [ite_eq_left (beq_true h0), ← hb.kP]
        have e1 : (2 * n0 + s) % 2 = s := by omega
        have e2 : (2 * n0 + s) / 2 = n0 := by omega
        simp only [val, sy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, ycx]
        simp; ring
  obtain ⟨t1, b1, b2, b3, b4⟩ := pP_spec c P hW hl2 hr hc β i.cn s co hs (P.inv_lt _ hi.1) hj.1 b.P
    (fun a ha => hb.grp.lt a ha) (acc + enc β t0 + (co * b.wP) <<< (β * (2 * n0 + 2)))
  refine ⟨t0 ++ [(co * b.wP, 2 * n0 + 2)] ++ t1, ?_, ⟨?_, ?_⟩, ?_⟩
  · have : fin β m n0 P.inv P.mt (P.can l2) off msk b i j s co acc =
        pP β m i.cn s co (P.inv i.sig) j.sig P.mt (P.can l2) off msk b.P
          (acc + enc β t0 + (co * b.wP) <<< (β * (2 * n0 + 2))) := by
      rw [fin, fc_eq, ← a1]; rfl
    rw [this, b1, enc_append, enc_append, Nat.shiftLeft_eq]
    simp [enc]; ring
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact (a2 p hp).le
      · rw [List.mem_singleton.mp hp]
    · have := b2 p hp; omega
  · have w1 := (wt_le_sum (2 * n0 + 2) t0).trans a3
    have w2 := (wt_le_sum (2 * n0 + 2) t1).trans b3
    have w3 : wt (2 * n0 + 2) [(co * b.wP, 2 * n0 + 2)] = 0 := by simp [wt]
    have w4 : coef [(co * b.wP, 2 * n0 + 2)] (2 * n0 + 2) = co * b.wP := by simp [coef]
    rw [wt_append, wt_append, coef_append, coef_append, w3, w4, hb.wP]
    have : co * (2 * (b.P.length * 2 ^ m)) = b.P.length * 2 ^ m * co + b.P.length * 2 ^ m * co := by
      ring
    omega
  · have e0 : val (sy (ycx yc n0 K)) [(co * b.wP, 2 * n0 + 2)] = 0 := by
      have : (2 * n0 + 2) / 2 = n0 + 1 := by omega
      simp [val, sy, this, ycx]
    have e1 : val (sy (ycx yc n0 K)) t1 = val (sy yc) t1 := by
      refine val_congr fun p hp => ?_
      have := b2 p hp
      rw [sy, sy, ycx, ite_eq_left (by omega)]
    rw [val_append, val_append, a4, e0, e1, b4, gf_eq c P b hb x (c.b r) hi hj]
    ring

end Cert

end

/-! ### Pairs of orbits -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc (MulAut (FreeGroup (Fin n))) E) {m : ℕ} (P : PermT n m)

/-- contribution of a pair of rows -/
private noncomputable def pr (β m n0 O O2 fac : ℕ) (inv : ℕ → ℕ) (mt : ℕ → ℕ → ℕ) (can off msk :
    ℕ → ℕ)
    (b : Blk) (i j : RowD) (acc : ℕ) : ℕ :=
  dotA O2 i.L j.L 0 0 fun s1 s2 =>
    Bool.rec
      (fin β m n0 inv mt can off msk b i j 1 (Nat.mul fac (Nat.sub (Nat.mul O s2) s1)) acc)
      (fin β m n0 inv mt can off msk b i j 0 (Nat.mul fac (Nat.sub s1 (Nat.mul O s2))) acc)
      (Nat.ble (Nat.mul O s2) s1)

private lemma pr_spec (hW : ∀ w ∈ W n, c.b w = 0) {x : E} {r : MulAut (FreeGroup (Fin n))} {l2 : ℕ}
    (hl2 : l2 ≤ m) (hr : Sup l2 r) {yc : ℕ → ℝ} {n0 : ℕ} {off msk : ℕ → ℕ}
    (hc : CellsOK c P x (c.b r) yc n0 l2 off msk) (β : ℕ) {O O2 : ℕ} (hO : O2 = O * O) (fac : ℕ)
    {b : Blk} (hb : BlkOK P b) {i j : RowD} (hi : RowGood P b i) (hj : RowGood P b j) (acc : ℕ) :
    ∃ t, pr β m n0 O O2 fac P.inv P.mt (P.can l2) off msk b i j acc = acc + enc β t ∧
      Bal (2 * n0 + 2) t ∧ val (sy (ycx yc n0 (‖x‖ ^ 2 + ‖c.b r‖ ^ 2))) t =
        -2 * fac * (rdot O i.L j.L * gf c P b x (c.b r) i j) := by
  obtain ⟨s1, s2, h1, h2⟩ := dotA_spec hO (fun s1 s2 =>
    (Bool.rec
      (fin β m n0 P.inv P.mt (P.can l2) off msk b i j 1 (Nat.mul fac (Nat.sub (Nat.mul O s2) s1))
          acc)
      (fin β m n0 P.inv P.mt (P.can l2) off msk b i j 0 (Nat.mul fac (Nat.sub s1 (Nat.mul O s2)))
          acc)
      (Nat.ble (Nat.mul O s2) s1) : ℕ)) i.L j.L 0 0
  have h3 : (s1 : ℝ) - O * s2 = rdot O i.L j.L := by rw [h2]; push_cast; ring
  have h4 : pr β m n0 O O2 fac P.inv P.mt (P.can l2) off msk b i j acc = _ := h1
  rw [h4]
  change ∃ t, (Bool.rec
      (fin β m n0 P.inv P.mt (P.can l2) off msk b i j 1 (fac * (O * s2 - s1)) acc)
      (fin β m n0 P.inv P.mt (P.can l2) off msk b i j 0 (fac * (s1 - O * s2)) acc)
      (Nat.ble (O * s2) s1) : ℕ) = _ ∧ _
  cases h5 : Nat.ble (O * s2) s1 with
  | true =>
    have h6 : O * s2 ≤ s1 := Nat.le_of_ble_eq_true h5
    obtain ⟨t, g1, g2, g3⟩ := fin_spec c P hW hl2 hr hc β hb hi hj 0 (fac * (s1 - O * s2))
      (by norm_num) acc
    refine ⟨t, g1, g2, ?_⟩
    rw [g3, ← h3, Nat.cast_mul, Nat.cast_sub h6]
    simp [sgr]; ring
  | false =>
    have h6 : s1 ≤ O * s2 := by
      by_contra hcon
      rw [Nat.ble_eq_true_of_le (not_le.mp hcon).le] at h5
      exact absurd h5 (by simp)
    obtain ⟨t, g1, g2, g3⟩ := fin_spec c P hW hl2 hr hc β hb hi hj 1 (fac * (O * s2 - s1))
      (by norm_num) acc
    refine ⟨t, g1, g2, ?_⟩
    rw [g3, ← h3, Nat.cast_mul, Nat.cast_sub h6]
    simp [sgr]; ring

/-- entry of a list of lists -/
private noncomputable def nthD (l : List (List RowD)) : ℕ → List RowD :=
  List.rec (motive := fun _ => ℕ → List RowD) (fun _ => [])
    (fun a _ ih k => Nat.rec (motive := fun _ => List RowD) a (fun k' _ => ih k') k) l

private lemma nthD_mem {l : List (List RowD)} : ∀ {k : ℕ} {i :
    RowD}, i ∈ nthD l k → ∃ rs ∈ l, i ∈ rs := by
  induction l with
  | nil => intro k i h; exact absurd h (by simp [nthD])
  | cons a l ih =>
    intro k i h
    cases k with
    | zero => exact ⟨a, List.mem_cons_self, h⟩
    | succ k =>
      obtain ⟨rs, h1, h2⟩ := ih (k := k) h
      exact ⟨rs, List.mem_cons_of_mem _ h1, h2⟩

/-- packed coefficients of a pair of orbits -/
private noncomputable def Vf (β m n0 O O2 fac o o2 : ℕ) (inv : ℕ → ℕ) (mt : ℕ → ℕ → ℕ)
    (can off msk : ℕ → ℕ) (bl : List Blk) : ℕ :=
  fo (fun b => fo (fun j => fo (fun i => pr β m n0 O O2 fac inv mt can off msk b i j)
      (nthD b.rows o))
    (nthD b.rows o2)) bl 0

/-- the quadratic form restricted to a pair of orbits -/
private noncomputable def Hq (O : ℕ) (bl : List Blk) (X : ℕ → E) (o o2 : ℕ) : ℝ :=
  (bl.map fun b => ((nthD b.rows o2).map fun j => ((nthD b.rows o).map fun i =>
    rdot O i.L j.L * gf c P b (X o) (X o2) i j).sum).sum).sum

private lemma Vf_spec (hW : ∀ w ∈ W n, c.b w = 0) {X : ℕ → E} {o o2 : ℕ}
    {r : MulAut (FreeGroup (Fin n))} (hXr : X o2 = c.b r) {l2 : ℕ}
    (hl2 : l2 ≤ m) (hr : Sup l2 r) {yc : ℕ → ℝ} {n0 : ℕ} {off msk : ℕ → ℕ}
    (hc : CellsOK c P (X o) (c.b r) yc n0 l2 off msk) (β : ℕ) {O O2 : ℕ} (hO : O2 = O * O) (fac : ℕ)
    {bl : List Blk} (hb : ∀ b ∈ bl, BlkOK P b) :
    ∃ t, Vf β m n0 O O2 fac o o2 P.inv P.mt (P.can l2) off msk bl = enc β t ∧
      Bal (2 * n0 + 2) t ∧ val (sy (ycx yc n0 (‖X o‖ ^ 2 + ‖X o2‖ ^ 2))) t =
        -2 * fac * Hq c P O bl X o o2 := by
  have key := fo_spec (β := β) (D := 2 * n0 + 2)
    (y := sy (ycx yc n0 (‖X o‖ ^ 2 + ‖c.b r‖ ^ 2)))
    (f := fun b => fo (fun j => fo (fun i =>
      pr β m n0 O O2 fac P.inv P.mt (P.can l2) off msk b i j) (nthD b.rows o)) (nthD b.rows o2))
    (v := fun b => ((nthD b.rows o2).map fun j => ((nthD b.rows o).map fun i =>
      -2 * fac * (rdot O i.L j.L * gf c P b (X o) (c.b r) i j)).sum).sum) bl
    (fun b hbm acc => fo_spec _ (fun j hj acc => fo_spec _ (fun i hi acc => by
      obtain ⟨rs, h1, h2⟩ := nthD_mem hi
      obtain ⟨rs', h3, h4⟩ := nthD_mem hj
      exact pr_spec c P hW hl2 hr hc β hO fac (hb b hbm) ((hb b hbm).rows rs h1 i h2)
        ((hb b hbm).rows rs' h3 j h4) acc) acc) acc) 0
  obtain ⟨t, h1, h2, h3⟩ := key
  refine ⟨t, by rw [Vf, h1, zero_add], h2, ?_⟩
  rw [hXr, h3, Hq, hXr]
  simp only [List.sum_map_mul_left]

/-! #### positivity -/

/-- head of a shifted list -/
private def hd (O : ℕ) : List ℕ → ℝ
  | [] => 0
  | a :: _ => (a : ℝ) - O

private lemma rdot_step (O : ℕ) (l l' : List ℕ) :
    rdot O l l' = hd O l * hd O l' + rdot O l.tail l'.tail := by
  cases l with
  | nil => cases l' <;> simp [rdot, hd]
  | cons a l => cases l' <;> simp [rdot, hd]

private lemma rdot_symm (O : ℕ) : ∀ l l' : List ℕ, rdot O l l' = rdot O l' l
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: l' => by rw [rdot, rdot, rdot_symm O l l']; ring

private lemma psd_rows (O : ℕ) (B : E →ₗ[ℝ] E) (hB : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) : ∀ (N : ℕ)
    (l : List (List ℕ × E)), (∀ p ∈ l, p.1.length ≤ N) →
    0 ≤ (l.map fun q => (l.map fun p => rdot O p.1 q.1 * ⟪p.2, B q.2⟫_ℝ).sum).sum := by
  intro N
  induction N with
  | zero =>
    intro l hl
    have : ∀ q ∈ l, (l.map fun p => rdot O p.1 q.1 * ⟪p.2, B q.2⟫_ℝ).sum = 0 := by
      intro q hq
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      have : p.1 = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (hl p hp))
      rw [this]; simp [rdot]
    rw [List.map_congr_left this]; simp
  | succ N ih =>
    intro l hl
    have h1 := ih (l.map fun p => (p.1.tail, p.2)) (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have := hl q hq
      simp only [List.length_tail]; omega)
    have h2 := hB (l.map fun p => hd O p.1 • p.2).sum
    have e1 : ∀ l' : List (List ℕ × E), ∀ z : E, ⟪(l'.map fun p => hd O p.1 • p.2).sum, z⟫_ℝ =
        (l'.map fun p => hd O p.1 * ⟪p.2, z⟫_ℝ).sum := by
      intro l' z
      induction l' with
      | nil => simp
      | cons a l' ih => simp only [List.map_cons, List.sum_cons, inner_add_left,
          real_inner_smul_left, ih]
    have e2 : ∀ l' : List (List ℕ × E), ∀ z : E, ⟪z, B (l'.map fun p => hd O p.1 • p.2).sum⟫_ℝ =
        (l'.map fun p => hd O p.1 * ⟪z, B p.2⟫_ℝ).sum := by
      intro l' z
      induction l' with
      | nil => simp
      | cons a l' ih => simp only [List.map_cons, List.sum_cons, map_add, map_smul, inner_add_right,
          real_inner_smul_right, ih]
    rw [e2] at h2
    simp only [e1] at h2
    have h3 := add_nonneg h2 h1
    refine h3.trans_eq ?_
    simp only [List.map_map, Function.comp_def]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    rw [rdot_step O p.1 q.1]; ring

/-- index pairs `(o, o2)` with `o ≤ o2 < R` -/
private def tri : ℕ → List (ℕ × ℕ)
  | 0 => []
  | R + 1 => tri R ++ ((List.range R).map (fun o => (o, R)) ++ [(R, R)])

private lemma sum_tri (h : ℕ → ℕ → ℝ) (hs : ∀ a b, h a b = h b a) : ∀ R : ℕ,
    ((tri R).map fun p => (if p.1 = p.2 then 1 else 2 : ℝ) * h p.1 p.2).sum =
      ∑ a ∈ Finset.range R, ∑ b ∈ Finset.range R, h a b
  | 0 => by simp [tri]
  | R + 1 => by
    have ih := sum_tri h hs R
    have e1 : (((List.range R).map (fun o => (o, R))).map
        fun p => (if p.1 = p.2 then 1 else 2 : ℝ) * h p.1 p.2).sum =
        2 * ∑ a ∈ Finset.range R, h a R := by
      rw [List.map_map, Finset.sum_range, Finset.mul_sum, ← List.sum_ofFn, List.ofFn_eq_map,
        ← List.map_coe_finRange_eq_range, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      have : a.val ≠ R := a.2.ne
      simp [this]
    rw [tri, List.map_append, List.sum_append, List.map_append, List.sum_append, ih, e1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true, one_mul,
      add_zero,
      Finset.sum_range_succ, Finset.sum_add_distrib]
    have e2 : ∑ b ∈ Finset.range R, h R b = ∑ a ∈ Finset.range R, h a R :=
      Finset.sum_congr rfl fun a _ => hs _ _
    rw [e2]; ring

private lemma sum_flatMap_map {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

private lemma sum_comm_list {α β : Type*} (l : List α) (l' : List β) (f : α → β → ℝ) :
    (l.map fun a => (l'.map fun b => f a b).sum).sum =
      (l'.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

private lemma list_range_sum (f : ℕ → ℝ) (R : ℕ) :
    ((List.range R).map f).sum = ∑ a ∈ Finset.range R, f a := by
  rw [Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
    List.map_map]; rfl

private lemma Hq_symm (O : ℕ) {bl : List Blk} (hb : ∀ b ∈ bl, BlkOK P b) (X : ℕ → E) (o o2 : ℕ) :
    Hq c P O bl X o o2 = Hq c P O bl X o2 o := by
  refine congrArg List.sum (List.map_congr_left fun b hbm => ?_)
  have hB := (hb b hbm).grp.block c P
  have hne : grp P b.P ≠ [] := by
    intro h; exact (hb b hbm).ne (List.map_eq_nil_iff.mp h)
  have key : ∀ (l l' : List RowD) (f f' : RowD → RowD → ℝ), (∀ i j, f i j = f' j i) →
      (l.map fun j => (l'.map fun i => f i j).sum).sum =
        (l'.map fun j => (l.map fun i => f' i j).sum).sum := by
    intro l l' f f' h
    rw [sum_comm_list]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    exact congrArg List.sum (List.map_congr_left fun j _ => h i j)
  refine key _ _ _ _ fun i j => ?_
  rw [rdot_symm, gf, gf, Z_symm c hB hne]

private lemma Hq_nonneg (O : ℕ) {bl : List Blk} (hb : ∀ b ∈ bl, BlkOK P b) (X : ℕ → E) (R : ℕ) :
    0 ≤ ∑ a ∈ Finset.range R, ∑ b ∈ Finset.range R, Hq c P O bl X a b := by
  have h1 : ∀ b ∈ bl, 0 ≤ ((List.range R).map fun o2 => ((List.range R).map fun o =>
      ((nthD b.rows o2).map fun j => ((nthD b.rows o).map fun i =>
        rdot O i.L j.L * gf c P b (X o) (X o2) i j).sum).sum).sum).sum := by
    intro b hbm
    have hB := (hb b hbm).grp.block c P
    have hne : grp P b.P ≠ [] := by
      intro h; exact (hb b hbm).ne (List.map_eq_nil_iff.mp h)
    let l : List (List ℕ × E) := (List.range R).flatMap fun o =>
      (nthD b.rows o).map fun i => (i.L, c.π (P.PA i.sig) (X o))
    obtain ⟨N, hN⟩ : ∃ N, ∀ p ∈ l, p.1.length ≤ N := by
      have : ∀ l : List (List ℕ × E), ∃ N, ∀ p ∈ l, p.1.length ≤ N := by
        intro l
        induction l with
        | nil => exact ⟨0, by simp⟩
        | cons a l ih =>
          obtain ⟨N, hN⟩ := ih
          refine ⟨max a.1.length N, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact le_max_left _ _
          · exact (hN p hp).trans (le_max_right _ _)
      exact this l
    have h2 := psd_rows O _ (Z_nonneg c hB hne) N l hN
    refine h2.trans_eq ?_
    rw [sum_flatMap_map]
    refine congrArg List.sum (List.map_congr_left fun o2 _ => ?_)
    rw [List.map_map]
    have e3 : ∀ q : List ℕ × E, (l.map fun p => rdot O p.1 q.1 *
        ⟪p.2, Z c (ch b.chi) (List.range m) (grp P b.P) q.2⟫_ℝ).sum =
        ((List.range R).map fun o => ((nthD b.rows o).map fun i => rdot O i.L q.1 *
          ⟪c.π (P.PA i.sig) (X o), Z c (ch b.chi) (List.range m) (grp P b.P) q.2⟫_ℝ).sum).sum := by
      intro q
      rw [sum_flatMap_map]
      refine congrArg List.sum (List.map_congr_left fun o _ => ?_)
      rw [List.map_map]; rfl
    simp only [Function.comp_def, e3]
    rw [sum_comm_list]
    rfl
  simp only [← list_range_sum]
  have e : ((List.range R).map fun a => ((List.range R).map fun b => Hq c P O bl X a b).sum).sum =
      (bl.map fun b => ((List.range R).map fun o2 => ((List.range R).map fun o =>
      ((nthD b.rows o2).map fun j => ((nthD b.rows o).map fun i =>
        rdot O i.L j.L * gf c P b (X o) (X o2) i j).sum).sum).sum).sum).sum := by
    unfold Hq
    rw [sum_comm_list]
    have : ∀ o2, ((List.range R).map fun o => (bl.map fun b => ((nthD b.rows o2).map fun j =>
        ((nthD b.rows o).map fun i =>
          rdot O i.L j.L * gf c P b (X o) (X o2) i j).sum).sum).sum).sum =
        (bl.map fun b => ((List.range R).map fun o => ((nthD b.rows o2).map fun j =>
        ((nthD b.rows o).map fun i =>
          rdot O i.L j.L * gf c P b (X o) (X o2) i j).sum).sum).sum).sum :=
      fun o2 => sum_comm_list ..
    simp only [this]
    rw [sum_comm_list]
  rw [e]
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hy
  exact h1 b hbm

end Cert

end

/-! ### Double cosets -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc (MulAut (FreeGroup (Fin n))) E) {m : ℕ}

open scoped Classical in
/-- squared length attached to a class -/
private noncomputable def nrm (m : ℕ) (l : List (FreeGroup (Fin n))) : ℝ :=
  if h : ∃ ψ, Good m ψ l then ‖c.b h.choose‖ ^ 2 else 0

private lemma nrm_nonneg (l : List (FreeGroup (Fin n))) : 0 ≤ nrm c m l := by
  unfold nrm; split_ifs <;> positivity

private lemma nrm_eq (hW : ∀ w ∈ W n, c.b w = 0) (hmn : m ≤ n) {ψ : MulAut (FreeGroup (Fin n))}
    {l : List (FreeGroup (Fin n))} (h : Good m ψ l) (hl : l.length = m) :
    ‖c.b ψ‖ ^ 2 = nrm c m l := by
  have h' : ∃ ψ, Good m ψ l := ⟨ψ, h⟩
  rw [nrm, dite_eq_left h']
  have h1 := good_unique h h'.choose_spec hl hmn
  have h2 : h'.choose = ψ * (ψ⁻¹ * h'.choose) := by group
  rw [h2, b_mul_W c hW _ h1]

private lemma dist_eq (hW : ∀ w ∈ W n, c.b w = 0) (hm : m ≤ 7) (hmn : m ≤ n) {A B w D w' f : ℕ}
    {r r' φ ω : MulAut (FreeGroup (Fin n))} (hr : RepA r A) (hr' : RepA r' B) (hφ : RepW φ w)
    (hω : RepW ω w') (fr : Fix m r) (fr' : Fix m r') (fφ : Fix m φ) (fω : Fix m ω) (mω : ω ∈ W n)
    (h : chk m A B w D w' f = true) : ‖c.b r - c.b (φ * r')‖ ^ 2 = nrm c m (cls n D) := by
  obtain ⟨h1 | h1, h2⟩ := chk_sound hm hr hr' hφ hω fr fr' fφ fω h
  · rw [← nrm_eq c hW hmn h1 h2]
    have e : φ * r' = r * ω * ((r * ω)⁻¹ * (φ * r')) := by group
    conv_lhs => rw [e, c.map_mul, b_mul_W c hW r mω, sub_add_cancel_left, norm_neg,
      LinearIsometryEquiv.norm_map]
  · rw [← nrm_eq c hW hmn h1 h2]
    have e : r = φ * r' * ω * ((φ * r' * ω)⁻¹ * r) := by group
    conv_lhs => rw [e, c.map_mul, b_mul_W c hW (φ * r') mω, add_sub_cancel_left,
      LinearIsometryEquiv.norm_map]

/-- boolean conjunction reduced by the recursor -/
private noncomputable def band (a b : Bool) : Bool := Bool.rec false b a

private lemma band_iff {a b : Bool} : band a b = true ↔ a = true ∧ b = true := by
  cases a <;> simp [band]

/-- boolean disjunction reduced by the recursor -/
private noncomputable def bor (a b : Bool) : Bool := Bool.rec b true a

private lemma bor_iff {a b : Bool} : bor a b = true ↔ a = true ∨ b = true := by
  cases a <;> simp [bor]

/-! cells: class (13 bits), direction (1), permutation (7), signs (5) -/

/-- class of a cell -/
private noncomputable def cCls (x : ℕ) : ℕ := Nat.mod x 8192
/-- direction of a cell -/
private noncomputable def cDir (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x 13) 2
/-- permutation of the witness of a cell -/
private noncomputable def cPerm (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x 14) 128
/-- signs of the witness of a cell -/
private noncomputable def cSgn (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x 21) 32

/-- check of a cell -/
private noncomputable def ckL (m N A B : ℕ) (D pc sm : ℕ → ℕ) (w x : ℕ) : Bool :=
  band (band (Nat.ble (Nat.succ (cPerm x)) N) (Nat.ble (Nat.succ (cSgn x)) (Nat.pow 2 m)))
    (chk m A B w (D (cCls x)) (Nat.xor (pc (cPerm x)) (sm (cSgn x))) (cDir x))

/-- check of all the cells below a node -/
private noncomputable def ck (m N A B lo l2 invc n0 base off : ℕ) (cell D pc sm : ℕ → ℕ) (k : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ w idx => band (Nat.ble (Nat.succ (Nat.add off idx)) n0)
      (ckL m N A B D pc sm w (cell (Nat.add base (Nat.add off idx)))))
    (fun _ ih t mk w idx =>
      Bool.rec
        (band (bor (Nat.ble lo t)
            (Nat.ble (Nat.add (Nat.mul 2 l2) 2) (img invc (Nat.add (Nat.mul 2 t) 2))))
          (ih (Nat.succ t) (Nat.div mk 2) w idx))
        (band (ih (Nat.succ t) (Nat.div mk 2) w (Nat.mul 2 idx))
          (ih (Nat.succ t) (Nat.div mk 2) (Nat.xor w (Nat.shiftLeft 17
            (Nat.mul 8 (Nat.div (img invc (Nat.add (Nat.mul 2 t) 2)) 2))))
                (Nat.succ (Nat.mul 2 idx))))
        (Nat.beq (Nat.mod mk 2) 1)) k

private lemma ck_spec (hW : ∀ w ∈ W n, c.b w = 0) (hm : m ≤ 7) (hmn : m ≤ n)
    {N A B lo l2 invc n0 base off : ℕ} {cell D pc sm : ℕ → ℕ}
    {r r' : MulAut (FreeGroup (Fin n))} (hr : RepA r A) (hr' : RepA r' B) (fr : Fix m r)
    (fr' : Fix m r') (sr : Sup lo r) (sr' : Sup l2 r')
    (hω : ∀ p < N, ∀ s < 2 ^ m, ∃ ω ∈ W n, RepW ω (pc p ^^^ sm s) ∧ Fix m ω)
    (hinv : ∀ t < m, 2 ≤ img invc (2 * t + 2) ∧ img invc (2 * t + 2) < 2 * m + 2) :
    ∀ (k t mk w idx : ℕ) (φ : MulAut (FreeGroup (Fin n))), t + k ≤ m → φ ∈ W n → Fix m φ →
      RepW φ w → img w 0 = 0 → img w 1 = 1 →
      (∀ t < m, ∀ j u : Fin n, j.val = img invc (2 * t + 2) / 2 - 1 → u.val = t →
        φ (of j) = of u ∨ φ (of j) = (of u)⁻¹) →
      ck m N A B lo l2 invc n0 base off cell D pc sm k t mk w idx = true →
      RowOK c (c.b r) (fun i => nrm c m (cls n (D (cCls (cell (base + i)))))) n0 off k t mk idx
        (c.π φ (c.b r')) := by
  intro k
  induction k with
  | zero =>
    intro t mk w idx φ _ mφ fφ hφ _ _ _ h
    obtain ⟨h1, h2⟩ := band_iff.mp h
    obtain ⟨h3, h4⟩ := band_iff.mp h2
    obtain ⟨h5, h6⟩ := band_iff.mp h3
    obtain ⟨ω, mω, rω, fω⟩ := hω _ (Nat.le_of_ble_eq_true h5) _ (Nat.le_of_ble_eq_true h6)
    refine ⟨Nat.le_of_ble_eq_true h1, ?_⟩
    rw [← b_W_mul c hW mφ]
    exact dist_eq c hW hm hmn hr hr' hφ rω fr fr' fφ fω mω h4
  | succ k ih =>
    intro t mk w idx φ htk mφ fφ hφ w0 w1 hinvφ h
    have htm : t < m := by omega
    obtain ⟨d1, d2⟩ := hinv t htm
    set dg := img invc (2 * t + 2) with hdg
    have hj : dg / 2 - 1 < m := by omega
    let j : Fin n := ⟨dg / 2 - 1, hj.trans_le hmn⟩
    let u : Fin n := ⟨t, htm.trans_le hmn⟩
    have hfl := flp_mul mφ (t := t) (j := j) (u := u) rfl (hinvφ t htm j u rfl rfl)
    change (Bool.rec
        (band (bor (Nat.ble lo t) (Nat.ble (2 * l2 + 2) dg))
          (ck m N A B lo l2 invc n0 base off cell D pc sm k (t + 1) (mk / 2) w idx))
        (band (ck m N A B lo l2 invc n0 base off cell D pc sm k (t + 1) (mk / 2) w (2 * idx))
          (ck m N A B lo l2 invc n0 base off cell D pc sm k (t + 1) (mk / 2)
            (w ^^^ (17 <<< (8 * (dg / 2)))) (2 * idx + 1)))
        (Nat.beq (mk % 2) 1) : Bool) = true at h
    rw [RowOK]
    cases h1 : Nat.beq (mk % 2) 1 with
    | true =>
      rw [h1] at h
      obtain ⟨g1, g2⟩ := band_iff.mp h
      rw [ite_eq_left (beq_true h1)]
      refine ⟨ih _ _ _ _ φ (by omega) mφ fφ hφ w0 w1 hinvφ g1, ?_⟩
      have e1 : c.π (flp n t) (c.π φ (c.b r')) = c.π (flp n t * φ) (c.b r') := (c.π_mul _ _ _).symm
      have e2 : (17 <<< (8 * (dg / 2)) : ℕ) = sg (dg / 2 - 1) := by
        change _ = 17 <<< (8 * (dg / 2 - 1) + 8)
        congr 1; omega
      have hj7 : dg / 2 - 1 < 7 := by omega
      rw [e1]
      rw [e2] at g2
      refine ih _ _ _ _ (flp n t * φ) (by omega) ((W n).mul_mem (flp_mem t) mφ) ?_ ?_ ?_ ?_ ?_ g2
      · intro i hi
        rw [MulAut.mul_apply, fφ i hi, flp_of, ite_eq_right (by omega)]
      · rw [hfl]; exact repW_flp hφ hj7 w0 w1
      · rw [img_xor, img_sg _ hj7 0 (by norm_num), w0, ite_eq_right (by omega)]; rfl
      · rw [img_xor, img_sg _ hj7 1 (by norm_num), w1, ite_eq_right (by omega)]; rfl
      · intro t' ht' j' u' hj' hu'
        have h2 : flp n t (of u') = of u' ∨ flp n t (of u') = (of u')⁻¹ := by
          rw [flp_of]; split_ifs
          · right; rfl
          · left; rfl
        rw [MulAut.mul_apply]
        rcases hinvφ t' ht' j' u' hj' hu' with h3 | h3 <;> rw [h3]
        · exact h2
        · rw [_root_.map_inv]
          rcases h2 with h2 | h2 <;> rw [h2] <;> simp
    | false =>
      rw [h1] at h
      obtain ⟨g1, g2⟩ := band_iff.mp h
      rw [ite_eq_right (beq_false h1)]
      refine ⟨?_, ih _ _ _ _ φ (by omega) mφ fφ hφ w0 w1 hinvφ g2⟩
      rcases bor_iff.mp g1 with g3 | g3
      · left
        have g4 : lo ≤ t := Nat.le_of_ble_eq_true g3
        rw [← b_W_mul c hW (flp_mem t), comm_of_fix (flp_mem t) (l := lo) (fun i hi => by
          rw [flp_of, ite_eq_right (by omega)]) sr, b_mul_W c hW _ (flp_mem t)]
      · right
        have g4 : 2 * l2 + 2 ≤ dg := Nat.le_of_ble_eq_true g3
        have e1 : c.π (flp n t) (c.π φ (c.b r')) = c.π (flp n t * φ) (c.b r') :=
          (c.π_mul _ _ _).symm
        rw [e1, hfl, c.π_mul, ← b_W_mul c hW (flp_mem _), comm_of_fix (flp_mem _) (l := l2)
          (fun i hi => by
            have : i.val ≠ j.val := by change i.val ≠ dg / 2 - 1; omega
            rw [flp_of, ite_eq_right this]) sr', b_mul_W c hW _ (flp_mem _)]

end Cert

end

/-! ### Automorphisms from tables -/

section

namespace Cert
open FreeGroup Nielsen
variable {n : ℕ} {m : ℕ}

/-- image of a word under a table -/
private noncomputable def appA (A fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ s => s)
    (fun _ ih x s => Bool.rec (ih (Nat.div x 16) (pushV 4 (slot A (Nat.mod x 16)) s)) s
      (Nat.beq x 0)) fuel

/-- all letters of a word are `≥ 2` and `< M` -/
private noncomputable def okw (M fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun x => Nat.beq x 0)
    (fun _ ih x => Bool.rec (band (band (Nat.ble 2 (Nat.mod x 16))
        (Nat.ble (Nat.succ (Nat.mod x 16)) M))
      (ih (Nat.div x 16))) true (Nat.beq x 0)) fuel

/-- one-way slot check that `A` is supported on the first `l` generators (signed-letter indices
`< 2 * l + 2`) and left-inverts `A'` (does not itself validate `A'` as the full inverse table) -/
private noncomputable def validA (l A A' : ℕ) : Bool :=
  (List.range 16).all fun c =>
    (pushV 4 (slot A (c ^^^ 1)) (pushV 4 (slot A c) 0) == 0) &&
      (if c < 2 then slot A c == 0 else
        (appA A 4 (slot A' c) 0 == c) &&
          (if c < 2 * l + 2 then okw (2 * l + 2) 4 (slot A c) else slot A c == c))

/-- the endomorphism with table `A` -/
private noncomputable def homA (n l A : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i => if i.val < l then wv n 4 (slot A (2 * i.val + 2)) else of i

private lemma homA_of (l A : ℕ) (i : Fin n) :
    homA n l A (of i) = if i.val < l then wv n 4 (slot A (2 * i.val + 2)) else of i := by
  simp [homA]

private lemma validA_iff {l A A' : ℕ} (h : validA l A A' = true) (c : ℕ) (hc : c < 16) :
    wv n 4 (slot A (c ^^^ 1)) = (wv n 4 (slot A c))⁻¹ ∧ (c < 2 → slot A c = 0) ∧
      (2 ≤ c → appA A 4 (slot A' c) 0 = c) ∧
      (2 ≤ c → c < 2 * l + 2 → okw (2 * l + 2) 4 (slot A c) = true) ∧
      (2 * l + 2 ≤ c → slot A c = c) := by
  have := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  rw [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨?_, fun h3 => ?_, fun h3 => ?_, fun h3 h4 => ?_, fun h3 => ?_⟩
  · have := congrArg (ev n) h1
    rw [ev_pushV, ev_pushV, ev_zero, one_mul] at this
    exact eq_inv_of_mul_eq_one_right this
  · rw [ite_eq_left h3, beq_iff_eq] at h2; exact h2
  · rw [ite_eq_right (by omega), Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1
  · rw [ite_eq_right (by omega), ite_eq_left h4, Bool.and_eq_true] at h2; exact h2.2
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), Bool.and_eq_true, beq_iff_eq,
      beq_iff_eq] at h2; exact h2.2

private lemma wv_letter {c : ℕ} (hc : c < 16) : wv n 4 c = L n c := by
  rw [wv]
  split_ifs with h
  · rw [h, L_zero]
  · have e1 : c % 16 = c := Nat.mod_eq_of_lt hc
    have e2 : c / 16 = 0 := Nat.div_eq_of_lt hc
    rw [e1, e2]; simp [wv]

private lemma homA_L {l A A' : ℕ} (hn : l ≤ n) (h : validA l A A' = true) (c : ℕ)
    (hc : c < 16) : homA n l A (L n c) = wv n 4 (slot A c) := by
  obtain ⟨h1, h2, -, -, h5⟩ := validA_iff (n := n) h c hc
  rcases lt_or_ge c 2 with h6 | h6
  · rw [L_ge (by omega), _root_.map_one, h2 h6]; simp [wv]
  by_cases h7 : c / 2 - 1 < n
  · have hgen := homA_of l A (⟨c / 2 - 1, h7⟩ : Fin n)
    rw [L_lt h6 h7]
    rcases Nat.mod_two_eq_zero_or_one c with h8 | h8
    · rw [ite_eq_left h8, hgen]
      have e : 2 * (c / 2 - 1) + 2 = c := by omega
      change (if c / 2 - 1 < l then wv n 4 (slot A (2 * (c / 2 - 1) + 2)) else _) = _
      rw [e]
      split_ifs with h9
      · rfl
      · rw [h5 (by omega), wv_letter hc, L_lt h6 h7, ite_eq_left h8]
    · rw [ite_eq_right (by omega), _root_.map_inv, hgen]
      have e : 2 * (c / 2 - 1) + 2 = c ^^^ 1 := by
        have h1 := xor_one_div c
        have h2 := xor_one_mod c
        omega
      change (if c / 2 - 1 < l then wv n 4 (slot A (2 * (c / 2 - 1) + 2)) else _)⁻¹ = _
      rw [e]
      split_ifs with h9
      · rw [h1, inv_inv]
      · rw [h5 (by omega), wv_letter hc, L_lt h6 h7, ite_eq_right (by omega)]
  · rw [L_ge (by omega), _root_.map_one, h5 (by omega), wv_letter hc, L_ge (by omega)]

private lemma ev_appA {l A A' : ℕ} (hn : l ≤ n) (h : validA l A A' = true) :
    ∀ (k x s : ℕ), ev n (appA A k x s) = ev n s * homA n l A (wv n k x) := by
  intro k
  induction k with
  | zero => intro x s; simp [appA, wv]
  | succ k ih =>
    intro x s
    change ev n (Bool.rec (appA A k (Nat.div x 16) (pushV 4 (slot A (Nat.mod x 16)) s)) s
      (Nat.beq x 0)) = _
    cases h0 : Nat.beq x 0 with
    | true => rw [wv, ite_eq_left (beq_true h0)]; simp
    | false =>
      rw [wv, ite_eq_right (beq_false h0)]
      change ev n (appA A k (x / 16) (pushV 4 (slot A (x % 16)) s)) = _
      rw [ih, ev_pushV, _root_.map_mul, homA_L hn h _ (Nat.mod_lt _ (by norm_num)), mul_assoc]

private lemma ev_letter {c : ℕ} (hc : c < 16) : ev n c = L n c := by
  rw [ev_step]
  have e1 : c % 16 = c := Nat.mod_eq_of_lt hc
  have e2 : c / 16 = 0 := Nat.div_eq_of_lt hc
  rw [e1, e2, ev_zero, one_mul]

private lemma homA_comp {l A A' : ℕ} (hl : l ≤ 7) (hn : l ≤ n) (h : validA l A A' = true) :
    (homA n l A).comp (homA n l A') = MonoidHom.id _ := by
  ext i
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, homA_of]
  split_ifs with hi
  · obtain ⟨-, -, h3, -, -⟩ := validA_iff (n := n) h (2 * i.val + 2) (by omega)
    have := ev_appA hn h 4 (slot A' (2 * i.val + 2)) 0
    rw [h3 (by omega), ev_letter (by omega), L_gen, ev_zero, one_mul] at this
    exact this.symm
  · rw [homA_of, ite_eq_right hi]

private lemma okw_fix {l : ℕ} {κ : MulAut (FreeGroup (Fin n))}
    (h : ∀ j : Fin n, j.val < l → κ (of j) = of j) : ∀ (k x : ℕ), okw (2 * l + 2) k x = true →
      κ (wv n k x) = wv n k x := by
  intro k
  induction k with
  | zero => intro x _; simp [wv]
  | succ k ih =>
    intro x hx
    change (Bool.rec (band (band (Nat.ble 2 (Nat.mod x 16))
      (Nat.ble (Nat.succ (Nat.mod x 16)) (2 * l + 2))) (okw (2 * l + 2) k (Nat.div x 16))) true
        (Nat.beq x 0) : Bool) = true at hx
    cases h0 : Nat.beq x 0 with
    | true => rw [wv, ite_eq_left (beq_true h0), _root_.map_one]
    | false =>
      rw [h0] at hx
      obtain ⟨g1, g2⟩ := band_iff.mp hx
      obtain ⟨g3, g4⟩ := band_iff.mp g1
      have g3' : 2 ≤ x % 16 := Nat.le_of_ble_eq_true g3
      have g4' : x % 16 < 2 * l + 2 := Nat.le_of_ble_eq_true g4
      have g2' : okw (2 * l + 2) k (x / 16) = true := g2
      rw [wv, ite_eq_right (beq_false h0), _root_.map_mul, ih _ g2']
      congr 1
      by_cases h7 : (x % 16) / 2 - 1 < n
      · rw [L_lt g3' h7]
        have := h ⟨_, h7⟩ (by change (x % 16) / 2 - 1 < l; omega)
        split_ifs
        · exact this
        · rw [_root_.map_inv, this]
      · rw [L_ge (by omega), _root_.map_one]

/-- a valid table defines an automorphism -/
private lemma exists_repA {l A A' : ℕ} (hl : l ≤ 7) (hn : l ≤ n) (h : validA l A A' = true)
    (h' : validA l A' A = true) : ∃ r : MulAut (FreeGroup (Fin n)), RepA r A ∧ Sup l r := by
  let r : MulAut (FreeGroup (Fin n)) := MonoidHom.toMulEquiv (homA n l A) (homA n l A')
    (homA_comp hl hn h') (homA_comp hl hn h)
  have hr : ∀ i, r (of i) = homA n l A (of i) := fun i => rfl
  refine ⟨r, fun c hc => homA_L hn h c hc, fun i hi => ?_, fun κ hκ i hi => ?_⟩
  · rw [hr, homA_of, ite_eq_right (by omega)]
  · obtain ⟨-, -, -, h4, -⟩ := validA_iff (n := n) h (2 * i.val + 2) (by omega)
    rw [hr, homA_of, ite_eq_left hi]
    exact okw_fix hκ 4 _ (h4 (by omega) (by omega))

/-! #### permutation tables -/

/-- index of an image -/
private noncomputable def sgm (pc : ℕ → ℕ) (q j : ℕ) : ℕ := img (pc q) (2 * j + 2) / 2 - 1

/-- conditions on the permutation tables -/
private structure PTab (m N : ℕ) (pc inv : ℕ → ℕ) (mt can : ℕ → ℕ → ℕ) : Prop where
  valid : ∀ q < N, validW m (pc q) (pc (inv q)) = true
  even : ∀ q < N, ∀ j < m, img (pc q) (2 * j + 2) % 2 = 0
  inv_lt : ∀ q < N, inv q < N
  mt_lt : ∀ a < N, ∀ b < N, mt a b < N
  mt_spec : ∀ a < N, ∀ b < N, ∀ j < m, sgm pc (mt a b) j = sgm pc a (sgm pc b j)
  can_lt : ∀ l ≤ m, ∀ a < N, can l a < N
  can_spec : ∀ l ≤ m, ∀ a < N, ∀ j < l, sgm pc (can l a) j = sgm pc a j

open scoped Classical in
/-- chosen representative in `W n` realizing `w` and fixing generators of index `≥ m` if one
exists, else `1` -/
private noncomputable def paut (n m : ℕ) (w : ℕ) : MulAut (FreeGroup (Fin n)) :=
  if h : ∃ φ ∈ W n, RepW φ w ∧ Fix m φ then h.choose else 1

variable {N : ℕ} {pc inv : ℕ → ℕ} {mt can : ℕ → ℕ → ℕ}

private lemma paut_spec (hm : m ≤ 7) (hn : m ≤ n) (h : PTab m N pc inv mt can) {q : ℕ} (hq :
    q < N) :
    paut n m (pc q) ∈ W n ∧ RepW (paut n m (pc q)) (pc q) ∧ Fix m (paut n m (pc q)) := by
  obtain ⟨φ, h1, h2, -, h4⟩ := exists_repW hm hn (h.valid q hq)
  have h' : ∃ φ ∈ W n, RepW φ (pc q) ∧ Fix m φ := ⟨φ, h1, h2, h4⟩
  rw [paut, dite_eq_left h']
  exact h'.choose_spec

private lemma sgm_lt (hm : m ≤ 7) (h : PTab m N pc inv mt can) {q : ℕ} (hq : q < N) {j : ℕ} (hj :
    j < m) :
    sgm pc q j < m ∧ img (pc q) (2 * j + 2) = 2 * sgm pc q j + 2 := by
  obtain ⟨-, -, -, -, h5⟩ := validW_iff (h.valid q hq) (2 * j + 2) (by omega)
  have h6 := h5 (by omega) (by omega)
  have h7 := h.even q hq j hj
  unfold sgm; omega

attribute [local irreducible] sgm in
private lemma paut_of (hm : m ≤ 7) (hn : m ≤ n) (h : PTab m N pc inv mt can) {q : ℕ} (hq : q < N)
    {i j : Fin n} (hi : i.val < m) (hj : j.val = sgm pc q i.val) :
    paut n m (pc q) (of i) = of j := by
  obtain ⟨-, h2, -⟩ := paut_spec hm hn h hq
  rw [← L_gen i, h2 _ (by omega), (sgm_lt hm h hq hi).2, ← hj, L_gen]

attribute [local irreducible] sgm in
private lemma paut_mul (hm : m ≤ 7) (hn : m ≤ n) (h : PTab m N pc inv mt can) {a b : ℕ} (ha : a < N)
    (hb : b < N) : paut n m (pc (mt a b)) = paut n m (pc a) * paut n m (pc b) := by
  refine mulAut_ext fun i => ?_
  rcases lt_or_ge i.val m with hi | hi
  · have h1 := (sgm_lt hm h hb hi).1
    have h2 := (sgm_lt hm h ha h1).1
    have h3 := h.mt_spec a ha b hb i.val hi
    generalize e1 : sgm pc b i.val = u at h1 h2 h3
    generalize e2 : sgm pc a u = v at h2 h3
    rw [MulAut.mul_apply, paut_of hm hn h hb hi (j := ⟨u, h1.trans_le hn⟩) e1.symm,
      paut_of hm hn h ha h1 (j := ⟨v, h2.trans_le hn⟩) e2.symm]
    exact paut_of hm hn h (h.mt_lt a ha b hb) hi h3.symm
  · rw [MulAut.mul_apply, (paut_spec hm hn h hb).2.2 i hi, (paut_spec hm hn h ha).2.2 i hi,
      (paut_spec hm hn h (h.mt_lt a ha b hb)).2.2 i hi]

private lemma paut_inv (hm : m ≤ 7) (hn : m ≤ n) (h : PTab m N pc inv mt can) {a : ℕ} (ha : a < N) :
    paut n m (pc (inv a)) = (paut n m (pc a))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  refine mulAut_ext fun i => ?_
  rw [MulAut.mul_apply, MulAut.one_apply]
  rcases lt_or_ge i.val m with hi | hi
  · obtain ⟨h1, -⟩ := validW_iff (h.valid a ha) (2 * i.val + 2) (by omega)
    have h3 := (paut_spec hm hn h ha).2.1 (2 * i.val + 2) (by omega)
    rw [L_gen] at h3
    rw [h3, (paut_spec hm hn h (h.inv_lt a ha)).2.1 _ (img_lt _ _), h1, L_gen]
  · rw [(paut_spec hm hn h ha).2.2 i hi, (paut_spec hm hn h (h.inv_lt a ha)).2.2 i hi]

attribute [local irreducible] sgm in
private lemma paut_can (hm : m ≤ 7) (hn : m ≤ n) (h : PTab m N pc inv mt can) {l : ℕ} (hl : l ≤ m)
    {a : ℕ}
    (ha : a < N) (i : Fin n) (hi : i.val < l) :
    paut n m (pc (can l a)) (of i) = paut n m (pc a) (of i) := by
  have h1 := (sgm_lt hm h ha (hi.trans_le hl)).1
  have h3 := h.can_spec l hl a ha i.val hi
  generalize e1 : sgm pc a i.val = u at h1 h3
  rw [paut_of hm hn h ha (hi.trans_le hl) (j := ⟨u, h1.trans_le hn⟩) e1.symm]
  exact paut_of hm hn h (h.can_lt l hl a ha) (hi.trans_le hl) h3.symm

/-- indexed family of permutation tables built from `PTab` -/
private noncomputable def permT (hm : m ≤ 7) (hn : m ≤ n) (h : PTab m N pc inv mt can) :
    PermT n m where
  N := N
  PA q := paut n m (pc q)
  inv := inv
  mt := mt
  can := can
  sig := sgm pc
  hmn := hn
  memW q hq := (paut_spec hm hn h hq).1
  sig_lt q hq j hj := (sgm_lt hm h hq hj).1
  sig_inj q hq i hi j hj hij := by
    obtain ⟨h1, -⟩ := validW_iff (h.valid q hq) (2 * i + 2) (by omega)
    obtain ⟨h2, -⟩ := validW_iff (h.valid q hq) (2 * j + 2) (by omega)
    rw [(sgm_lt hm h hq hi).2] at h1
    rw [(sgm_lt hm h hq hj).2, ← hij, h1] at h2
    omega
  sig_spec q hq i j hi hj := paut_of hm hn h hq hi hj
  fix q hq := (paut_spec hm hn h hq).2.2
  mt_lt := h.mt_lt
  mt_spec _ ha _ hb := paut_mul hm hn h ha hb
  inv_lt := h.inv_lt
  inv_spec _ ha := paut_inv hm hn h ha
  can_lt := h.can_lt
  can_spec _ hl _ ha i hi := paut_can hm hn h hl ha i hi

end Cert

end

/-! ### Accumulating the linear form -/

section

namespace Cert

/-- digit -/
private noncomputable def dig (β V d : ℕ) : ℕ := Nat.mod (Nat.shiftRight V (Nat.mul β d))
    (Nat.pow 2 β)

private lemma dig_eq (β V d : ℕ) : dig β V d = V / 2 ^ (β * d) % 2 ^ β := by
  change (V >>> (β * d)) % 2 ^ β = _
  rw [Nat.shiftRight_eq_div_pow]

private lemma dig_lt (β V d : ℕ) : dig β V d < 2 ^ β := by
  rw [dig_eq]; exact Nat.mod_lt _ (by positivity)

/-- add a positive difference at a position -/
private noncomputable def ad (βg a b k acc : ℕ) : ℕ :=
  Bool.rec (Nat.add acc (Nat.shiftLeft (Nat.sub a b) (Nat.mul βg k))) acc (Nat.ble a b)

private lemma ad_spec (βg a b k acc : ℕ) : ad βg a b k acc = acc + enc βg [(a - b, k)] := by
  unfold ad
  cases h : Nat.ble a b with
  | true =>
    have : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_ble_eq_true h)
    simp [enc, this]
  | false =>
    change acc + (a - b) <<< (βg * k) = _
    rw [Nat.shiftLeft_eq]; simp [enc]

private lemma sub_cast (a b : ℕ) : ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = a - b := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp

/-- pass over the cells of a pair of orbits; `σ = 0` for the positive and `1` for the negative
differences -/
private noncomputable def st (β βg V base u v : ℕ) (cc : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ ih i acc => ih (Nat.succ i)
      (ad βg (dig β V (Nat.add (Nat.mul 2 i) u)) (dig β V (Nat.add (Nat.mul 2 i) v))
        (cc (Nat.add base i)) acc)) k

private lemma st_spec (β βg V base u v : ℕ) (cc : ℕ → ℕ) (NC : ℕ) (y : ℕ → ℝ) : ∀ (k i acc : ℕ),
    (∀ j < i + k, cc (base + j) < NC) →
    ∃ t, st β βg V base u v cc k i acc = acc + enc βg t ∧ (∀ p ∈ t, p.2 < NC) ∧
      (t.map Prod.fst).sum ≤ k * 2 ^ β ∧ val y t = ∑ j ∈ Finset.range k,
        ((dig β V (2 * (i + j) + u) - dig β V (2 * (i + j) + v) : ℕ) : ℝ) *
          y (cc (base + (i + j))) := by
  intro k
  induction k with
  | zero => intro i acc _; exact ⟨[], by simp [st, enc], by simp, by simp, by simp [val]⟩
  | succ k ih =>
    intro i acc h
    obtain ⟨t, h1, h2, h3, h4⟩ := ih (i + 1) (ad βg (dig β V (2 * i + u)) (dig β V (2 * i + v))
        (cc (base + i)) acc) (fun j hj => h j (by omega))
    refine ⟨[(dig β V (2 * i + u) - dig β V (2 * i + v), cc (base + i))] ++ t, ?_, ?_, ?_, ?_⟩
    · refine h1.trans ?_
      rw [ad_spec, enc_append, add_assoc]
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · rw [List.mem_singleton.mp hp]; exact h i (by omega)
      · exact h2 p hp
    · rw [List.map_append, List.sum_append]
      have : dig β V (2 * i + u) - dig β V (2 * i + v) ≤ 2 ^ β :=
        (Nat.sub_le _ _).trans (dig_lt _ _ _).le
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      calc _ ≤ 2 ^ β + k * 2 ^ β := add_le_add this h3
        _ = _ := by ring
    · rw [val_append, h4, Finset.sum_range_succ' _ k]
      simp only [val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show i + 1 + j = i + (j + 1) by ring]

/-- whole contribution of a pair of orbits to one accumulator -/
private noncomputable def gr (β βg NC V base n0 ko ko2 u v : ℕ) (cc : ℕ → ℕ) (acc : ℕ) : ℕ :=
  Nat.add
    (ad βg (dig β V (Nat.add (Nat.mul 2 n0) v)) (dig β V (Nat.add (Nat.mul 2 n0) u)) ko
      (ad βg (dig β V (Nat.add (Nat.mul 2 n0) v)) (dig β V (Nat.add (Nat.mul 2 n0) u)) ko2
        (st β βg V base u v cc n0 0 acc)))
    (Nat.shiftLeft (Nat.mul (Nat.add n0 2) (Nat.pow 2 β)) (Nat.mul βg NC))

private lemma gr_spec (β βg NC V base n0 ko ko2 u v : ℕ) (cc : ℕ → ℕ) (y : ℕ → ℝ) (hy : y NC = 0)
    (hko : ko < NC) (hko2 : ko2 < NC) (hcc : ∀ j < n0, cc (base + j) < NC) (acc : ℕ) :
    ∃ t, gr β βg NC V base n0 ko ko2 u v cc acc = acc + enc βg t ∧ Bal NC t ∧
      val y t = ∑ j ∈ Finset.range n0, ((dig β V (2 * j + u) - dig β V (2 * j + v) : ℕ) : ℝ) *
          y (cc (base + j)) +
        ((dig β V (2 * n0 + v) - dig β V (2 * n0 + u) : ℕ) : ℝ) * (y ko + y ko2) := by
  obtain ⟨t, h1, h2, h3, h4⟩ := st_spec β βg V base u v cc NC y n0 0 acc (by simpa using hcc)
  set a := dig β V (2 * n0 + v) - dig β V (2 * n0 + u) with ha
  have ha' : a ≤ 2 ^ β := (Nat.sub_le _ _).trans (dig_lt _ _ _).le
  refine ⟨t ++ [(a, ko2)] ++ [(a, ko)] ++ [((n0 + 2) * 2 ^ β, NC)], ?_, ⟨?_, ?_⟩, ?_⟩
  · have : gr β βg NC V base n0 ko ko2 u v cc acc =
        ad βg (dig β V (2 * n0 + v)) (dig β V (2 * n0 + u)) ko
          (ad βg (dig β V (2 * n0 + v)) (dig β V (2 * n0 + u)) ko2
            (st β βg V base u v cc n0 0 acc)) + ((n0 + 2) * 2 ^ β) <<< (βg * NC) := rfl
    rw [this, ad_spec, ad_spec, h1, enc_append, enc_append, enc_append, Nat.shiftLeft_eq, ← ha]
    simp [enc]; ring
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with ((hp | rfl) | rfl) | rfl
    · exact (h2 p hp).le
    · exact hko2.le
    · exact hko.le
    · exact le_rfl
  · have w1 := (wt_le_sum NC t).trans h3
    simp only [wt_append, coef_append]
    have e1 : wt NC [(a, ko2)] = a := by simp [wt, hko2]
    have e2 : wt NC [(a, ko)] = a := by simp [wt, hko]
    have e3 : wt NC [((n0 + 2) * 2 ^ β, NC)] = 0 := by simp [wt]
    have e4 : coef [((n0 + 2) * 2 ^ β, NC)] NC = (n0 + 2) * 2 ^ β := by simp [coef]
    rw [e1, e2, e3, e4]
    have : (n0 + 2) * 2 ^ β = n0 * 2 ^ β + 2 ^ β + 2 ^ β := by ring
    omega
  · rw [val_append, val_append, val_append, h4]
    simp only [val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hy, zero_add]
    ring

private lemma sum_pairs (f : ℕ → ℝ) (M : ℕ) : ∑ d ∈ Finset.range (2 * M), f d =
    ∑ i ∈ Finset.range M, (f (2 * i) + f (2 * i + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

/-- value of a packed number in terms of its digits -/
private lemma val_digits {β n0 : ℕ} {t : List (ℕ × ℕ)} (h : Bal (2 * n0 + 2) t)
    (hN : enc β t / 2 ^ (β * (2 * n0 + 2)) < 2 ^ β) (yc : ℕ → ℝ) (K : ℝ) :
    val (sy (ycx yc n0 K)) t = ∑ i ∈ Finset.range n0,
      ((dig β (enc β t) (2 * i) : ℝ) - dig β (enc β t) (2 * i + 1)) * yc i -
        ((dig β (enc β t) (2 * n0) : ℝ) - dig β (enc β t) (2 * n0 + 1)) * K := by
  have h1 : ∀ p ∈ t, p.2 < 2 * n0 + 2 + 1 := fun p hp => Nat.lt_succ_of_le (h.1 p hp)
  have h2 : ∀ d < 2 * n0 + 2, (coef t d : ℝ) = dig β (enc β t) d := fun d hd => by
    rw [dig_eq, coef_eq h hN hd]
  have e0 : sy (ycx yc n0 K) (2 * n0 + 2) = 0 := by
    have : (2 * n0 + 2) / 2 = n0 + 1 := by omega
    simp [sy, this, ycx]
  rw [val_eq _ h1, Finset.sum_range_succ, e0, mul_zero, add_zero,
    show 2 * n0 + 2 = 2 * (n0 + 1) by ring, sum_pairs, Finset.sum_range_succ]
  have e1 : ∀ i, sy (ycx yc n0 K) (2 * i) = ycx yc n0 K i := fun i => by
    have : 2 * i / 2 = i := by omega
    simp [sy, sgr, this]
  have e2 : ∀ i, sy (ycx yc n0 K) (2 * i + 1) = -ycx yc n0 K i := fun i => by
    have h1 : (2 * i + 1) / 2 = i := by omega
    have h2 : (2 * i + 1) % 2 = 1 := by omega
    simp [sy, sgr, h1, h2]
  rw [h2 _ (by omega), h2 _ (by omega), e1, e2]
  have e3 : ycx yc n0 K n0 = -K := by simp [ycx]
  rw [e3]
  have e4 : ∀ i ∈ Finset.range n0, (coef t (2 * i) : ℝ) * sy (ycx yc n0 K) (2 * i) +
      coef t (2 * i + 1) * sy (ycx yc n0 K) (2 * i + 1) =
      ((dig β (enc β t) (2 * i) : ℝ) - dig β (enc β t) (2 * i + 1)) * yc i := by
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h2 _ (by omega), h2 _ (by omega), e1, e2, ycx, ite_eq_left this]; ring
  rw [Finset.sum_congr rfl e4]; ring

/-- total loss of the negative coefficients, except at `ks` -/
private noncomputable def ls (βg Pa Na ks : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun j ih acc => ih (Bool.rec
      (Nat.add acc (Nat.sub (dig βg Na j) (dig βg Pa j))) acc (Nat.beq j ks))) k

private lemma ls_spec (βg Pa Na ks : ℕ) : ∀ (k acc : ℕ), ls βg Pa Na ks k acc =
    acc + ∑ j ∈ Finset.range k, if j = ks then 0 else dig βg Na j - dig βg Pa j := by
  intro k
  induction k with
  | zero => intro acc; simp [ls]
  | succ k ih =>
    intro acc
    have : ls βg Pa Na ks (k + 1) acc = ls βg Pa Na ks k (Bool.rec
      (Nat.add acc (Nat.sub (dig βg Na k) (dig βg Pa k))) acc (Nat.beq k ks)) := rfl
    rw [this, ih, Finset.sum_range_succ]
    cases h : Nat.beq k ks with
    | true => rw [ite_eq_left (beq_true h)]; ring
    | false =>
      rw [ite_eq_right (beq_false h)]
      change acc + (dig βg Na k - dig βg Pa k) + _ = _
      ring

/-- final comparison -/
private noncomputable def fi (βg NC ks lam Pa Na : ℕ) : Bool :=
  band (band (Nat.ble (Nat.succ (Nat.shiftRight Pa (Nat.mul βg NC))) (Nat.pow 2 βg))
      (Nat.ble (Nat.succ (Nat.shiftRight Na (Nat.mul βg NC))) (Nat.pow 2 βg)))
    (Nat.ble (Nat.add (Nat.add (dig βg Na ks) lam) (Nat.mul 36 (ls βg Pa Na ks NC 0)))
      (dig βg Pa ks))

private lemma fi_spec {βg NC ks lam Pa Na : ℕ} (h : fi βg NC ks lam Pa Na = true) {tP tN :
    List (ℕ × ℕ)}
    (hP : Pa = enc βg tP) (hN : Na = enc βg tN) (bP : Bal NC tP) (bN : Bal NC tN) (hks : ks < NC)
    {y : ℕ → ℝ} (y0 : ∀ k, 0 ≤ y k) (y1 : ∀ k < NC, y k ≤ 36 * y ks) (yN : y NC = 0) :
    lam * y ks ≤ val y tP - val y tN := by
  obtain ⟨h1, h2⟩ := band_iff.mp h
  obtain ⟨h3, h4⟩ := band_iff.mp h1
  have h5 : dig βg Na ks + lam + 36 * ls βg Pa Na ks NC 0 ≤ dig βg Pa ks := Nat.le_of_ble_eq_true h2
  have h3' : Pa >>> (βg * NC) < 2 ^ βg := Nat.le_of_ble_eq_true h3
  have h4' : Na >>> (βg * NC) < 2 ^ βg := Nat.le_of_ble_eq_true h4
  rw [Nat.shiftRight_eq_div_pow] at h3' h4'
  have cP : ∀ d < NC, (coef tP d : ℝ) = dig βg Pa d := fun d hd => by
    rw [dig_eq, hP, coef_eq bP (hP ▸ h3') hd]
  have cN : ∀ d < NC, (coef tN d : ℝ) = dig βg Na d := fun d hd => by
    rw [dig_eq, hN, coef_eq bN (hN ▸ h4') hd]
  rw [val_eq y (D := NC + 1) (fun p hp => Nat.lt_succ_of_le (bP.1 p hp)),
    val_eq y (D := NC + 1) (fun p hp => Nat.lt_succ_of_le (bN.1 p hp)), Finset.sum_range_succ,
    Finset.sum_range_succ, yN, mul_zero, mul_zero, add_zero, add_zero, ← Finset.sum_sub_distrib]
  rw [ls_spec, zero_add] at h5
  have h6 : ((dig βg Na ks : ℝ) + lam + 36 * ∑ j ∈ Finset.range NC,
      (if j = ks then 0 else ((dig βg Na j - dig βg Pa j : ℕ) : ℝ))) ≤ dig βg Pa ks := by
    have := (Nat.cast_le (α := ℝ)).mpr h5
    push_cast at this
    exact this
  have h7 : ∀ j ∈ Finset.range NC, (if j = ks then ((dig βg Pa ks :
    ℝ) - dig βg Na ks) * y ks else 0) -
      (if j = ks then 0 else ((dig βg Na j - dig βg Pa j : ℕ) : ℝ)) * (36 * y ks) ≤
        (coef tP j : ℝ) * y j - coef tN j * y j := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [cP j hj', cN j hj']
    split_ifs with h8
    · subst h8; linarith
    · have e := sub_cast (dig βg Pa j) (dig βg Na j)
      have g1 : (0 : ℝ) ≤ ((dig βg Pa j - dig βg Na j : ℕ) : ℝ) * y j :=
        mul_nonneg (Nat.cast_nonneg _) (y0 j)
      have g2 : ((dig βg Na j - dig βg Pa j : ℕ) : ℝ) * y j ≤
          ((dig βg Na j - dig βg Pa j : ℕ) : ℝ) * (36 * y ks) :=
        mul_le_mul_of_nonneg_left (y1 j hj') (Nat.cast_nonneg _)
      have g3 : (dig βg Pa j : ℝ) * y j - dig βg Na j * y j =
        ((dig βg Pa j - dig βg Na j : ℕ) : ℝ) * y j - ((dig βg Na j - dig βg Pa j : ℕ) :
            ℝ) * y j := by
        rw [← sub_mul, ← e, sub_mul]
      rw [g3]; linarith
  refine le_trans ?_ (Finset.sum_le_sum h7)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range NC) ks,
    ite_eq_left (Finset.mem_range.mpr hks), ← Finset.sum_mul]
  nlinarith [y0 ks, mul_le_mul_of_nonneg_right h6 (y0 ks)]

end Cert

end

/-! ### Tables of a certificate -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

/-- bounded universal quantifier -/
private noncomputable def allN (f : ℕ → Bool) (k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun j ih => band (f j) ih) k

private lemma allN_spec {f : ℕ → Bool} : ∀ {k : ℕ}, allN f k = true → ∀ j < k, f j = true := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro h j hj
    obtain ⟨h1, h2⟩ := band_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h3 | rfl
    · exact ih h2 j h3
    · exact h1

/-- all elements of a list -/
private noncomputable def allL {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => band (f a) ih) l

private lemma allL_spec {α : Type} {f : α → Bool} : ∀ {l :
    List α}, allL f l = true → ∀ a ∈ l, f a = true
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
    obtain ⟨h1, h2⟩ := band_iff.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact allL_spec (l := l) h2 a ha

/-- the tables of a part of the certificate -/
private structure Dat where
  m : ℕ
  N : ℕ
  R : ℕ
  NC : ℕ
  NL : ℕ
  β : ℕ
  βg : ℕ
  O : ℕ
  ks : ℕ
  A : ℕ → ℕ
  A' : ℕ → ℕ
  l : ℕ → ℕ
  kc : ℕ → ℕ
  ρ : ℕ → ℕ
  pc : ℕ → ℕ
  inv : ℕ → ℕ
  mt : ℕ → ℕ → ℕ
  can : ℕ → ℕ → ℕ
  sm : ℕ → ℕ
  cell : ℕ → ℕ
  D : ℕ → ℕ
  off : ℕ → ℕ → ℕ → ℕ
  msk : ℕ → ℕ → ℕ → ℕ
  prs : List (ℕ × ℕ × ℕ × ℕ)
  bl : List Blk

variable (d : Dat)

/-- the code of the identity permutation -/
private def idc : ℕ := 0xFEDCBA9876543210

/-- the table of the identity -/
private def idA : ℕ := 0xF000E000D000C000B000A0009000800070006000500040003000200000000

/-- sign masks -/
private noncomputable def smf (s : ℕ) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun j ih => Bool.rec ih (Nat.xor ih (sg j))
        (Nat.beq (Nat.mod (Nat.div s (Nat.pow 2 j)) 2) 1)) j

/-- cells of one pair of orbits -/
private noncomputable def ckP (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  allN (fun q =>
    band (Nat.beq (d.can (d.l p.2.1) (d.can (d.l p.2.1) q)) (d.can (d.l p.2.1) q))
      (Bool.rec true
        (ck d.m d.N (d.A p.1) (d.A p.2.1) (d.l p.1) (d.l p.2.1) (d.pc (d.inv q)) p.2.2.2 p.2.2.1
          (d.off p.1 p.2.1 q) d.cell d.D d.pc d.sm d.m 0 (d.msk p.1 p.2.1 q) (d.pc q) 0)
        (Nat.beq (d.can (d.l p.2.1) q) q))) d.N

/-- hypotheses on the tables -/
private structure Tables : Prop where
  hm : d.m ≤ 7
  pt : PTab d.m d.N d.pc d.inv d.mt d.can
  sm : ∀ s < 2 ^ d.m, d.sm s = smf s d.m
  lm : ∀ o < d.R, d.l o ≤ d.m
  va : ∀ o < d.R, validA (d.l o) (d.A o) (d.A' o) = true ∧ validA (d.l o) (d.A' o) (d.A o) = true
  kc : ∀ o < d.R, ckL d.m d.N idA (d.A o) d.D d.pc d.sm idc (d.kc o) = true
  kcl : ∀ o < d.R, cCls (d.kc o) < d.NC
  cl : ∀ i < d.NL, cCls (d.cell i) < d.NC
  rg : ∀ p ∈ d.prs, p.2.2.1 + p.2.2.2 ≤ d.NL
  tr : d.prs.map (fun p => (p.1, p.2.1)) = tri d.R
  ks : d.ks < d.NC
  cells : ∀ p ∈ d.prs, ckP d p = true

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc (MulAut (FreeGroup (Fin n))) E)

private lemma img_idc : ∀ c < 16, img idc c = c := by decide +kernel

private lemma repW_one : RepW (1 : MulAut (FreeGroup (Fin n))) idc := fun c hc => by
  rw [img_idc c hc]; rfl

private lemma slot_idA : ∀ c < 16, slot idA c = if c < 2 then 0 else c := by decide +kernel

private lemma repA_one : RepA (1 : MulAut (FreeGroup (Fin n))) idA := fun c hc => by
  rw [slot_idA c hc, MulAut.one_apply]
  split_ifs with h
  · rw [L_ge (by omega)]; simp [wv]
  · rw [wv_letter hc]

variable {d}

private lemma Tables.exists_omega (h : Tables d) (hn : d.m ≤ n) : ∀ p < d.N, ∀ s < 2 ^ d.m,
    ∃ ω ∈ W n, RepW ω (d.pc p ^^^ d.sm s) ∧ Fix d.m ω := by
  intro p hp s hs
  obtain ⟨h1, h2, h3⟩ := paut_spec h.hm hn h.pt hp
  rw [h.sm s hs]
  have h0 : img (d.pc p) 0 = 0 ∧ img (d.pc p) 1 = 1 := by
    obtain ⟨-, -, -, g1, -⟩ := validW_iff (h.pt.valid p hp) 0 (by norm_num)
    obtain ⟨-, -, -, g2, -⟩ := validW_iff (h.pt.valid p hp) 1 (by norm_num)
    exact ⟨g1 (by omega), g2 (by omega)⟩
  have key : ∀ j ≤ d.m, ∃ ω ∈ W n, RepW ω (d.pc p ^^^ smf s j) ∧ Fix d.m ω ∧
      img (d.pc p ^^^ smf s j) 0 = 0 ∧ img (d.pc p ^^^ smf s j) 1 = 1 := by
    intro j
    induction j with
    | zero => intro _; exact ⟨_, h1, by simpa [smf] using h2, h3, by simpa [smf] using h0⟩
    | succ j ih =>
      intro hj
      obtain ⟨ω, g1, g2, g3, g4, g5⟩ := ih (by omega)
      have e : smf s (j + 1) = Bool.rec (smf s j) (smf s j ^^^ sg j)
        (Nat.beq (Nat.mod (Nat.div s (Nat.pow 2 j)) 2) 1) := rfl
      rw [e]
      have hj7 : j < 7 := by have := h.hm; omega
      cases Nat.beq (Nat.mod (Nat.div s (Nat.pow 2 j)) 2) 1 with
      | false => exact ⟨ω, g1, g2, g3, g4, g5⟩
      | true =>
        have e2 : d.pc p ^^^ (smf s j ^^^ sg j) = (d.pc p ^^^ smf s j) ^^^ sg j :=
          (Nat.xor_assoc _ _ _).symm
        change ∃ ω ∈ W n, RepW ω (d.pc p ^^^ (smf s j ^^^ sg j)) ∧ Fix d.m ω ∧
          img (d.pc p ^^^ (smf s j ^^^ sg j)) 0 = 0 ∧ img (d.pc p ^^^ (smf s j ^^^ sg j)) 1 = 1
        rw [e2]
        refine ⟨ω * flp n j, (W n).mul_mem g1 (flp_mem j), repW_flp g2 hj7 g4 g5, fun i hi => ?_,
          ?_, ?_⟩
        · rw [MulAut.mul_apply, flp_of, ite_eq_right (by omega)]; exact g3 i hi
        · rw [img_xor, img_sg _ hj7 0 (by norm_num), g4, ite_eq_right (by omega)]; rfl
        · rw [img_xor, img_sg _ hj7 1 (by norm_num), g5, ite_eq_right (by omega)]; rfl
  obtain ⟨ω, g1, g2, g3, -⟩ := key d.m le_rfl
  exact ⟨ω, g1, g2, g3⟩

/-- value of a class -/
private noncomputable def Yc (d : Dat) (k : ℕ) : ℝ :=
    if k < d.NC then nrm c d.m (cls n (d.D k)) else 0

private lemma Yc_nonneg (k : ℕ) : 0 ≤ Yc c d k := by
  unfold Yc; split_ifs
  · exact nrm_nonneg c _
  · exact le_rfl

open scoped Classical in
/-- the automorphism of an orbit -/
private noncomputable def orb (d : Dat) (n o : ℕ) : MulAut (FreeGroup (Fin n)) :=
  if h : ∃ r : MulAut (FreeGroup (Fin n)), RepA r (d.A o) ∧ Sup (d.l o) r then h.choose else 1

private lemma Tables.orb_spec (h : Tables d) (hn : d.m ≤ n) {o : ℕ} (ho : o < d.R) :
    RepA (orb d n o) (d.A o) ∧ Sup (d.l o) (orb d n o) := by
  have hl := h.lm o ho
  have h7 := h.hm
  have h' := exists_repA (n := n) (by omega : d.l o ≤ 7) (by omega) (h.va o ho).1 (h.va o ho).2
  rw [orb, dite_eq_left h']; exact h'.choose_spec

private lemma Sup.toFix {l m : ℕ} (hl : l ≤ m) {r : MulAut (FreeGroup (Fin n))} (h : Sup l r) :
    Fix m r :=
  fun i hi => h.1 i (hl.trans hi)

/-- soundness of a labelled pair -/
private lemma Tables.ckL_spec (h : Tables d) (hW : ∀ w ∈ W n, c.b w = 0) (hn : d.m ≤ n) {A B w x :
    ℕ}
    {r r' φ : MulAut (FreeGroup (Fin n))} (hr : RepA r A) (hr' : RepA r' B) (hφ : RepW φ w)
    (fr : Fix d.m r) (fr' : Fix d.m r') (fφ : Fix d.m φ)
    (hc : ckL d.m d.N A B d.D d.pc d.sm w x = true) :
    ‖c.b r - c.b (φ * r')‖ ^ 2 = nrm c d.m (cls n (d.D (cCls x))) := by
  obtain ⟨h3, h4⟩ := band_iff.mp hc
  obtain ⟨h5, h6⟩ := band_iff.mp h3
  obtain ⟨ω, mω, rω, fω⟩ := h.exists_omega hn _ (Nat.le_of_ble_eq_true h5) _
    (Nat.le_of_ble_eq_true h6)
  exact dist_eq c hW h.hm hn hr hr' hφ rω fr fr' fφ fω mω h4

private lemma fix_one : Fix d.m (1 : MulAut (FreeGroup (Fin n))) := fun _ _ => rfl

private lemma Tables.norm_orb (h : Tables d) (hW : ∀ w ∈ W n, c.b w = 0) (hn : d.m ≤ n) {o : ℕ}
    (ho : o < d.R) : ‖c.b (orb d n o)‖ ^ 2 = Yc c d (cCls (d.kc o)) := by
  have h1 := h.ckL_spec c hW hn repA_one (h.orb_spec hn ho).1 repW_one fix_one
    ((h.orb_spec hn ho).2.toFix (h.lm o ho)) fix_one (h.kc o ho)
  rw [c.b_one, zero_sub, norm_neg, one_mul] at h1
  rw [h1, Yc, ite_eq_left (h.kcl o ho)]

private lemma Tables.mem_lt (h : Tables d) {p : ℕ × ℕ × ℕ × ℕ} (hp : p ∈ d.prs) :
    p.1 < d.R ∧ p.2.1 < d.R := by
  have h1 : (p.1, p.2.1) ∈ tri d.R := by rw [← h.tr]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have key : ∀ R, ∀ x ∈ tri R, x.1 < R ∧ x.2 < R := by
    intro R
    induction R with
    | zero => intro x hx; simp [tri] at hx
    | succ R ih =>
      intro x hx
      rw [tri, List.mem_append, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · have := ih x hx; omega
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
        have := List.mem_range.mp ho
        exact ⟨by change o < _; omega, Nat.lt_succ_self R⟩
      · rw [List.mem_singleton.mp hx]; exact ⟨Nat.lt_succ_self R, Nat.lt_succ_self R⟩
  exact key d.R _ h1

/-- indexed family of permutation tables for the part -/
private noncomputable def Tables.P (h : Tables d) (hn : d.m ≤ n) : PermT n d.m := permT h.hm hn h.pt

private lemma Tables.cellsOK (h : Tables d) (hW : ∀ w ∈ W n, c.b w = 0) (hn : d.m ≤ n)
    {p : ℕ × ℕ × ℕ × ℕ} (hp : p ∈ d.prs) :
    CellsOK c (h.P hn) (c.b (orb d n p.1)) (c.b (orb d n p.2.1))
      (fun i => Yc c d (cCls (d.cell (p.2.2.1 + i)))) p.2.2.2 (d.l p.2.1) (d.off p.1 p.2.1)
      (d.msk p.1 p.2.1) := by
  obtain ⟨h1, h2⟩ := h.mem_lt hp
  intro q hq
  have hq0 : q < d.N := hq
  have hq' : d.can (d.l p.2.1) q < d.N := h.pt.can_lt _ (h.lm _ h2) q hq
  have h3 := allN_spec (h.cells p hp)
  have h4 := beq_true (band_iff.mp (h3 q hq0)).1
  have h5 := (band_iff.mp (h3 _ hq')).2
  have h6 : Nat.beq (d.can (d.l p.2.1) (d.can (d.l p.2.1) q)) (d.can (d.l p.2.1) q) = true := by
    rw [h4]; exact Nat.beq_refl _
  rw [h6] at h5
  obtain ⟨a1, a2⟩ := h.orb_spec hn h1
  obtain ⟨b1, b2⟩ := h.orb_spec hn h2
  set q' := d.can (d.l p.2.1) q with hqq
  obtain ⟨c1, c2, c3⟩ := paut_spec h.hm hn h.pt hq'
  have hi' := h.pt.inv_lt q' hq'
  obtain ⟨-, -, -, w0, -⟩ := validW_iff (h.pt.valid q' hq') 0 (by norm_num)
  obtain ⟨-, -, -, w1, -⟩ := validW_iff (h.pt.valid q' hq') 1 (by norm_num)
  have h7 := h.hm
  have key := ck_spec c hW h.hm hn a1 b1 (a2.toFix (h.lm _ h1)) (b2.toFix (h.lm _ h2)) a2 b2
    (h.exists_omega hn) (fun t ht => by
      have h8 := sgm_lt h.hm h.pt hi' ht
      omega) d.m 0 (d.msk p.1 p.2.1 q') (d.pc q') 0 (paut n d.m (d.pc q')) (by omega) c1 c3 c2
    (w0 (by omega)) (w1 (by omega)) (fun t ht j u hj hu => by
      left
      have h9 := paut_of h.hm hn h.pt hi' (i := u) (j := j) (by omega) (by rw [hu]; exact hj)
      rw [paut_inv h.hm hn h.pt hq'] at h9
      rw [← h9, MulAut.apply_inv_self]) h5
  have conv : ∀ (k t mk idx : ℕ) (u : E),
      RowOK c (c.b (orb d n p.1)) (fun i => nrm c d.m (cls n (d.D (cCls (d.cell (p.2.2.1 + i))))))
        p.2.2.2 (d.off p.1 p.2.1 q') k t mk idx u →
      RowOK c (c.b (orb d n p.1)) (fun i => Yc c d (cCls (d.cell (p.2.2.1 + i))))
        p.2.2.2 (d.off p.1 p.2.1 q') k t mk idx u := by
    intro k
    induction k with
    | zero =>
      intro t mk idx u hu
      refine ⟨hu.1, hu.2.trans ?_⟩
      have := h.rg p hp
      have h8 := hu.1
      change _ = Yc c d _
      rw [Yc, ite_eq_left (h.cl _ (by omega))]
    | succ k ih =>
      intro t mk idx u hu
      rw [RowOK] at hu ⊢
      split_ifs at hu ⊢ with h8
      · exact ⟨ih _ _ _ _ hu.1, ih _ _ _ _ hu.2⟩
      · exact ⟨hu.1, ih _ _ _ _ hu.2⟩
  exact conv _ _ _ _ _ key

/-! #### the main run -/

/-- the main run: accumulate all pairs of orbits and compare -/
private noncomputable def run (d : Dat) (lam : ℕ) (prs : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun Pa Na => fi d.βg d.NC d.ks lam Pa Na)
    (fun p _ ih Pa Na =>
      fc (Vf d.β d.m p.2.2.2 d.O (Nat.mul d.O d.O) (Bool.rec 2 1 (Nat.beq p.1 p.2.1)) p.1 p.2.1
          d.inv d.mt (d.can (d.l p.2.1)) (d.off p.1 p.2.1) (d.msk p.1 p.2.1) d.bl) fun V =>
        band (Nat.ble (Nat.succ (Nat.shiftRight V (Nat.mul d.β (Nat.add (Nat.mul 2 p.2.2.2) 2))))
            (Nat.pow 2 d.β))
          (fc (gr d.β d.βg d.NC V p.2.2.1 p.2.2.2 (cCls (d.kc p.1)) (cCls (d.kc p.2.1)) 0 1
              (fun i => cCls (d.cell i)) Pa) fun Pa' =>
            fc (gr d.β d.βg d.NC V p.2.2.1 p.2.2.2 (cCls (d.kc p.1)) (cCls (d.kc p.2.1)) 1 0
              (fun i => cCls (d.cell i)) Na) fun Na' => ih Pa' Na')) prs

private lemma Tables.run_spec (h : Tables d) (hW : ∀ w ∈ W n, c.b w = 0) (hn : d.m ≤ n) (lam : ℕ)
    (hb : ∀ b ∈ d.bl, BlkOK (h.P hn) b) (y1 : ∀ k < d.NC, Yc c d k ≤ 36 * Yc c d d.ks) :
    ∀ (l : List (ℕ × ℕ × ℕ × ℕ)), (∀ p ∈ l, p ∈ d.prs) → ∀ (tP tN : List (ℕ × ℕ)),
      Bal d.NC tP → Bal d.NC tN → run d lam l (enc d.βg tP) (enc d.βg tN) = true →
      lam * Yc c d d.ks ≤ val (Yc c d) tP - val (Yc c d) tN - 2 * (l.map fun p =>
        (if p.1 = p.2.1 then 1 else 2 : ℝ) *
          Hq c (h.P hn) d.O d.bl (fun o => c.b (orb d n o)) p.1 p.2.1).sum
  | [], _, tP, tN, bP, bN, hr => by
    have := fi_spec hr rfl rfl bP bN h.ks (Yc_nonneg c) y1 (by simp [Yc])
    simpa using this
  | p :: l, hl, tP, tN, bP, bN, hr => by
    have hp := hl p List.mem_cons_self
    obtain ⟨h1, h2⟩ := h.mem_lt hp
    obtain ⟨b1, b2⟩ := h.orb_spec hn h2
    set fac : ℕ := Bool.rec 2 1 (Nat.beq p.1 p.2.1) with hfac
    have hfac' : (fac : ℝ) = if p.1 = p.2.1 then 1 else 2 := by
      rw [hfac]
      cases h3 : Nat.beq p.1 p.2.1 with
      | true => rw [ite_eq_left (beq_true h3)]; simp
      | false => rw [ite_eq_right (beq_false h3)]; simp
    obtain ⟨t, v1, v2, v3⟩ := Vf_spec c (h.P hn) hW (X := fun o => c.b (orb d n o)) (o := p.1)
      (o2 := p.2.1) rfl (h.lm _ h2) b2 (h.cellsOK c hW hn hp) d.β (O := d.O) rfl fac hb
    set V := Vf d.β d.m p.2.2.2 d.O (d.O * d.O) fac p.1 p.2.1 d.inv d.mt (d.can (d.l p.2.1))
      (d.off p.1 p.2.1) (d.msk p.1 p.2.1) d.bl with hV
    have hVt : V = enc d.β t := v1
    have hr' : band (Nat.ble (Nat.succ (V >>> (d.β * (2 * p.2.2.2 + 2)))) (2 ^ d.β))
        (run d lam l
          (gr d.β d.βg d.NC V p.2.2.1 p.2.2.2 (cCls (d.kc p.1)) (cCls (d.kc p.2.1)) 0 1
              (fun i => cCls (d.cell i)) (enc d.βg tP))
          (gr d.β d.βg d.NC V p.2.2.1 p.2.2.2 (cCls (d.kc p.1)) (cCls (d.kc p.2.1)) 1 0
              (fun i => cCls (d.cell i)) (enc d.βg tN))) = true := by
      have e : run d lam (p :: l) (enc d.βg tP) (enc d.βg tN) = fc V fun V =>
        band (Nat.ble (Nat.succ (V >>> (d.β * (2 * p.2.2.2 + 2)))) (2 ^ d.β))
          (fc (gr d.β d.βg d.NC V p.2.2.1 p.2.2.2 (cCls (d.kc p.1)) (cCls (d.kc p.2.1)) 0 1
              (fun i => cCls (d.cell i)) (enc d.βg tP)) fun Pa' =>
            fc (gr d.β d.βg d.NC V p.2.2.1 p.2.2.2 (cCls (d.kc p.1)) (cCls (d.kc p.2.1)) 1 0
              (fun i => cCls (d.cell i)) (enc d.βg tN)) fun Na' => run d lam l Pa' Na') := rfl
      rw [e, fc_eq, fc_eq, fc_eq] at hr
      exact hr
    obtain ⟨r1, r2⟩ := band_iff.mp hr'
    have r1' : enc d.β t / 2 ^ (d.β * (2 * p.2.2.2 + 2)) < 2 ^ d.β := by
      rw [← hVt, ← Nat.shiftRight_eq_div_pow]; exact Nat.le_of_ble_eq_true r1
    have hrg := h.rg p hp
    have hcc : ∀ j < p.2.2.2, cCls (d.cell (p.2.2.1 + j)) < d.NC := fun j hj => h.cl _ (by omega)
    have yN : Yc c d d.NC = 0 := by simp [Yc]
    obtain ⟨tP', p1, p2, p3⟩ := gr_spec d.β d.βg d.NC V p.2.2.1 p.2.2.2 (cCls (d.kc p.1))
      (cCls (d.kc p.2.1)) 0 1 (fun i => cCls (d.cell i)) (Yc c d) yN (h.kcl _ h1) (h.kcl _ h2) hcc
      (enc d.βg tP)
    obtain ⟨tN', q1, q2, q3⟩ := gr_spec d.β d.βg d.NC V p.2.2.1 p.2.2.2 (cCls (d.kc p.1))
      (cCls (d.kc p.2.1)) 1 0 (fun i => cCls (d.cell i)) (Yc c d) yN (h.kcl _ h1) (h.kcl _ h2) hcc
      (enc d.βg tN)
    rw [p1, q1, ← enc_append, ← enc_append] at r2
    have ih := h.run_spec hW hn lam hb y1 l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (tP ++ tP') (tN ++ tN') (bP.append p2) (bN.append q2) r2
    rw [val_append, val_append] at ih
    have key : val (Yc c d) tP' - val (Yc c d) tN' = -2 * ((if p.1 = p.2.1 then 1 else 2 : ℝ) *
        Hq c (h.P hn) d.O d.bl (fun o => c.b (orb d n o)) p.1 p.2.1) := by
      have e1 := val_digits v2 r1' (fun i => Yc c d (cCls (d.cell (p.2.2.1 + i))))
        (‖c.b (orb d n p.1)‖ ^ 2 + ‖c.b (orb d n p.2.1)‖ ^ 2)
      rw [v3, ← hVt, h.norm_orb c hW hn h1, h.norm_orb c hW hn h2] at e1
      have e2 := sub_cast (dig d.β V (2 * p.2.2.2 + 1)) (dig d.β V (2 * p.2.2.2 + 0))
      have e3 : ∀ j, ((dig d.β V (2 * j + 0) - dig d.β V (2 * j + 1) : ℕ) : ℝ) *
          Yc c d (cCls (d.cell (p.2.2.1 + j))) -
          ((dig d.β V (2 * j + 1) - dig d.β V (2 * j + 0) : ℕ) : ℝ) *
          Yc c d (cCls (d.cell (p.2.2.1 + j))) = ((dig d.β V (2 * j) : ℝ) - dig d.β V (2 * j + 1)) *
          Yc c d (cCls (d.cell (p.2.2.1 + j))) := fun j => by
        rw [← sub_mul, sub_cast]; rfl
      rw [p3, q3, add_sub_add_comm, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => e3 j,
        ← sub_mul, e2, ← mul_assoc, ← hfac', e1]
      simp only [add_zero]; ring
    rw [List.map_cons, List.sum_cons]
    linarith

end Cert

end

/-! ### Bounds and validation -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

variable {d : Dat} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc (MulAut (FreeGroup (Fin n))) E)

/-- the inequality given by the main run -/
private lemma Tables.part_ineq (h : Tables d) (hW : ∀ w ∈ W n, c.b w = 0) (hn : d.m ≤ n) (lam : ℕ)
    (hb : ∀ b ∈ d.bl, BlkOK (h.P hn) b) (y1 : ∀ k < d.NC, Yc c d k ≤ 36 * Yc c d d.ks)
    {tP tN : List (ℕ × ℕ)} (bP : Bal d.NC tP) (bN : Bal d.NC tN)
    (hr : run d lam d.prs (enc d.βg tP) (enc d.βg tN) = true) :
    lam * Yc c d d.ks ≤ val (Yc c d) tP - val (Yc c d) tN := by
  have h1 := h.run_spec c hW hn lam hb y1 d.prs (fun _ hp => hp) tP tN bP bN hr
  have h2 : (d.prs.map fun p => (if p.1 = p.2.1 then 1 else 2 : ℝ) *
      Hq c (h.P hn) d.O d.bl (fun o => c.b (orb d n o)) p.1 p.2.1).sum =
      ((tri d.R).map fun p => (if p.1 = p.2 then 1 else 2 : ℝ) *
        Hq c (h.P hn) d.O d.bl (fun o => c.b (orb d n o)) p.1 p.2).sum := by
    rw [← h.tr, List.map_map]; rfl
  rw [h2, sum_tri _ (Hq_symm c (h.P hn) d.O hb _)] at h1
  have h3 := Hq_nonneg c (h.P hn) d.O hb (fun o => c.b (orb d n o)) d.R
  linarith

/-! #### bounds for the classes -/

/-- bit mask of the classes below a node -/
private noncomputable def sk (cell : ℕ → ℕ) (base off : ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun _ idx acc => Nat.lor acc (Nat.shiftLeft 1 (cCls (cell (Nat.add base (Nat.add off idx))))))
    (fun _ ih mk idx acc => Bool.rec (ih (Nat.div mk 2) idx acc)
      (ih (Nat.div mk 2) (Nat.succ (Nat.mul 2 idx)) (ih (Nat.div mk 2) (Nat.mul 2 idx) acc))
      (Nat.beq (Nat.mod mk 2) 1)) k

private lemma testBit_lor_one {a k j : ℕ} (h : (a ||| (1 <<< k)).testBit j = true) :
    a.testBit j = true ∨ j = k := by
  rw [Nat.testBit_lor, Bool.or_eq_true] at h
  refine h.imp id fun h => ?_
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
  exact (of_decide_eq_true h).symm

private lemma sk_spec (x : E) (yc : ℕ → ℝ) (cell : ℕ → ℕ) (base off n0 : ℕ) :
    ∀ (k t mk idx acc : ℕ) (u : E),
      RowOK c x (fun i => yc (cCls (cell (base + i)))) n0 off k t mk idx u → ∀ j,
        (sk cell base off k mk idx acc).testBit j = true →
          acc.testBit j = true ∨ ∃ u' : E, ‖u'‖ = ‖u‖ ∧ ‖x - u'‖ ^ 2 = yc j := by
  intro k
  induction k with
  | zero =>
    intro t mk idx acc u h j hj
    rcases testBit_lor_one hj with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨u, rfl, by rw [h.2, h1]; rfl⟩
  | succ k ih =>
    intro t mk idx acc u h j hj
    rw [RowOK] at h
    change (Bool.rec (sk cell base off k (mk / 2) idx acc)
      (sk cell base off k (mk / 2) (2 * idx + 1) (sk cell base off k (mk / 2) (2 * idx) acc))
      (Nat.beq (mk % 2) 1) : ℕ).testBit j = true at hj
    cases h1 : Nat.beq (mk % 2) 1 with
    | true =>
      rw [ite_eq_left (beq_true h1)] at h
      rw [h1] at hj
      rcases ih _ _ _ _ _ h.2 j hj with h2 | ⟨u', h2, h3⟩
      · exact ih _ _ _ _ _ h.1 j h2
      · exact Or.inr ⟨u', by rw [h2, LinearIsometryEquiv.norm_map], h3⟩
    | false =>
      rw [ite_eq_right (beq_false h1)] at h
      rw [h1] at hj
      exact ih _ _ _ _ _ h.2 j hj

/-- classes of a pair of orbits -/
private noncomputable def sP (d : Dat) (p : ℕ × ℕ × ℕ × ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun q ih acc => ih (Bool.rec acc
      (sk d.cell p.2.2.1 (d.off p.1 p.2.1 q) d.m (d.msk p.1 p.2.1 q) 0 acc)
      (Nat.beq (d.can (d.l p.2.1) q) q))) k

private lemma Tables.sP_spec (h : Tables d) (hW : ∀ w ∈ W n, c.b w = 0) (hn : d.m ≤ n)
    {p : ℕ × ℕ × ℕ × ℕ} (hp : p ∈ d.prs) : ∀ k ≤ d.N, ∀ acc j, (sP d p k acc).testBit j = true →
      acc.testBit j = true ∨ ∃ u' : E, ‖u'‖ = ‖c.b (orb d n p.2.1)‖ ∧
        ‖c.b (orb d n p.1) - u'‖ ^ 2 = Yc c d j := by
  intro k
  induction k with
  | zero => intro _ acc j hj; exact Or.inl hj
  | succ q ih =>
    intro hq acc j hj
    have hq' : q < d.N := hq
    rcases ih (by omega) _ j hj with h1 | h1
    · cases h2 : Nat.beq (d.can (d.l p.2.1) q) q with
      | false => rw [h2] at h1; exact Or.inl h1
      | true =>
        rw [h2] at h1
        have h3 := h.cellsOK c hW hn hp q hq'
        have h4 : d.can (d.l p.2.1) q = q := beq_true h2
        change RowOK c _ _ _ (d.off p.1 p.2.1 (d.can (d.l p.2.1) q)) _ _
          (d.msk p.1 p.2.1 (d.can (d.l p.2.1) q)) _ _ at h3
        rw [h4] at h3
        rcases sk_spec c _ (Yc c d) d.cell p.2.2.1 _ _ _ _ _ _ _ _ h3 j h1 with h5 | ⟨u', h5, h6⟩
        · exact Or.inl h5
        · exact Or.inr ⟨u', by rw [h5, LinearIsometryEquiv.norm_map], h6⟩
    · exact Or.inr h1

/-- classes of a list of pairs -/
private noncomputable def sA (d : Dat) (l : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) (fun p _ ih acc => ih (sP d p d.N acc)) l

private lemma Tables.sA_spec (h : Tables d) (hW : ∀ w ∈ W n, c.b w = 0) (hn : d.m ≤ n) :
    ∀ (l : List (ℕ × ℕ × ℕ × ℕ)), (∀ p ∈ l, p ∈ d.prs) → ∀ acc j,
      (sA d l acc).testBit j = true → acc.testBit j = true ∨ ∃ p ∈ l, ∃ u' : E,
        ‖u'‖ = ‖c.b (orb d n p.2.1)‖ ∧ ‖c.b (orb d n p.1) - u'‖ ^ 2 = Yc c d j
  | [], _, acc, j, hj => Or.inl hj
  | p :: l, hl, acc, j, hj => by
    rcases h.sA_spec hW hn l (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (sP d p d.N acc) j hj
      with h1 | ⟨q, hq, h1⟩
    · exact (h.sP_spec c hW hn (hl p List.mem_cons_self) d.N le_rfl acc j h1).imp id
        fun h2 => ⟨p, List.mem_cons_self, h2⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h1⟩

/-- data bounding the lengths of the orbits: every orbit of radius `> 1` is linked to one of
smaller radius by a cell of class `ks` -/
private structure Links (d : Dat) (lk : List (ℕ × ℕ × ℕ × ℕ)) : Prop where
  mem : ∀ p ∈ lk, p ∈ d.prs
  bit : ∀ p ∈ lk, (sP d p d.N 0).testBit d.ks = true
  rad : ∀ o < d.R, (d.ρ o = 1 ∧ cCls (d.kc o) = d.ks) ∨ ∃ p ∈ lk,
    (p.1 = o ∧ d.ρ p.2.1 + 1 = d.ρ o) ∨ (p.2.1 = o ∧ d.ρ p.1 + 1 = d.ρ o)
  le : ∀ o < d.R, d.ρ o ≤ 3
  all : sA d d.prs 0 = 2 ^ d.NC - 1

private lemma Tables.bound (h : Tables d) {lk : List (ℕ × ℕ × ℕ × ℕ)} (hl : Links d lk)
    (hW : ∀ w ∈ W n, c.b w = 0) (hn : d.m ≤ n) : ∀ k < d.NC, Yc c d k ≤ 36 * Yc c d d.ks := by
  set s := √(Yc c d d.ks) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Yc c d d.ks := Real.sq_sqrt (Yc_nonneg c _)
  have hle : ∀ x : ℝ, 0 ≤ x → x ^ 2 = Yc c d d.ks → x = s := fun x hx h => by
    rw [hs, ← h, Real.sqrt_sq hx]
  have key : ∀ r o, o < d.R → d.ρ o ≤ r → ‖c.b (orb d n o)‖ ≤ d.ρ o * s := by
    intro r
    induction r with
    | zero =>
      intro o ho h0
      rcases hl.rad o ho with ⟨h1, -⟩ | ⟨p, -, ⟨-, h2⟩ | ⟨-, h2⟩⟩ <;> omega
    | succ r ih =>
      intro o ho h0
      rcases hl.rad o ho with ⟨h1, h2⟩ | ⟨p, hp, h1⟩
      · have := h.norm_orb c hW hn ho
        rw [h2] at this
        rw [hle _ (norm_nonneg _) this, h1]; simp
      · obtain ⟨m1, m2⟩ := h.mem_lt (hl.mem p hp)
        rcases h.sP_spec c hW hn (hl.mem p hp) d.N le_rfl 0 d.ks (hl.bit p hp) with h3 | ⟨u, h3, h4⟩
        · simp at h3
        have h5 := hle _ (norm_nonneg _) h4
        rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
        · have h6 := ih _ m2 (by omega)
          have h7 := norm_sub_norm_le (c.b (orb d n p.1)) u
          rw [← h1]; push_cast; linarith
        · have h6 := ih _ m1 (by omega)
          have h7 := norm_sub_norm_le u (c.b (orb d n p.1))
          rw [norm_sub_rev] at h7
          rw [← h1]; push_cast; linarith
  have key' : ∀ o < d.R, ‖c.b (orb d n o)‖ ≤ 3 * s := fun o ho => by
    refine (key _ o ho le_rfl).trans (mul_le_mul_of_nonneg_right ?_ hs0)
    exact_mod_cast hl.le o ho
  intro k hk
  have h1 : (sA d d.prs 0).testBit k = true := by
    rw [hl.all, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  rcases h.sA_spec c hW hn d.prs (fun _ hp => hp) 0 k h1 with h2 | ⟨p, hp, u, h3, h4⟩
  · simp at h2
  · obtain ⟨m1, m2⟩ := h.mem_lt hp
    have h5 := norm_sub_le (c.b (orb d n p.1)) u
    have h6 := key' _ m1
    have h7 := key' _ m2
    rw [h3] at h5
    rw [← h4, ← hs2]
    have h8 : ‖c.b (orb d n p.1) - u‖ ≤ 6 * s := by linarith
    nlinarith [norm_nonneg (c.b (orb d n p.1) - u)]

/-! #### validation of the blocks -/

/-- signed count -/
private def scount (l : List (ℕ × ℕ)) : ℤ := (l.map fun a => if a.1 = 1 then (-1 : ℤ) else 1).sum

/-- validation of a row -/
private noncomputable def rowB (d : Dat) (b : Blk) (i : RowD) : Bool :=
  band (band (Nat.ble (Nat.succ i.sig) d.N) (Nat.ble (Nat.succ i.cn) (Nat.pow 2 d.m)))
    (allN (fun t => Nat.beq (Nat.mod (Nat.shiftRight i.cn t) 2)
      (Nat.mod (Nat.shiftRight b.chi (sgm d.pc i.sig t)) 2)) d.m)

/-- decidable validity of a block -/
private structure BlkB (d : Dat) (b : Blk) : Prop where
  lt : ∀ a ∈ b.P, a.1 < 2 ∧ a.2 < d.N
  perm : ∀ a ∈ b.P, (b.P.map fun p => (a.1 ^^^ p.1, d.mt a.2 p.2)).Perm b.P
  char : ∀ a ∈ b.P, ∀ j < d.m, ch b.chi j = ch b.chi (sgm d.pc a.2 j)
  ne : b.P ≠ []
  kP : (b.kP : ℤ) = scount b.P * 2 ^ d.m
  wP : b.wP = 2 * (b.P.length * 2 ^ d.m)
  rows : allL (fun rs => allL (rowB d b) rs) b.rows = true

private lemma Tables.blkOK (h : Tables d) (hn : d.m ≤ n) {b : Blk} (hb : BlkB d b) :
    BlkOK (h.P hn) b where
  grp := ⟨hb.lt, hb.perm, hb.char⟩
  ne := hb.ne
  kP := by
    have h1 : ((b.kP : ℤ) : ℝ) = ((scount b.P * 2 ^ d.m : ℤ) : ℝ) := congrArg _ hb.kP
    have h2 : ∀ l : List (ℕ × ℕ), ((scount l : ℤ) : ℝ) = (l.map fun a => sgr (a.1 == 1)).sum := by
      intro l
      induction l with
      | nil => simp [scount]
      | cons a l ih =>
        have : scount (a :: l) = (if a.1 = 1 then (-1 : ℤ) else 1) + scount l := by simp [scount]
        rw [this, List.map_cons, List.sum_cons, Int.cast_add, ih]
        congr 1
        by_cases h3 : a.1 = 1 <;> simp [h3, sgr]
    push_cast at h1
    rw [h1, h2]
  wP := hb.wP
  rows rs hrs i hi := by
    have h1 := allL_spec (allL_spec hb.rows rs hrs) i hi
    obtain ⟨h2, h3⟩ := band_iff.mp h1
    obtain ⟨h4, h5⟩ := band_iff.mp h2
    refine ⟨Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5, fun t ht => ?_⟩
    have h6 : (i.cn >>> t) % 2 = (b.chi >>> (sgm d.pc i.sig t)) % 2 :=
      beq_true (allN_spec h3 t ht)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h6
    change (_ == _) = (b.chi / 2 ^ (sgm d.pc i.sig t) % 2 == 1)
    rw [h6]

end Cert

end

/-! ### Multipliers -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

variable {d : Dat} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc (MulAut (FreeGroup (Fin n))) E)

/-- transvection on indices `(i, j, sign, side)` when `i < n`, `j < n`, and `i ≠ j`, else `1` -/
private def tvn (n : ℕ) (q : ℕ × ℕ × Bool × Bool) : MulAut (FreeGroup (Fin n)) :=
  if h : q.1 < n ∧ q.2.1 < n then tv ⟨q.1, h.1⟩ (⟨q.2.1, h.2⟩, q.2.2.1) q.2.2.2 else 1

/-- a transvection with its table and the label of its class -/
private structure TD where
  q : ℕ × ℕ × Bool × Bool
  A : ℕ
  lab : ℕ

/-- a multiplier: weight, tables, label of its class, labels of the classes `t⁻¹ g` -/
private structure GD where
  M : ℕ
  A : ℕ
  A' : ℕ
  lab : ℕ
  tl : List ℕ

/-- digit of a letter -/
private def dgt (j : ℕ) (s : Bool) : ℕ := if s then 2 * j + 2 else 2 * j + 3

/-- the expected word of the letter `c` under a transvection -/
private def twd (q : ℕ × ℕ × Bool × Bool) (c : ℕ) : ℕ :=
  if c < 2 then 0 else
    if c = 2 * q.1 + 2 then
      if q.2.2.2 then (2 * q.1 + 2) + 16 * dgt q.2.1 q.2.2.1 else
        dgt q.2.1 q.2.2.1 + 16 * (2 * q.1 + 2)
    else if c = 2 * q.1 + 3 then
      if q.2.2.2 then dgt q.2.1 (!q.2.2.1) + 16 * (2 * q.1 + 3) else
        (2 * q.1 + 3) + 16 * dgt q.2.1 (!q.2.2.1)
    else c

private lemma L_dgt (j : Fin n) (s : Bool) : L n (dgt j.val s) = lt (j, s) := by
  cases s
  · exact L_gen' j
  · exact L_gen j

private lemma wv_two {a b : ℕ} (ha : 0 < a) (ha' : a < 16) (hb : 0 < b) (hb' : b < 16) :
    wv n 4 (a + 16 * b) = L n a * L n b := by
  have e1 : (a + 16 * b) % 16 = a := by omega
  have e2 : (a + 16 * b) / 16 = b := by omega
  have e3 : b % 16 = b := Nat.mod_eq_of_lt hb'
  have e4 : b / 16 = 0 := Nat.div_eq_of_lt hb'
  rw [wv, ite_eq_right (by omega), e1, e2, wv, ite_eq_right (by omega), e3, e4]
  simp [wv]

private lemma repA_tvn {q : ℕ × ℕ × Bool × Bool} {A : ℕ} (h1 : q.1 < 7) (h2 : q.2.1 < 7) (h3 :
    q.1 ≠ q.2.1)
    (hn : q.1 < n ∧ q.2.1 < n) (h : ∀ c < 16, slot A c = twd q c) : RepA (tvn n q) A := by
  obtain ⟨i, j, s, sd⟩ := q
  simp only at h1 h2 h3 hn h
  intro c hc
  let i' : Fin n := ⟨i, hn.1⟩
  let j' : Fin n := ⟨j, hn.2⟩
  have hne : ((j', s) : Fin n × Bool).1 ≠ i' := fun h => h3 (congrArg Fin.val h).symm
  have hd : ∀ s, 0 < dgt j s ∧ dgt j s < 16 := fun s => by unfold dgt; split_ifs <;> omega
  rw [h c hc, tvn, dite_eq_left hn, tv_of hne]
  have hof : tvHom i' (j', s) sd (of i') = if sd then of i' * lt (j', s) else lt (j', s) * of i' :=
    by
    rw [tvHom_of, ite_eq_left rfl]
  unfold twd
  simp only
  split_ifs with g1 g2 g3 g4 g5
  · rw [L_ge (by omega), _root_.map_one]; simp [wv]
  · subst g2; subst g3
    rw [L_gen i', hof, ite_eq_left rfl, wv_two (by omega) (by omega) (hd s).1 (hd s).2,
      L_gen i', L_dgt j']
  · subst g2
    rw [L_gen i', hof, ite_eq_right g3, wv_two (hd s).1 (hd s).2 (by omega) (by omega),
      L_gen i', L_dgt j']
  · subst g4; subst g5
    rw [L_gen' i', _root_.map_inv, hof, ite_eq_left rfl, wv_two (hd _).1 (hd _).2 (by omega)
      (by omega), L_gen' i', L_dgt j', mul_inv_rev, ← lt_opp]; rfl
  · subst g4
    rw [L_gen' i', _root_.map_inv, hof, ite_eq_right g5, wv_two (by omega) (by omega) (hd _).1
      (hd _).2, L_gen' i', L_dgt j', mul_inv_rev, ← lt_opp]; rfl
  · rw [wv_letter hc]
    by_cases h7 : c / 2 - 1 < n
    · rw [L, dite_eq_left ⟨by omega, h7⟩]
      exact tvHom_lt (fun h => by
        have := congrArg Fin.val h
        change c / 2 - 1 = i at this
        omega) _ _
    · rw [L_ge (by omega), _root_.map_one]

private lemma fix_tvn {m : ℕ} {q : ℕ × ℕ × Bool × Bool} (h1 : q.1 < m) (h3 : q.1 ≠ q.2.1) :
    Fix m (tvn n q) := by
  intro i hi
  unfold tvn
  split_ifs with h
  · rw [tv_of (fun h' => h3 (congrArg Fin.val h').symm), tvHom_of, ite_eq_right]
    intro h'
    have := congrArg Fin.val h'
    change i.val = q.1 at this
    omega
  · rfl

open scoped Classical in
/-- chosen automorphism realizing `A` with support in the first 4 generators if one exists,
else `1` -/
private noncomputable def gaut (n A : ℕ) : MulAut (FreeGroup (Fin n)) :=
  if h : ∃ r : MulAut (FreeGroup (Fin n)), RepA r A ∧ Sup 4 r then h.choose else 1

/-- hypotheses on the multipliers -/
private structure Harm (d : Dat) (ts : List TD) (gs : List GD) : Prop where
  m4 : 4 ≤ d.m
  tq : ∀ t ∈ ts, t.q.1 < d.m ∧ t.q.2.1 < d.m ∧ t.q.1 ≠ t.q.2.1
  tA : ∀ t ∈ ts, ∀ c < 16, slot t.A c = twd t.q c
  tl : ∀ t ∈ ts, ckL d.m d.N idA t.A d.D d.pc d.sm idc t.lab = true ∧ cCls t.lab = d.ks
  gA : ∀ g ∈ gs, validA 4 g.A g.A' = true ∧ validA 4 g.A' g.A = true
  gl : ∀ g ∈ gs, ckL d.m d.N idA g.A d.D d.pc d.sm idc g.lab = true ∧ cCls g.lab < d.NC
  len : ∀ g ∈ gs, g.tl.length = ts.length
  tgl : ∀ g ∈ gs, ∀ p ∈ ts.zip g.tl,
    ckL d.m d.N p.1.A g.A d.D d.pc d.sm idc p.2 = true ∧ cCls p.2 < d.NC

/-- the positive terms -/
private noncomputable def hP (d : Dat) (T : ℕ) (gs : List GD) : List (ℕ × ℕ) :=
  gs.flatMap fun g => [(g.M * T, d.ks), (g.M * T, cCls g.lab), (2 * (g.M * T), d.NC)]

/-- the negative terms -/
private noncomputable def hN (d : Dat) (T : ℕ) (gs : List GD) : List (ℕ × ℕ) :=
  gs.flatMap fun g => (g.M * T, d.NC) :: g.tl.map fun x => (g.M, cCls x)

variable {ts : List TD} {gs : List GD}

private lemma bal_flatMap {D : ℕ} {f : GD → List (ℕ × ℕ)} : ∀ {l :
    List GD}, (∀ g ∈ l, Bal D (f g)) →
    Bal D (l.flatMap f)
  | [], _ => Bal.nil D
  | g :: l, h => by
    rw [List.flatMap_cons]
    exact (h g List.mem_cons_self).append (bal_flatMap fun g' hg' =>
      h g' (List.mem_cons_of_mem _ hg'))

private lemma val_flatMap (y : ℕ → ℝ) (f : GD → List (ℕ × ℕ)) : ∀ l : List GD,
    val y (l.flatMap f) = (l.map fun g => val y (f g)).sum
  | [] => by simp [val]
  | g :: l => by rw [List.flatMap_cons, val_append, val_flatMap y f l, List.map_cons, List.sum_cons]

private lemma Harm.balP (h : Tables d) (hh : Harm d ts gs) : Bal d.NC (hP d ts.length gs) := by
  refine bal_flatMap fun g hg => ⟨?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h.ks.le
    · exact (hh.gl g hg).2.le
    · exact le_rfl
  · have h1 := h.ks
    have h2 := (hh.gl g hg).2
    simp only [wt, coef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp [h1, h2, h1.ne, h2.ne]; omega

private lemma Harm.balN (hh : Harm d ts gs) : Bal d.NC (hN d ts.length gs) := by
  refine bal_flatMap fun g hg => ?_
  have key : ∀ x ∈ g.tl, cCls x < d.NC := by
    intro x hx
    have h1 : x ∈ (ts.zip g.tl).map Prod.snd := by
      rw [List.map_snd_zip (hh.len g hg).le]; exact hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
    exact (hh.tgl g hg p hp).2
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact (key x hx).le
  · have h1 : ∀ l : List ℕ, wt d.NC (l.map fun x => (g.M, cCls x)) ≤ g.M * l.length := by
      intro l
      refine (wt_le_sum _ _).trans ?_
      rw [List.map_map]
      have : ((fun p : ℕ × ℕ => p.1) ∘ fun x => (g.M, cCls x)) = fun _ => g.M := rfl
      rw [show (Prod.fst ∘ fun x => (g.M, cCls x)) = fun _ : ℕ => g.M from rfl]
      simp [mul_comm]
    have h2 := h1 g.tl
    rw [hh.len g hg] at h2
    have e1 : wt d.NC ((g.M * ts.length, d.NC) :: g.tl.map fun x => (g.M, cCls x)) =
        wt d.NC (g.tl.map fun x => (g.M, cCls x)) := by simp [wt]
    have e2 : g.M * ts.length ≤
        coef ((g.M * ts.length, d.NC) :: g.tl.map fun x => (g.M, cCls x)) d.NC := by simp [coef]
    rw [e1]; exact h2.trans e2

/-- the harmonic form -/
private noncomputable def hform (ts : List TD) (gs : List GD) : ℝ :=
  (gs.map fun g => (g.M : ℝ) * (ts.map fun t => ⟪c.b (tvn n t.q), c.b (gaut n g.A)⟫_ℝ).sum).sum

private lemma Harm.gaut_spec (hh : Harm d ts gs) (hn : d.m ≤ n) {g : GD} (hg : g ∈ gs) :
    RepA (gaut n g.A) g.A ∧ Sup 4 (gaut n g.A) := by
  have h4 := hh.m4
  have h' := exists_repA (n := n) (by norm_num : 4 ≤ 7) (by omega) (hh.gA g hg).1 (hh.gA g hg).2
  rw [gaut, dite_eq_left h']; exact h'.choose_spec

private lemma Harm.norm_gaut (h : Tables d) (hh : Harm d ts gs) (hW : ∀ w ∈ W n, c.b w = 0) (hn :
    d.m ≤ n)
    {g : GD} (hg : g ∈ gs) : ‖c.b (gaut n g.A)‖ ^ 2 = Yc c d (cCls g.lab) := by
  obtain ⟨g1, g2⟩ := hh.gaut_spec hn hg
  have := h.ckL_spec c hW hn repA_one g1 repW_one fix_one (g2.toFix hh.m4) fix_one (hh.gl g hg).1
  rw [c.b_one, zero_sub, norm_neg, one_mul] at this
  rw [this, Yc, ite_eq_left (hh.gl g hg).2]

private lemma Harm.tvn_spec (h : Tables d) (hh : Harm d ts gs) (hn : d.m ≤ n) {t : TD} (ht :
    t ∈ ts) :
    RepA (tvn n t.q) t.A ∧ Fix d.m (tvn n t.q) := by
  have h7 := h.hm
  obtain ⟨q1, q2, q3⟩ := hh.tq t ht
  exact ⟨repA_tvn (by omega) (by omega) q3 ⟨by omega, by omega⟩ (hh.tA t ht), fix_tvn q1 q3⟩

private lemma Harm.norm_tvn (h : Tables d) (hh : Harm d ts gs) (hW : ∀ w ∈ W n, c.b w = 0) (hn :
    d.m ≤ n)
    {t : TD} (ht : t ∈ ts) : ‖c.b (tvn n t.q)‖ ^ 2 = Yc c d d.ks := by
  obtain ⟨rt, ft⟩ := hh.tvn_spec h hn ht
  have := h.ckL_spec c hW hn repA_one rt repW_one fix_one ft fix_one (hh.tl t ht).1
  rw [c.b_one, zero_sub, norm_neg, one_mul] at this
  rw [this, (hh.tl t ht).2, Yc, ite_eq_left h.ks]

private lemma Harm.val_eq (h : Tables d) (hh : Harm d ts gs) (hW : ∀ w ∈ W n, c.b w = 0) (hn :
    d.m ≤ n) :
    val (Yc c d) (hP d ts.length gs) - val (Yc c d) (hN d ts.length gs) =
      2 * hform (n := n) c ts gs := by
  have yN : Yc c d d.NC = 0 := by simp [Yc]
  have h7 := h.hm
  rw [hP, hN, val_flatMap, val_flatMap, hform]
  have key : ∀ g ∈ gs, val (Yc c d) [(g.M * ts.length, d.ks), (g.M * ts.length, cCls g.lab),
      (2 * (g.M * ts.length), d.NC)] - val (Yc c d) ((g.M * ts.length, d.NC) ::
        g.tl.map fun x => (g.M, cCls x)) = 2 * ((g.M : ℝ) *
          (ts.map fun t => ⟪c.b (tvn n t.q), c.b (gaut n g.A)⟫_ℝ).sum) := by
    intro g hg
    obtain ⟨g1, g2⟩ := hh.gaut_spec hn hg
    have fg : Fix d.m (gaut n g.A) := g2.toFix hh.m4
    have ng := hh.norm_gaut c h hW hn hg
    have aux : ∀ (ts' : List TD) (tl : List ℕ), tl.length = ts'.length → (∀ t ∈ ts', t ∈ ts) →
        (∀ p ∈ ts'.zip tl, p ∈ ts.zip g.tl) →
        (ts'.length : ℝ) * (Yc c d d.ks + Yc c d (cCls g.lab)) -
          (tl.map fun x => Yc c d (cCls x)).sum =
        2 * (ts'.map fun t => ⟪c.b (tvn n t.q), c.b (gaut n g.A)⟫_ℝ).sum := by
      intro ts'
      induction ts' with
      | nil => intro tl htl _ _; rw [List.length_eq_zero_iff.mp htl]; simp
      | cons t ts' ih =>
        intro tl htl hts hz
        cases tl with
        | nil => simp at htl
        | cons x tl =>
          have h1 := ih tl (by simpa using htl) (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
            (fun p hp => hz p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))
          have ht := hts t List.mem_cons_self
          obtain ⟨rt, ft⟩ := hh.tvn_spec h hn ht
          have nt := hh.norm_tvn c h hW hn ht
          have h2 :=
            hh.tgl g hg (t, x) (hz _ (by rw [List.zip_cons_cons]; exact List.mem_cons_self))
          have ntg : ‖c.b (tvn n t.q) - c.b (gaut n g.A)‖ ^ 2 = Yc c d (cCls x) := by
            have := h.ckL_spec c hW hn rt g1 repW_one ft fg fix_one h2.1
            rw [one_mul] at this
            rw [this, Yc, ite_eq_left h2.2]
          have h3 := norm_sub_sq_real (c.b (tvn n t.q)) (c.b (gaut n g.A))
          rw [ntg, nt, ng] at h3
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          push_cast
          linarith
    have h1 := aux ts g.tl (hh.len g hg) (fun _ h => h) (fun _ h => h)
    have e1 : val (Yc c d) (g.tl.map fun x => (g.M, cCls x)) =
        g.M * (g.tl.map fun x => Yc c d (cCls x)).sum := by
      rw [val, List.map_map, ← List.sum_map_mul_left]; rfl
    have e2 : val (Yc c d) ((g.M * ts.length, d.NC) :: g.tl.map fun x => (g.M, cCls x)) =
        val (Yc c d) (g.tl.map fun x => (g.M, cCls x)) := by simp [val, yN]
    have e3 : val (Yc c d) [(g.M * ts.length, d.ks), (g.M * ts.length, cCls g.lab),
        (2 * (g.M * ts.length), d.NC)] =
        g.M * (ts.length * (Yc c d d.ks + Yc c d (cCls g.lab))) := by
      simp [val, yN]; ring
    rw [e2, e3, e1, ← mul_sub, h1]; ring
  have : ∀ l : List GD, (∀ g ∈ l, g ∈ gs) → (l.map fun g => val (Yc c d)
      [(g.M * ts.length, d.ks), (g.M * ts.length, cCls g.lab), (2 * (g.M * ts.length), d.NC)]).sum -
      (l.map fun g => val (Yc c d) ((g.M * ts.length, d.NC) ::
        g.tl.map fun x => (g.M, cCls x))).sum = 2 * (l.map fun g => (g.M : ℝ) *
          (ts.map fun t => ⟪c.b (tvn n t.q), c.b (gaut n g.A)⟫_ℝ).sum).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons g l ih =>
      intro hl
      have h1 := ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
      have h2 := key g (hl g List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons]
      linarith
  exact this gs fun _ h => h

end Cert

end

/-! ### From the certificates to all ranks -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (c : Coc (MulAut (FreeGroup (Fin n))) E)

/-! #### permutations of the generators -/

/-- the automorphism permuting the generators -/
private def pm (σ : Equiv.Perm (Fin n)) : MulAut (FreeGroup (Fin n)) := FreeGroup.freeGroupCongr σ

private lemma pm_of (σ : Equiv.Perm (Fin n)) (i : Fin n) : pm σ (of i) = of (σ i) := by simp [pm]

private lemma pm_mem (σ : Equiv.Perm (Fin n)) : pm σ ∈ W n := fun i => ⟨(σ i, true), pm_of σ i⟩

private lemma pm_lt (σ : Equiv.Perm (Fin n)) (a : Fin n × Bool) : pm σ (lt a) = lt (σ a.1, a.2) :=
    by
  obtain ⟨i, s⟩ := a
  cases s
  · change pm σ (of i)⁻¹ = (of (σ i))⁻¹
    rw [_root_.map_inv, pm_of]
  · exact pm_of σ i

private lemma pm_tv (σ : Equiv.Perm (Fin n)) {i : Fin n} {a : Fin n × Bool} (h : a.1 ≠ i) (sd :
    Bool) :
    pm σ * tv i a sd = tv (σ i) (σ a.1, a.2) sd * pm σ := by
  have h' : ((σ a.1, a.2) : Fin n × Bool).1 ≠ σ i := fun e => h (σ.injective e)
  refine mulAut_ext fun k => ?_
  rw [MulAut.mul_apply, MulAut.mul_apply, pm_of, tv_of h, tv_of h', tvHom_of, tvHom_of]
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left rfl, ite_eq_left rfl]
    cases sd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [_root_.map_mul, pm_lt, pm_of]
    · simp only [↓reduceIte]
      rw [_root_.map_mul, pm_lt, pm_of]
  · rw [ite_eq_right hk, ite_eq_right fun e => hk (σ.injective e), pm_of]

private lemma b_conj (hW : ∀ w ∈ W n, c.b w = 0) (σ : Equiv.Perm (Fin n)) {i : Fin n} {a :
    Fin n × Bool}
    (h : a.1 ≠ i) (sd : Bool) :
    c.b (tv (σ i) (σ a.1, a.2) sd) = c.π (pm σ) (c.b (tv i a sd)) := by
  rw [← b_mul_W c hW _ (pm_mem σ), ← pm_tv σ h, b_W_mul c hW (pm_mem σ)]

/-! #### injectivity of the parametrisation -/

private lemma lt_inj {a b : Fin n × Bool} (h : lt a = lt b) : a = b := by
  have := congrArg toWord h
  simpa [lt] using this

private lemma lt_ne_one (a : Fin n × Bool) : lt a ≠ 1 := by
  intro h
  have := congrArg toWord h
  simp [lt] at this

private lemma tv_inj {i i' : Fin n} {a a' : Fin n × Bool} {s s' : Bool} (h : a.1 ≠ i) (h' :
    a'.1 ≠ i')
    (e : tv i a s = tv i' a' s') : i = i' ∧ a = a' ∧ s = s' := by
  have key : ∀ k, tvHom i a s (of k) = tvHom i' a' s' (of k) := fun k => by
    rw [← tv_of h, ← tv_of h', e]
  have hii : i = i' := by
    by_contra hne
    have h1 := key i
    rw [tvHom_of, tvHom_of, ite_eq_left rfl, ite_eq_right hne] at h1
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact lt_ne_one a (mul_eq_right.mp h1)
    · simp only [↓reduceIte] at h1
      exact lt_ne_one a (mul_eq_left.mp h1)
  subst hii
  have h1 := key i
  rw [tvHom_of, tvHom_of, ite_eq_left rfl, ite_eq_left rfl] at h1
  have word : ∀ x y : Fin n × Bool, x.1 ≠ y.1 → (lt x * lt y).toWord = [x, y] := by
    intro x y hxy
    have : FreeGroup.IsReduced [x, y] := by
      rw [FreeGroup.IsReduced, List.isChain_cons_cons]
      exact ⟨fun h => absurd h hxy, List.isChain_singleton _⟩
    rw [lt, lt, mul_mk, toWord_mk]
    exact this.reduce_eq
  have hof : (of i : FreeGroup (Fin n)) = lt (i, true) := rfl
  cases s <;> cases s' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1
  · exact ⟨rfl, lt_inj (mul_right_cancel h1), rfl⟩
  · have h2 := congrArg toWord h1
    rw [hof, word _ _ h, word _ _ (Ne.symm h')] at h2
    exact absurd (congrArg Prod.fst (List.cons.inj h2).1) h
  · have h2 := congrArg toWord h1
    rw [hof, word _ _ (Ne.symm h), word _ _ h'] at h2
    exact absurd (congrArg Prod.fst (List.cons.inj h2).1).symm h'
  · exact ⟨rfl, lt_inj (mul_left_cancel h1), rfl⟩

/-! #### the sum over all transvections -/

/-- sum over the four transvections with given indices -/
private def Ph (f : MulAut (FreeGroup (Fin n)) → ℝ) (i j : ℕ) : ℝ :=
  f (tvn n (i, j, true, true)) + f (tvn n (i, j, true, false)) + f (tvn n (i, j, false, true)) +
    f (tvn n (i, j, false, false))

private lemma sum_S (f : MulAut (FreeGroup (Fin n)) → ℝ) : ∑ t ∈ S n, f t =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i = j then 0 else Ph f i j := by
  classical
  have h1 : ∑ t ∈ S n, f t = ∑ p ∈ (Finset.univ : Finset (Fin n × (Fin n × Bool) × Bool)).filter
      (fun p => p.2.1.1 ≠ p.1), f (tv p.1 p.2.1 p.2.2) := by
    unfold S
    convert Finset.sum_image (s := (Finset.univ : Finset (Fin n × (Fin n × Bool) × Bool)).filter
      (fun p => p.2.1.1 ≠ p.1)) (g := fun p => tv p.1 p.2.1 p.2.2) (f := f) ?_ using 2
    rintro ⟨i, a, s⟩ hp ⟨i', a', s'⟩ hp' h
    have hp1 := (Finset.mem_filter.mp hp).2
    have hp2 := (Finset.mem_filter.mp hp').2
    obtain ⟨rfl, rfl, rfl⟩ := tv_inj hp1 hp2 h
    rfl
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i.val = j.val
  · have : i = j := Fin.ext hij
    subst this
    simp
  · have hij' : j ≠ i := fun h => hij (congrArg Fin.val h).symm
    rw [ite_eq_right hij]
    simp only [Fintype.sum_bool, ne_eq, hij', not_false_eq_true, ↓reduceIte, Ph, tvn, i.2, j.2,
      and_self, ↓reduceDIte]
    ring

private lemma sum_split {n : ℕ} (hn : 4 ≤ n) (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j =
      ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, F i j +
        ∑ k ∈ Finset.Ico 4 n, ∑ i ∈ Finset.range 4, (F i k + F k i) +
        ∑ i ∈ Finset.Ico 4 n, ∑ j ∈ Finset.Ico 4 n, F i j := by
  have h : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range n, f i =
      ∑ i ∈ Finset.range 4, f i + ∑ i ∈ Finset.Ico 4 n, f i := fun f =>
    (Finset.sum_range_add_sum_Ico f hn).symm
  rw [h]
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.Ico 4 n) (t := Finset.range 4) (f := fun k i => F i k)]
  ring

/-! #### the three types of transvections -/

private lemma comm_nonneg {t g : MulAut (FreeGroup (Fin n))} (h : t * g = g * t) :
    0 ≤ ⟪c.b t, c.b g⟫_ℝ + ⟪c.b t⁻¹, c.b g⟫_ℝ := by
  have h1 : c.b t + c.π t (c.b g) = c.b g + c.π g (c.b t) := by
    rw [← c.map_mul, ← c.map_mul, h]
  have h2 : ⟪c.b t⁻¹, c.b g⟫_ℝ = -⟪c.b t, c.π t (c.b g)⟫_ℝ := by
    have := c.π_inv_b t
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at this
    rw [this, inner_neg_left, c.inner_π]
  have h3 : ⟪c.b t, c.b g⟫_ℝ - ⟪c.b t, c.π t (c.b g)⟫_ℝ =
      ⟪c.b t, c.b t⟫_ℝ - ⟪c.b t, c.π g (c.b t)⟫_ℝ := by
    rw [← inner_sub_right, ← inner_sub_right]
    congr 1
    rw [sub_eq_sub_iff_add_eq_add, ← h1, add_comm]
  have h4 := real_inner_le_norm (c.b t) (c.π g (c.b t))
  rw [LinearIsometryEquiv.norm_map] at h4
  rw [real_inner_self_eq_norm_sq] at h3
  rw [h2]; nlinarith

private lemma tv_comm_g {i : Fin n} {a : Fin n × Bool} (h : a.1 ≠ i) (hi : 4 ≤ i.val) (ha :
    4 ≤ a.1.val)
    (sd : Bool) {g : MulAut (FreeGroup (Fin n))} (hg : Sup 4 g) :
    tv i a sd * g = g * tv i a sd := by
  have h1 : ∀ k : Fin n, k ≠ i → tv i a sd (of k) = of k := fun k hk => by
    rw [tv_of h, tvHom_of, ite_eq_right hk]
  have h2 : g (lt a) = lt a := by
    have := hg.1 a.1 ha
    rcases lt_cases a with h | h <;> rw [h]
    · exact this
    · rw [_root_.map_inv, this]
  refine mulAut_ext fun k => ?_
  rw [MulAut.mul_apply, MulAut.mul_apply]
  rcases lt_or_ge k.val 4 with hk | hk
  · have hki : k ≠ i := fun e => by rw [e] at hk; omega
    rw [h1 k hki]
    exact hg.2 _ (fun j hj => h1 j fun e => by rw [e] at hj; omega) k hk
  · rw [hg.1 k hk]
    by_cases hki : k = i
    · subst hki
      rw [tv_of h, tvHom_of, ite_eq_left rfl]
      cases sd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [_root_.map_mul, h2, hg.1 k hk]
      · simp only [↓reduceIte]
        rw [_root_.map_mul, h2, hg.1 k hk]
    · rw [h1 k hki, hg.1 k hk]

private lemma type_two {i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) (hij : i ≠ j) (hin : i < n) (hjn : j < n)
    {g : MulAut (FreeGroup (Fin n))} (hg : Sup 4 g) :
    0 ≤ Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) i j := by
  let i' : Fin n := ⟨i, hin⟩
  let j' : Fin n := ⟨j, hjn⟩
  have hne : ∀ s, ((j', s) : Fin n × Bool).1 ≠ i' := fun s h => hij (congrArg Fin.val h).symm
  have e : ∀ s sd, tvn n (i, j, s, sd) = tv i' (j', s) sd := fun s sd => by
    rw [tvn, dite_eq_left ⟨hin, hjn⟩]
  have h1 : ∀ sd, 0 ≤ ⟪c.b (tv i' (j', true) sd), c.b g⟫_ℝ +
      ⟪c.b (tv i' (j', false) sd), c.b g⟫_ℝ := fun sd => by
    have := comm_nonneg c (tv_comm_g (hne true) hi hj sd hg)
    rw [tv_inv (hne true)] at this
    exact this
  have h2 := h1 true
  have h3 := h1 false
  simp only [Ph, e]
  linarith

private lemma pi_fix (hW : ∀ w ∈ W n, c.b w = 0) {κ g : MulAut (FreeGroup (Fin n))} (hκ : κ ∈ W n)
    (hfix : ∀ i : Fin n, i.val < 4 → κ (of i) = of i) (hg : Sup 4 g) :
    c.π κ (c.b g) = c.b g := by
  rw [← b_W_mul c hW hκ, comm_of_fix hκ hfix hg, b_mul_W c hW _ hκ]

private lemma type_one (hW : ∀ w ∈ W n, c.b w = 0) {k : ℕ} (hk : 4 ≤ k) (hkn : k < n)
    {g : MulAut (FreeGroup (Fin n))} (hg : Sup 4 g) {i : ℕ} (hi : i < 4) :
    Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) i k = Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) i 4 ∧
      Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) k i = Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) 4 i := by
  have h4n : 4 < n := by omega
  let i' : Fin n := ⟨i, by omega⟩
  let k' : Fin n := ⟨k, hkn⟩
  let f' : Fin n := ⟨4, h4n⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap f' k'
  have s1 : σ f' = k' := Equiv.swap_apply_left _ _
  have s2 : ∀ j : Fin n, j.val < 4 → σ j = j := fun j hj =>
    Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h] at hj; exact absurd hj (by simp [f']))
      (fun h => by rw [h] at hj; exact absurd hj (by simp [k']; omega))
  have hinv : c.π (pm σ) (c.b g) = c.b g := pi_fix c hW (pm_mem σ) (fun j hj => by
    rw [pm_of, s2 j hj]) hg
  have key : ∀ x, ⟪c.π (pm σ) x, c.b g⟫_ℝ = ⟪x, c.b g⟫_ℝ := fun x => by
    conv_lhs => rw [← hinv]
    rw [LinearIsometryEquiv.inner_map_map]
  have n1 : ∀ s, ((f', s) : Fin n × Bool).1 ≠ i' := fun s h => by
    have := congrArg Fin.val h; change 4 = i at this; omega
  have n2 : ∀ s, ((i', s) : Fin n × Bool).1 ≠ f' := fun s h => by
    have := congrArg Fin.val h; change i = 4 at this; omega
  have si : σ i' = i' := s2 i' hi
  have e1 : ∀ s sd, ⟪c.b (tvn n (i, k, s, sd)), c.b g⟫_ℝ = ⟪c.b (tvn n (i, 4, s, sd)), c.b g⟫_ℝ :=
    by
    intro s sd
    have h1 : tvn n (i, k, s, sd) = tv i' (k', s) sd := by
      rw [tvn, dite_eq_left ⟨(by omega : i < n), hkn⟩]
    have h2 : tvn n (i, 4, s, sd) = tv i' (f', s) sd := by
      rw [tvn, dite_eq_left ⟨(by omega : i < n), h4n⟩]
    have h3 := b_conj c hW σ (n1 s) sd
    simp only [s1, si] at h3
    rw [h1, h2, h3, key]
  have e2 : ∀ s sd, ⟪c.b (tvn n (k, i, s, sd)), c.b g⟫_ℝ = ⟪c.b (tvn n (4, i, s, sd)), c.b g⟫_ℝ :=
    by
    intro s sd
    have h1 : tvn n (k, i, s, sd) = tv k' (i', s) sd := by
      rw [tvn, dite_eq_left ⟨hkn, (by omega : i < n)⟩]
    have h2 : tvn n (4, i, s, sd) = tv f' (i', s) sd := by
      rw [tvn, dite_eq_left ⟨h4n, (by omega : i < n)⟩]
    have h3 := b_conj c hW σ (n2 s) sd
    simp only [s1, si] at h3
    rw [h1, h2, h3, key]
  exact ⟨by simp only [Ph, e1], by simp only [Ph, e2]⟩

/-- `W`-invariance transports any transvection's cocycle norm to indices `(0, 1)` with the same
sign and side -/
private lemma norm_tv (hW : ∀ w ∈ W n, c.b w = 0) (hn : 2 ≤ n) {i : Fin n} {a : Fin n × Bool} (h :
    a.1 ≠ i)
    (sd : Bool) : ‖c.b (tv i a sd)‖ = ‖c.b (tvn n (0, 1, a.2, sd))‖ := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i z
  let σ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ a.1) o * σ₁
  have h1 : σ₁ i = z := Equiv.swap_apply_left _ _
  have h2 : σ₁ a.1 ≠ z := fun e => h (σ₁.injective (e.trans h1.symm))
  have zo : z ≠ o := fun e => by have := congrArg Fin.val e; simp [z, o] at this
  have h3 : σ i = z := by
    change Equiv.swap (σ₁ a.1) o (σ₁ i) = z
    rw [h1]; exact Equiv.swap_apply_of_ne_of_ne h2.symm zo
  have h4 : σ a.1 = o := Equiv.swap_apply_left _ _
  have h5 := b_conj c hW σ h sd
  rw [h3, h4] at h5
  have h6 : tvn n (0, 1, a.2, sd) = tv z (o, a.2) sd := by
    rw [tvn, dite_eq_left ⟨(by omega : 0 < n), (by omega : 1 < n)⟩]
  rw [h6, h5, LinearIsometryEquiv.norm_map]

/-! #### the spectral gap -/

/-- the transvections with given indices -/
private def four (i j : ℕ) : List (ℕ × ℕ × Bool × Bool) :=
  [(i, j, true, true), (i, j, true, false), (i, j, false, true), (i, j, false, false)]

/-- the transvections of the first four generators -/
private def tc4 : List (ℕ × ℕ × Bool × Bool) :=
  (List.range 4).flatMap fun i => (List.range 4).flatMap fun j => if i = j then [] else four i j

/-- the transvections mixing the first four generators with the fifth one -/
private def tc5 : List (ℕ × ℕ × Bool × Bool) :=
  (List.range 4).flatMap fun i => four i 4 ++ four 4 i

private lemma four_sum (f : MulAut (FreeGroup (Fin n)) → ℝ) (i j : ℕ) :
    ((four i j).map fun q => f (tvn n q)).sum = Ph f i j := by
  simp [four, Ph]; ring

private lemma tc4_sum (f : MulAut (FreeGroup (Fin n)) → ℝ) : (tc4.map fun q => f (tvn n q)).sum =
    ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, if i = j then 0 else Ph f i j := by
  rw [tc4, sum_flatMap_map, ← list_range_sum]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [sum_flatMap_map, ← list_range_sum]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  split_ifs
  · simp
  · exact four_sum f i j

private lemma tc5_sum (f : MulAut (FreeGroup (Fin n)) → ℝ) : (tc5.map fun q => f (tvn n q)).sum =
    ∑ i ∈ Finset.range 4, (Ph f i 4 + Ph f 4 i) := by
  rw [tc5, sum_flatMap_map, ← list_range_sum]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [List.map_append, List.sum_append, four_sum, four_sum]

private lemma sum_S_ge (hW : ∀ w ∈ W n, c.b w = 0) (hn : 4 ≤ n) {g : MulAut (FreeGroup (Fin n))}
    (hg : Sup 4 g) : (tc4.map fun q => ⟪c.b (tvn n q), c.b g⟫_ℝ).sum +
      ((n - 4 : ℕ) : ℝ) * (tc5.map fun q => ⟪c.b (tvn n q), c.b g⟫_ℝ).sum ≤
      ⟪∑ t ∈ S n, c.b t, c.b g⟫_ℝ := by
  rw [sum_inner, sum_S (fun t => ⟪c.b t, c.b g⟫_ℝ), sum_split hn,
    tc4_sum (fun t => ⟪c.b t, c.b g⟫_ℝ), tc5_sum (fun t => ⟪c.b t, c.b g⟫_ℝ)]
  have h1 : ∑ k ∈ Finset.Ico 4 n, ∑ i ∈ Finset.range 4,
      ((if i = k then 0 else Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) i k) +
        if k = i then 0 else Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) k i) =
      ((n - 4 : ℕ) : ℝ) * ∑ i ∈ Finset.range 4, (Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) i 4 +
        Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) 4 i) := by
    rw [← nsmul_eq_mul, ← Nat.card_Ico, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨k1, k2⟩ := Finset.mem_Ico.mp hk
    have hi' := Finset.mem_range.mp hi
    obtain ⟨e1, e2⟩ := type_one c hW k1 k2 hg hi'
    rw [ite_eq_right (by omega), ite_eq_right (by omega), e1, e2]
  have h2 : 0 ≤ ∑ i ∈ Finset.Ico 4 n, ∑ j ∈ Finset.Ico 4 n,
      if i = j then 0 else Ph (fun t => ⟪c.b t, c.b g⟫_ℝ) i j := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    obtain ⟨k1, k2⟩ := Finset.mem_Ico.mp hi
    obtain ⟨k3, k4⟩ := Finset.mem_Ico.mp hj
    split_ifs with hij
    · exact le_rfl
    · exact type_two c k1 k3 hij k2 k4 hg
  rw [h1]; linarith

/-- the harmonic form in terms of the indices -/
private lemma hform_eq (ts : List TD) (gs : List GD) : hform (n := n) c ts gs =
    ((gs.map fun g => (g.M, g.A)).map fun p => (p.1 : ℝ) *
      ((ts.map TD.q).map fun q => ⟪c.b (tvn n q), c.b (gaut n p.2)⟫_ℝ).sum).sum := by
  simp only [hform, List.map_map]; rfl

private theorem gap_of_cert (hW : ∀ w ∈ W n, c.b w = 0) (hn : 4 ≤ n) {ts4 ts5 : List TD}
    {gs4 gs5 : List GD} (h4 : ts4.map TD.q = tc4) (h5 : ts5.map TD.q = tc5)
    (hgs : gs5.map (fun g => (g.M, g.A)) = gs4.map fun g => (g.M, g.A)) {lam : ℝ} (hlam : 0 < lam)
    (hsup : ∀ g ∈ gs4, Sup 4 (gaut n g.A))
    (c4 : lam * ‖c.b (tvn n (0, 1, true, true))‖ ^ 2 ≤ 2 * hform (n := n) c ts4 gs4)
    (ct : ∀ q ∈ tc4, ‖c.b (tvn n q)‖ ^ 2 = ‖c.b (tvn n (0, 1, true, true))‖ ^ 2)
    (cg : ∀ g ∈ gs4, ‖c.b (gaut n g.A)‖ ^ 2 ≤ 36 * ‖c.b (tvn n (0, 1, true, true))‖ ^ 2)
    (c5 : 5 ≤ n → 0 ≤ hform (n := n) c ts5 gs5) :
    lam ^ 2 * ‖c.b (tvn n (0, 1, true, true))‖ ^ 2 ≤
      (12 * (gs4.map fun g => (g.M : ℝ)).sum) ^ 2 * ‖∑ t ∈ S n, c.b t‖ ^ 2 := by
  set s := ‖c.b (tvn n (0, 1, true, true))‖ with hs
  set v := ∑ t ∈ S n, c.b t with hv
  have hs0 : 0 ≤ s := norm_nonneg _
  have h1 : hform (n := n) c ts4 gs4 + ((n - 4 : ℕ) : ℝ) * hform (n := n) c ts5 gs5 ≤
      (gs4.map fun g => (g.M : ℝ) * ⟪v, c.b (gaut n g.A)⟫_ℝ).sum := by
    rw [hform_eq, hform_eq, h4, h5, hgs, List.map_map, List.map_map]
    have : ∀ l : List GD, (∀ g ∈ l, g ∈ gs4) →
        (l.map ((fun p : ℕ × ℕ => (p.1 : ℝ) *
          (tc4.map fun q => ⟪c.b (tvn n q), c.b (gaut n p.2)⟫_ℝ).sum) ∘ fun g => (g.M, g.A))).sum +
        ((n - 4 : ℕ) : ℝ) * (l.map ((fun p : ℕ × ℕ => (p.1 : ℝ) *
          (tc5.map fun q => ⟪c.b (tvn n q), c.b (gaut n p.2)⟫_ℝ).sum) ∘ fun g => (g.M, g.A))).sum ≤
        (l.map fun g => (g.M : ℝ) * ⟪v, c.b (gaut n g.A)⟫_ℝ).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons g l ih =>
        intro hl
        have i1 := ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
        have i2 := sum_S_ge c hW hn (hsup g (hl g List.mem_cons_self))
        have i3 := mul_le_mul_of_nonneg_left i2 (Nat.cast_nonneg (α := ℝ) g.M)
        simp only [List.map_cons, List.sum_cons, Function.comp_apply] at i1 ⊢
        rw [← hv] at i3
        linarith
    exact this gs4 fun _ h => h
  have h2 : 0 ≤ ((n - 4 : ℕ) : ℝ) * hform (n := n) c ts5 gs5 := by
    rcases Nat.eq_or_lt_of_le hn with h | h
    · subst h; simp
    · exact mul_nonneg (Nat.cast_nonneg _) (c5 h)
  have h3 : (gs4.map fun g => (g.M : ℝ) * ⟪v, c.b (gaut n g.A)⟫_ℝ).sum ≤
      (gs4.map fun g => (g.M : ℝ)).sum * (‖v‖ * (6 * s)) := by
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum fun g hg => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := cg g hg
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ 36 * s ^ 2 := this
      _ = _ := by ring
  set M := (gs4.map fun g => (g.M : ℝ)).sum with hM
  have hM0 : 0 ≤ M := List.sum_nonneg fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx; exact Nat.cast_nonneg _
  have h4 : lam * s ^ 2 ≤ 12 * M * ‖v‖ * s := by nlinarith
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero, mul_zero]; positivity
  · have h5 : lam * s ≤ 12 * M * ‖v‖ := by
      by_contra hcon
      have := mul_lt_mul_of_pos_right (not_le.mp hcon) h0
      nlinarith
    calc lam ^ 2 * s ^ 2 = (lam * s) ^ 2 := by ring
      _ ≤ (12 * M * ‖v‖) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      _ = _ := by ring

end Cert

end

/-! ### The generators and the spectral gap -/

section

open scoped InnerProductSpace
namespace Cert
open FreeGroup Nielsen

variable {n : ℕ}

private lemma tv_not {i : Fin n} {a : Fin n × Bool} (h : a.1 ≠ i) (sd : Bool) (φ :
    MulAut (FreeGroup (Fin n)))
    {i' : Fin n} {b : Fin n × Bool} (hb : b.1 ≠ i') (hφ : φ ∈ W n) (h1 : φ (of i) = of i')
    (h2 : φ (lt a) = lt b) : φ * tv i a sd = tv i' b sd * φ := by
  refine mulAut_ext fun k => ?_
  rw [MulAut.mul_apply, MulAut.mul_apply, tv_of h, tvHom_of]
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left rfl, h1, tv_of hb, tvHom_of, ite_eq_left rfl]
    cases sd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [_root_.map_mul, h1, h2]
    · simp only [↓reduceIte]
      rw [_root_.map_mul, h1, h2]
  · rw [ite_eq_right hk]
    obtain ⟨u, hu⟩ := hφ k
    have hui : u.1 ≠ i' := by
      intro e
      have h3 : φ (of k) = φ (of i) ∨ φ (of k) = φ (of i)⁻¹ := by
        rw [_root_.map_inv, h1, hu, ← e]; exact lt_cases u
      exact hk (of_eq_or (h3.imp (fun h => φ.injective h) fun h => φ.injective h))
    rw [hu, tv_of hb, tvHom_lt hui]

private lemma flp_tv {i : Fin n} {a : Fin n × Bool} (h : a.1 ≠ i) (sd : Bool) :
    flp n i.val * tv i a sd = tv i (opp a) (!sd) * flp n i.val := by
  have h' : (opp a).1 ≠ i := h
  have hfl : flp n i.val (lt a) = lt a := by
    have h3 : flp n i.val (of a.1) = of a.1 := by
      rw [flp_of, ite_eq_right fun e => h (Fin.ext e)]
    rcases lt_cases a with h4 | h4 <;> rw [h4]
    · exact h3
    · rw [_root_.map_inv, h3]
  have hi : flp n i.val (of i) = (of i)⁻¹ := by rw [flp_of, ite_eq_left rfl]
  refine mulAut_ext fun k => ?_
  rw [MulAut.mul_apply, MulAut.mul_apply, tv_of h, tv_of h', tvHom_of]
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left rfl, hi, _root_.map_inv, tvHom_of, ite_eq_left rfl, lt_opp]
    cases sd
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [_root_.map_mul, hfl, hi]; group
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [_root_.map_mul, hfl, hi]; group
  · have hk' : flp n i.val (of k) = of k := by rw [flp_of, ite_eq_right fun e => hk (Fin.ext e)]
    rw [ite_eq_right hk, hk', tvHom_of, ite_eq_right hk]

private lemma mem_S {t : MulAut (FreeGroup (Fin n))} (h : t ∈ S n) :
    ∃ (i : Fin n) (a : Fin n × Bool) (sd : Bool), a.1 ≠ i ∧ t = tv i a sd := by
  classical
  unfold S at h
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
  exact ⟨p.1, p.2.1, p.2.2, (Finset.mem_filter.mp hp).2, rfl⟩

private lemma S_conj {w t : MulAut (FreeGroup (Fin n))} (hw : w ∈ W n) (ht : t ∈ S n) :
    w * t * w⁻¹ ∈ S n := by
  obtain ⟨i, a, sd, h, rfl⟩ := mem_S ht
  -- reduce to the case of a positive image
  have key : ∀ (w : MulAut (FreeGroup (Fin n))), w ∈ W n → ∀ (a : Fin n × Bool) (sd :
    Bool), a.1 ≠ i →
      ∀ i', w (of i) = of i' → w * tv i a sd * w⁻¹ ∈ S n := by
    intro w hw a sd h i' h1
    obtain ⟨b, hb⟩ := W_apply hw a
    have hbi : b.1 ≠ i' := by
      intro e
      have h3 : w (of a.1) = w (of i) ∨ w (of a.1) = w (of i)⁻¹ := by
        have h5 : w (of a.1) = of b.1 ∨ w (of a.1) = (of b.1)⁻¹ := by
          rcases lt_cases a with h4 | h4 <;> rw [h4] at hb
          · rw [hb]; exact lt_cases b
          · rw [_root_.map_inv, inv_eq_iff_eq_inv] at hb
            rw [hb]
            rcases lt_cases b with h6 | h6 <;> rw [h6]
            · right; rfl
            · left; rw [inv_inv]
        rw [_root_.map_inv, h1, ← e]; exact h5
      exact h (of_eq_or (h3.imp (fun h => w.injective h) fun h => w.injective h))
    rw [tv_not h sd w hbi hw h1 hb, mul_inv_cancel_right]
    exact tv_mem_S hbi sd
  obtain ⟨u, hu⟩ := hw i
  rcases lt_cases u with h4 | h4
  · exact key w hw a sd h u.1 (hu.trans h4)
  · have h5 := key (w * flp n i.val) ((W n).mul_mem hw (flp_mem _)) (opp a) (!sd) h u.1 (by
      rw [MulAut.mul_apply, flp_of, ite_eq_left rfl, _root_.map_inv, hu, h4, inv_inv])
    have h6 : w * flp n i.val * tv i (opp a) (!sd) * (w * flp n i.val)⁻¹ = w * tv i a sd * w⁻¹ := by
      have h7 : flp n i.val * tv i (opp a) (!sd) = tv i a sd * flp n i.val := by
        have := flp_tv (a := opp a) (i := i) h (!sd)
        simpa [opp] using this
      rw [mul_inv_rev, mul_assoc w, h7, flp_inv]
      have := flp_sq (n := n) i.val
      calc w * (tv i a sd * flp n i.val) * (flp n i.val * w⁻¹) =
          w * tv i a sd * (flp n i.val * flp n i.val) * w⁻¹ := by group
        _ = _ := by rw [this, mul_one]
    rwa [h6] at h5

/-- the certified inequality: a constant bounding the length of the transvections -/
private def CertGap (n : ℕ) : Prop := ∃ lam C : ℝ, 0 < lam ∧ ∀ (E : Type) [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (c : Coc (MulAut (FreeGroup (Fin n))) E), (∀ w ∈ W n, c.b w = 0) →
    lam * ‖c.b (tvn n (0, 1, true, true))‖ ^ 2 ≤ C ^ 2 * ‖∑ t ∈ S n, c.b t‖ ^ 2 ∧
      ∀ q ∈ tc4, ‖c.b (tvn n q)‖ ^ 2 = ‖c.b (tvn n (0, 1, true, true))‖ ^ 2

/-- the certified inequality gives property (T) for the quotients of the automorphism group -/
private theorem propertyT_of_cert (hn : 4 ≤ n) (h : CertGap n) {H : Type} [Group H]
    (p : MulAut (FreeGroup (Fin n)) →* H) (hp : Function.Surjective p) : PropertyT H := by
  obtain ⟨lam, C, hl, hC⟩ := h
  have hgen : Subgroup.closure ((W n : Set (MulAut (FreeGroup (Fin n)))) ∪ S n) = ⊤ :=
    eq_top_iff.mpr fun φ _ => Nielsen.gen φ
  refine propertyT_of_gap p hp (W n) (S n) (fun t ht => ?_) (fun w hw t ht => S_conj hw ht) hgen
    (l := lam / ((C ^ 2 + 1) * ((S n).card + 1))) (by positivity) fun E _ _ c hc => ?_
  · obtain ⟨i, a, sd, h, rfl⟩ := mem_S ht
    rw [tv_inv h]; exact tv_mem_S (a := opp a) h sd
  · obtain ⟨h1, h2⟩ := hC E c hc
    set s := ‖c.b (tvn n (0, 1, true, true))‖ ^ 2 with hs
    have h3 : ∀ t ∈ S n, ‖c.b t‖ ^ 2 = s := by
      intro t ht
      obtain ⟨i, a, sd, h, rfl⟩ := mem_S ht
      rw [norm_tv c hc (by omega) h sd]
      refine h2 _ ?_
      have : ∀ x y : Bool, ((0, 1, x, y) : ℕ × ℕ × Bool × Bool) ∈ tc4 := by decide
      exact this _ _
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have hs0 : 0 ≤ s := by positivity
    have hv : 0 ≤ ‖∑ t ∈ S n, c.b t‖ ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h4 : (0 : ℝ) ≤ (S n).card := Nat.cast_nonneg _
    calc lam * ((S n).card * s) = (S n).card * (lam * s) := by ring
      _ ≤ ((S n).card + 1) * (C ^ 2 * ‖∑ t ∈ S n, c.b t‖ ^ 2) := by
          refine mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ ≤ _ := by nlinarith [mul_nonneg hv h4, mul_nonneg hv (sq_nonneg C)]

end Cert

end

/-! ### Packed tables -/

section

namespace Cert
open FreeGroup Nielsen

/-! #### packed tables -/

/-- the blocks of a packed table, least significant first -/
private abbrev Blocks := List ℕ

/-- pairs of orbits, each with the position and the number of its cells -/
private abbrev OrbitPairs := List (ℕ × ℕ × ℕ × ℕ)

/-- join blocks of `w` bits, least significant first -/
private noncomputable def jn (w : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x (Nat.shiftLeft ih w)) l

/-- entry of a packed table -/
private noncomputable def gt (w T i : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul w i))
    (Nat.pow 2 w)

/-- entry of a large packed table, through blocks of `s` entries -/
private noncomputable def gt2 (w s T i : ℕ) : ℕ :=
  fc (Nat.div i s) fun b => gt w (gt (Nat.mul w s) T b) (Nat.mod i s)

/-- the entries of a packed row -/
private noncomputable def unp (w : ℕ) (k : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih x => Nat.mod x (Nat.pow 2 w) :: ih (Nat.div x (Nat.pow 2 w))) k

/-- image of a word, relabelled by the table `w`, under the table `A` -/
private noncomputable def appW (A w fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ s => s)
    (fun _ ih x s => Bool.rec
      (ih (Nat.div x 16) (pushV 4 (slot A (img w (Nat.mod x 16))) s)) s (Nat.beq x 0)) fuel

/-- the words of `A ∘ w ∘ B`, up to inversion of the letters, as a sequence of digits in which `1`
ends a word -/
private noncomputable def dW (m A B w : ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i ih => fc (appW A w 4 (slot B (Nat.add (Nat.mul 2 (Nat.sub m i)) 1)) 0) fun s =>
      Nat.add s (Nat.shiftLeft (Nat.succ (Nat.mul 16 ih))
        (Nat.mul 4 (Nat.succ (Nat.div (Nat.log2 s) 4))))) k

/-- the words of a class, computed from a pair of orbits, a permutation and signs -/
private noncomputable def cW (m : ℕ) (A A' pc sm : ℕ → ℕ) (T k : ℕ) : ℕ :=
  fc k fun k => fc (gt 22 T k) fun y =>
    dW m (A' (Nat.mod y 32)) (A (Nat.mod (Nat.shiftRight y 5) 32))
      (Nat.xor (pc (Nat.mod (Nat.shiftRight y 10) 128)) (sm (Nat.shiftRight y 17))) m

/-! #### checkers -/

/-- the composite of nibble codes -/
private noncomputable def cmp (ra : ℕ) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih x y => band (Nat.beq (Nat.mod y 16) (gt 4 ra (Nat.mod x 16)))
      (ih (Nat.div x 16) (Nat.div y 16))) k

private lemma gt_eq (w T i : ℕ) : gt w T i = T / 2 ^ (w * i) % 2 ^ w := by
  change (T >>> (w * i)) % 2 ^ w = _
  rw [Nat.shiftRight_eq_div_pow]

private lemma gt_div (x i : ℕ) : gt 4 (x / 16) i = gt 4 x (i + 1) := by
  rw [gt_eq, gt_eq, Nat.div_div_eq_div_mul, show 4 * (i + 1) = 4 + 4 * i by ring, pow_add]
  norm_num

private lemma cmp_spec (ra : ℕ) : ∀ (k x y : ℕ), cmp ra k x y = true → ∀ j < k,
    gt 4 y j = gt 4 ra (gt 4 x j) := by
  intro k
  induction k with
  | zero => intro x y _ j hj; omega
  | succ k ih =>
    intro x y h j hj
    obtain ⟨h1, h2⟩ := band_iff.mp h
    cases j with
    | zero =>
      have e : ∀ z, gt 4 z 0 = z % 16 := fun z => by rw [gt_eq]; simp
      rw [e, e]; exact beq_true h1
    | succ j =>
      have := ih (x / 16) (y / 16) h2 j (by omega)
      rwa [gt_div, gt_div] at this

/-- check of the multiplication table through nibble codes `cd` -/
private noncomputable def mtB (m N : ℕ) (cd : ℕ → ℕ) (mt : ℕ → ℕ → ℕ) : Bool :=
  allN (fun a => allN (fun b => band (Nat.ble (Nat.succ (mt a b)) N)
    (cmp (cd a) m (cd b) (cd (mt a b)))) N) N

/-- the permutation tables, from checks -/
private lemma ptab_of {m N : ℕ} (hm : m ≤ 7) {pc inv cd : ℕ → ℕ} {mt can : ℕ → ℕ → ℕ}
    (h1 : ∀ q < N, validW m (pc q) (pc (inv q)) = true)
    (h2 : ∀ q < N, ∀ j < m, img (pc q) (2 * j + 2) % 2 = 0 ∧ sgm pc q j = gt 4 (cd q) j)
    (h3 : ∀ q < N, inv q < N) (h4 : mtB m N cd mt = true)
    (h5 : ∀ l ≤ m, ∀ a < N, can l a < N ∧ ∀ j < l, gt 4 (cd (can l a)) j = gt 4 (cd a) j) :
    PTab m N pc inv mt can where
  valid := h1
  even q hq j hj := (h2 q hq j hj).1
  inv_lt := h3
  mt_lt a ha b hb := by
    have := band_iff.mp (allN_spec (allN_spec h4 a ha) b hb)
    exact Nat.le_of_ble_eq_true this.1
  mt_spec a ha b hb j hj := by
    obtain ⟨g1, g2⟩ := band_iff.mp (allN_spec (allN_spec h4 a ha) b hb)
    have g3 := cmp_spec _ _ _ _ g2 j hj
    have hlt : gt 4 (cd b) j < m := by
      rw [← (h2 b hb j hj).2]
      obtain ⟨-, -, -, -, h5⟩ := validW_iff (h1 b hb) (2 * j + 2) (by omega)
      have h6 := h5 (by omega) (by omega)
      have h7 := (h2 b hb j hj).1
      unfold sgm; omega
    rw [(h2 _ (Nat.le_of_ble_eq_true g1) j hj).2, g3, (h2 b hb j hj).2, (h2 a ha _ hlt).2]
  can_lt l hl a ha := (h5 l hl a ha).1
  can_spec l hl a ha j hj := by
    rw [(h2 _ (h5 l hl a ha).1 j (by omega)).2, (h5 l hl a ha).2 j hj, (h2 a ha j (by omega)).2]

end Cert

end

/-! ### Certificate data for four generators -/

section

namespace Cert

/-- letter tables of the permutations -/
private def pcL4 : Blocks := [
  0xfedcba7654983210fedcba5498763210fedcba9854763210fedcba7698543210fedcba9876543210,
  0xfedcba3298765410fedcba9832765410fedcba7698325410fedcba9876325410fedcba5476983210,
  0xfedcba9832547610fedcba5498327610fedcba9854327610fedcba3276985410fedcba7632985410,
  0xfedcba5476329810fedcba7654329810fedcba3254987610fedcba5432987610fedcba3298547610,
  0xfedcba3254769810fedcba5432769810fedcba3276549810fedcba7632549810]

/-- packed form of `pcL4` -/
private noncomputable def pcT4 : ℕ := jn 320 pcL4

/-- nibble codes of the permutations -/
private def cdL4 : Blocks := [
  0x203100000321000030210000230100003201000012300000213000001320000031200000231000003210,
  0x21300002013000012030000210300000132000010320000031200003012000013020000310200000231,
  0x12300001023]

/-- packed form of `cdL4` -/
private noncomputable def cdT4 : ℕ := jn 352 cdL4

/-- inverses of the permutations -/
private def ivL4 : Blocks := [
  0x1711150f0b091610140e0a08130d120c0706050304020100]

/-- packed form of `ivL4` -/
private noncomputable def ivT4 : ℕ := jn 320 ivL4

/-- multiplication table of the permutations -/
private def mtL4 : Blocks := [
  0x1514131209080b0a060703020504000117161514131211100f0e0d0c0b0a09080706050403020100,
  0xc0d0100040502031514171612130b0a0908070611100f0e0d0c04050100030211100f0e0d0c1716,
  0xf0e11100c0d09080b0a06071716151413120203000105040b0a090807061514171612130f0e1110,
  0xd0c0f0e0504030201000b0a0908070609080b0a06070f0e11100c0d151417161213000102030405,
  0xf0e0a0b0706090810110d0c0f0e16171312151403020504000109080b0a06071617131215141011,
  0x504030201001312161714150d0c10110e0f07060a0b080913121617141505040302010010110d0c,
  0x10110e0f131216171415060708090a0b0d0c10110e0f030205040001161713121514080906070b0a,
  0x2030f0e11100c0d1415121317160a0b0706090804050100030211100f0e0d0c0302050400010d0c,
  0x1213141516170405010003020a0b0706090810110d0c0f0e0a0b0706090814151213171601000405,
  0x40502031415121317160e0f0c0d111004050100030212131415161707060a0b08090d0c10110e0f,
  0x50417161514131201000405020307060a0b08091213141516170c0d0e0f101107060a0b08090100,
  0x80906070b0a0e0f0c0d11100001020304051514171612130e0f0c0d1110080906070b0a02030001,
  0xe0f1011060708090a0b1312161714150c0d0e0f1011020300010504080906070b0a161713121514,
  0x1011121314151617060708090a0b0001020304050e0f0c0d11101415121317160203000105040c0d,
  0x102030405060708090a0b0c0d0e0f]

/-- packed form of `mtL4` -/
private noncomputable def mtT4 : ℕ := jn 320 mtL4

/-- representatives of the permutations with given first images -/
private def cnL4 : Blocks := [
  0xc0c0c0c060606060606000000000000000000000000000000000000000000000000000000000000,
  0x70605040302010016161414121210100e0e0c0c0a0a080806060404020200001212121212120c0c,
  0x17161514131211100f0e0d0c0b0a0908070605040302010017161514131211100f0e0d0c0b0a0908]

/-- packed form of `cnL4` -/
private noncomputable def cnT4 : ℕ := jn 320 cnL4

/-- letter tables of the sign changes -/
private def smL4 : Blocks := [
  0x110000000000000000111100000000000011000000000000000011000000000000000000,
  0x11000011000000001100000000000000001111110000000000111100000000000011001100,
  0x11111100000000001111001100000000111100000000000011001111000000001100110000, 0x1111111100]

/-- packed form of `smL4` -/
private noncomputable def smT4 : ℕ := jn 320 smL4

/-- offsets of the cells -/
private def ofL4 : Blocks := [
  0x150000001400000012000000100000000e0000000c00000008000000060000000400000000,
  0x32002e002c0028002600220020001c001800140012000e000c0008000400000000001900000017,
  0x2c002800240020001c001800140010000c000800040000004600440042003e003c003800360034,
  0xa000000080000000400000000005c005800540050004c004800440040003c003800340030,
  0x14000c0008000000000022000000200000001e0000001c0000001800000014000000120000000e,
  0x740070006c006800640060005c00580054004c00480040003c00380034002c00280020001c0018,
  0x980090008800800078007000680060005800500048004000380030002800200018001000080000,
  0x1c0000001800000014000000100000000c00000008000000040000000000b800b000a800a0,
  0x58005000480040003800300028002000180010000800000000002c000000280000002400000020,
  0x70006000500040003000200010000000b800b000a800a000980090008800800078007000680060,
  0x170016001500140013001200110010000f000e000d000c000b000a000900080]

/-- packed form of `ofL4` -/
private noncomputable def ofT4 : ℕ := jn 320 ofL4

/-- masks of the sign changes -/
private def mkL4 : Blocks := [
  0x2030103020302030303010301030303000000020001000000020001000200020003000100010003,
  0x30001000500030303030303030303030303030303030303030303030303030201020301030201,
  0x6050603050306050607050706030607030705030507030700040002000100040006000500020006,
  0x60005000a00060003000900050003070707070707070707070707070707070707070707070707,
  0xf0f0f0f0f0f0f0f0e0d0e0b0d0b0e0d0e070d070e0b0e070b070d0b0d070b07000c000a0009000c,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f]

/-- packed form of `mkL4` -/
private noncomputable def mkT4 : ℕ := jn 320 mkL4

/-- tables of the orbit representatives -/
private def oAL4 : Blocks := [
  0xf000e000d000c000b000a0009000800070006000500040035004200000000,
  0xf000e000d000c000b000a0009000800070006005700640035004200000000,
  0xf000e000d000c000b000a0009000800370062000500040035004200000000,
  0xf000e000d000c000b000a0009000800070006035504420035004200000000,
  0xf000e000d000c000b000a0009000800070006043504250035004200000000,
  0xf000e000d000c000b000a0009000800070006005700640037006200000000,
  0xf000e000d000c000b000a0009000800570064000500040035004200000000,
  0xf000e000d000c000b000a0009000800790086000500040035004200000000,
  0xf000e000d000c000b000a0009000800070006053706240037006200000000,
  0xf000e000d000c000b000a0009000803570642000500040035004200000000,
  0xf000e000d000c000b000a0009000800070006000500040355044200000000,
  0xf000e000d000c000b000a0009000800070006053706240003000200000000,
  0xf000e000d000c000b000a0009000803750462000500040003000200000000,
  0xf000e000d000c000b000a0009000800790086005900840039008200000000,
  0xf000e000d000c000b000a0039008200370062000500040035004200000000,
  0xf000e000d000c000b000a0079008600070006005700640037006200000000,
  0xf000e000d000c000b000a0009000804750465000500040035004200000000,
  0xf000e000d000c000b000a0009000805750464000500040035004200000000]

/-- packed form of `oAL4` -/
private noncomputable def oAT4 : ℕ := jn 256 oAL4

/-- tables of the inverses of the orbit representatives -/
private def oBL4 : Blocks := [
  0xf000e000d000c000b000a0009000800070006000500040034005200000000,
  0xf000e000d000c000b000a0009000800070006005600740374056200000000,
  0xf000e000d000c000b000a0009000805270634000500040034005200000000,
  0xf000e000d000c000b000a0009000800070006002500430343025200000000,
  0xf000e000d000c000b000a0009000800070006003400520352034200000000,
  0xf000e000d000c000b000a0009000800070006005600740036007200000000,
  0xf000e000d000c000b000a0009000800470065000500040034005200000000,
  0xf000e000d000c000b000a0009000800780096000500040034005200000000,
  0xf000e000d000c000b000a0009000800070006005200340036007200000000,
  0xf000e000d000c000b000a0009000800270063000500040034005200000000,
  0xf000e000d000c000b000a0009000800070006000500040344055200000000,
  0xf000e000d000c000b000a0009000800070006056203740003000200000000,
  0xf000e000d000c000b000a0009000802740563000500040003000200000000,
  0xf000e000d000c000b000a0009000800780096005800940038009200000000,
  0xf000e000d000c000b000a0529083405270634000500040034005200000000,
  0xf000e000d000c000b000a0069008700070006005600740036007200000000,
  0xf000e000d000c000b000a0009000805740564000500040034005200000000,
  0xf000e000d000c000b000a0009000804740565000500040034005200000000]

/-- packed form of `oBL4` -/
private noncomputable def oBT4 : ℕ := jn 256 oBL4

/-- support cutoffs (lengths of initial generator segments) for the representatives -/
private def lnL4 : Blocks := [
  0x30304040403030203030403030202030302]

/-- packed form of `lnL4` -/
private noncomputable def lnT4 : ℕ := jn 320 lnL4

/-- labels of the classes of the representatives -/
private def kcL4 : Blocks := [
  0x3200a0061a00901a0000d0020000b00a0800c002000060001a00700c3000900a0000a00418008,
  0xc3805e0083805f01c5806201c3003901a1006300c3000500a1800400200001]

/-- packed form of `kcL4` -/
private noncomputable def kcT4 : ℕ := jn 320 kcL4

/-- radii of the orbits -/
private def rdL4 : Blocks := [
  0x30303030302020202020202020202020201]

/-- packed form of `rdL4` -/
private noncomputable def rdT4 : ℕ := jn 320 rdL4

/-- labels of the cells -/
private def ceL4 : Blocks := [
  0x3800028e000091800020602007180001c6000063810014e040043800014e00004100000c0000021800004000000,
  0x38000384380087810034e0400c381002ce0200a3808025e0000d3800030e0000b3808028e020093810028e04009,
  0x3810048e040117800059e000153800050e000133800048e000113010040e0400f38100384500083000040e0000f,
  0x380006ce0001a3870010e040193810060e040173860010e000193800060e000177810059e040153810050e04013,
  0x3800088e000213800080230004781007de0401e3810074e0401c381006ce0401a780007de0001e3800074e0001c,
  0x381008024800478000b5e0002c78000ade0002a78000a5e0002818e0024e000273800098e000257800091e00023,
  0x78100b5e0402c78100ade0402a78100a5e040281940024e040273810098e040257810091e040233810088e04021,
  0x38003e0e000f770003d9e000f578003d0e2400430003ccc000f238003c4e000f038003bce000ee1880004000000,
  0x78083fde020fe78083f5e020fc78003fde000fe78003f5e000fc38001dce020fb38003ece000fa38003e4e020f8,
  0x7800425e00108380023ce0008e380841ce02106380041ce001063800414e00104780040de001027800405e00100,
  0x7800449e001117800441e0006e380043ce0010e3800434e0207d3800430e0010b3800428e020707800241e02109,
  0x3808438e0210b3808434e0210a38001f4e000707800469e001197800461e001177800459e001157800451e00113,
  0x10c0014e000303800478e0211c38080c0e0011d3800470e0011b7808459e021147808455e02113380843ce0210c,
  0x7808441e0206e78004a1e001277800499e001257800491e02123780048de0012278e008de001217800481e0011f,
  0x78004b1e0012b78004a9e0012978e808de021207808485e0211f7808469e021197808461e021177808449e02111,
  0x180808005000438000bce0002e180808003800478001e9e0212e78004b9e0012d78084a1e02126780849de02125,
  0x78100cd60202338100c8e0403131200c0e1c00578000cd60202338000c8e0003130c00c0e1800538100bce0402e,
  0x61400a1e0003900e0020e00038200003cc000370140028e0403638100d4e0403400e0028e0003638000d4e00034,
  0x3800104e0004078000fde0003e38000f4e0003c38000ece0003a60e00a1e040390140020e04038201003cc04037,
  0x78100fde0403e38100f4e0403c38100ece0403a7800121e000477800119e000457800111e00043380010803200a,
  0x38004c0e0012f3800154e0004c7810121e040477810119e040457810111e04043381010803200a3810104e04040,
  0x38004ece0013a38004e4e021383800234e0008c78004dd00a13678004d583204638004d083213338004c8e00131,
  0x7800521e001477800519e001457800511e001437800509e00091003850400e14078004fde0013e38004f4e0213c,
  0x3000544c00150189008dc4a14f7818539c4a14d188005c6200183800530e02031380052ce0014a3800524e02032,
  0x3890015e0015a7800565c00158780055de001567800271e0009b108000c0200023800554e00154380054ce00152,
  0x181859060616310881f8e00162002858400a16018081bce0015f3800578e0015d7800571e0015b780027ce3c033,
  0x78001ede0016e78005b5e0016c38005ace0016a00c814803205a38001e0e0016938005a0e001677800599e00165,
  0x78005ede0017a78005e500a17878005dde0017678001b5e0017578005d1e0017378005c9e0017178005c1e0016f,
  0x780061de001867800615e00184780060ce120a87800609e00181780060183204778c85fd23a17e78005f5e0017c,
  0x31204a8c4812918014a4e00528180149ce0052638c03c460000138c03c0000000780062de0018a7800625e00188,
  0x7808285e020a078094b960402438014b4e0252c38014b0e0052b38014a8e000193808064e180047800279e0009d,
  0x38094c4e0208138014c4e0008138014c0e0052f5801015e0040978c03d4e040047800285e000a078014b9618024,
  0x380822ce1a00a38014e0e0253738014d8e002c338014d4e005347800211e0253378014cde00532380020861800b,
  0x38014dce02534780150503001f7801501e0053f40c0055e0053e78014f5e0053c78094ede0031b78094e9e02539,
  0x3801514e00544380150ce0054240c8055e0253d78094f9e0253c380022ce025363860028e022c338094e0e02535,
  0x78005e1e0054c7120245e0254b780152de0054a7809525e02548780151de025463800224e0254500c0020e02543,
  0x7801525e025477801521e00546780950503201f7809501e0253f78014ede0231b78014e9e005397801539e0054d,
  0x18001242000087801555e025547801551e005537809539e021787809535e0254c7801549e005517801541e0054f,
  0x3810148e040513800148e000511860008600050000013c60004e006813403a04c006813403a04c180012c60004a,
  0x3800638e0018d3800630418005781014c650036294009c81a01820680c5e0005318e00d8a38027206806081a031,
  0x3800668e001993800660e0005c30e8230e001973800658e001957800651e001933800648e001913800640e0018f,
  0x780069de001a67800695e001a418e00b8e001a33800688e001a13800680e0019f3800678e0019d7800671e0019b,
  0x7801571e0055b3801568e0055938c065803a08c3801560e00557380155803001178006a5e001a8014853d23a15b,
  0x3800010e005673801598e005657801591e005633801588e001613801584e005601860084e0055f3801578e0055d,
  0x204800000078015c1e0056f78015b9e0056d414848181e0a078015b1e0056b38015a8e0056900c0074e00568,
  0x3812068e048193802068e00819180021860281818020606008173812058e048153802058e008151802050600813,
  0x100012c0000071800150000008781206c01c52b0940478e0281a380a065e0081b00614ac23811e380a068e02819,
  0x386805ce1a0323810168e040593800168e00059106000c60005818681386000570028158c3a0550028158c3a055,
  0x38006b0e001ab3000638c3203038006a8018005781016c6500342940094e1a01738680c9e0005b18e00d0a38025,
  0x78006e1e001b738006d8e001b538006d0e0006720e8234e001b338006c8e001b178006c1e001af38006b8e001ad,
  0x3148535e3a15c7800709e001c17800701e001bf18e00bce001be38e8684e001bd38006f0e001bb38006e8e001b9,
  0x3869574e0057978015e1e0057738015d8e0057538015d0c3a08d38015cce0057238015c40300127800711e001c3,
  0xc006ce005811800010e02019380160060056578015fde0057e38015f4e0016038015f0e0057b1860088e0057a,
  0x180207860081d18020700180017801625e00588780161de00586714847de1e0a17801615e00584380160ce00582,
  0x3802098e008253812090e048233802090e00823180002060204918020886008213812080e0481f3802080e0081f,
  0x3802434e0090c0002050600001180242c000000781209c01c52c0940470e048263812095e0082700614b023811c,
  0x18614b4e3811b380a444e029103812444e049103802444e00910180021c60290f180243c60090e3812434e0490c,
  0x40050810041180802421005c0020050808041180802420805c781244861c52d394046ce02911380a441e00912,
  0x186802420805c7810185e04060301017ce0405e38101744280087800185e00060300017ce0005e3800174420008,
  0x18280d860a03429000b4a440441888024e0a02618280d860a0340040050810041186802421005c0020050808041,
  0x1828024e2202618880d86220347800185e00060300017ce0005e380017442000829600b4a5c0441888024e0a026,
  0x18880d86220347810185e04060301017ce0405e3810174428008780018de0006278280a4e0e03929000b4a44044,
  0x380071861808d10881cc022072380071461808f780018de0006278280a4e0e03929600b4a5c0441828024e22026,
  0x10280dcc000cd3800378e000dd18280e0e001cc188001c620006780072de001ca00a81d5e001c93800720e001c7,
  0x380071461808f20482508120b8485874d2161d2016834880e0a40168744e260097800741e001cf7800739e001cd,
  0x380075ce001d63868754e001d4780072de001ca00481d5e001c93800720e001c7380071861808d10281cc00a072,
  0x7800784a4a06058881d1e001e0780077de001de7800775e001dc181876de001da30081c062206f3868764e001d8,
  0x7800741e001cf7800739e001cd10880dcc000cd3800378e000dd18880e0e001cc188001c620006780078de001e2,
  0x7800795e001e47800775e001dc187876de001da30681c060a06f3808764e001d8380075ce001d63808754e001d4,
  0x20a825082a0b848b874d22e1d201783488260a40178744e0e00918880e5e0009a78002ede000ba780079de001e6,
  0x78002ede000ba780079de001e67800795e001e4780078de001e27800784a5206058281d1e001e0780077de001de,
  0x7801641e0058f7138a25e002ba380163883258d3801630e0058b3868a0c63a0093801628e2204d18280e5e0009a,
  0x7138785e000687801655e0059458681d1e00221380164ce0059238001c8e0059118681c4c1a1c6002002020208c,
  0x380163883a58d3801630e0058b3808a0c6320093801628e0a04d7809669e025997801660046075780165de00596,
  0x7801675e0059c180002062200f182801d6060df380966c6000cc38012306000cb7801641e0058f7158a25e002ba,
  0x18081c4c021c6002002021a08c7801689e3a5a17801681e0059f18980a1e000bc582826560a09858b8629e0059e,
  0x188801d61e0df386966c6000cc38012306000cb7801655e0059458081d1e00221380164ce0059238001c8e00591,
  0x780168cc1209349500b0c120b9389802804e0e73838294c0e0a35858629e0059e7801675e0059c180002060a00f,
  0x7801681e0059f18380a1e000bc58882656220987869669e1a5997801660042075780165de005967158785e00068,
  0x380098ce0061c30c81c0e00828780168cc2a09349500b0c2a0b938380280560e73898294c260a37801689e325a1,
  0x3810344e040e63811a2462200a78020a9e008293800344e000e63801a2462200a381098ce0461c30c81c0e04828,
  0xc81c8e0082d38020b0e0082b381098ce0461c30e81c0e04828380098ce0061c30e81c0e0082878120a9e04829,
  0x78020a9e008293800344e000e63801a2460a00a7810905e045d200c81c8e0482d38120b0e0482b7800905e005d2,
  0x3810344e040e63811a2460a00a196826425a0c178020bce0282e7800905e005d200e81c8e0082d38020b0e0082b,
  0x18081bce00913196826425a0c178020bce0282e7810905e045d200e81c8e0482d38120b0e0482b78120a9e04829,
  0x3811a20e2200a7802455e00914200034400a0353801a20e2200a3810b38e0466818081bce049133800b38e00668,
  0x380245ce009163810b38e0466818681bce049133800b38e0066818681bce009137812455e04914201034400a035,
  0x20003440220353801a20e0a00a78108f5e045d310c81cce04918381245ce0491678008f5e005d310c81cce00918,
  0x3811a20e0a00a1968261e000c27802468e0291978008f5e005d310e81cce00918380245ce009167802455e00914,
  0x1968261e000c27802468e0291978108f5e045d310e81cce04918381245ce049167812455e049142010344022035,
  0x1808144e009e77802799e189e5780279421409b200031c0000d7286031400800228003140200023802790000000,
  0x78088a5e020ab08581ede026b578008a5e000ab08501ede006b530001dcc0016930085a4e205303800030600051,
  0x780279421409b200031c0000d7286031400800228003140200023802790000000700025de000b47800254e2400b,
  0x78608a5e180ab08b01ede186b530601dcc18169386003061805130085a4e085301808144e189e77802799e189e5,
  0x30685a4e2053038000306000511868144e009e7706025de180b47860254e0c00b78088a421607b78082ade026b5,
  0x30601dcc18169386003061805130685a4e085301868144e189e778008a5e000ab08501ede006b530001dcc00169,
  0x8b81ede1a6b579501e8e5416e39385b862453279301e8e4c16e39385b860c53278608a5e180ab08b01ede186b5,
  0x706025de180b47860254e0c00b78688a422e07b78682ade1a6b5700025de000b47800254e2400b78688a5e1a0ab,
  0x3810190228008300019400005e380019022000879501e8e5416e39585b862453279301e8e4c16e39585b860c532,
  0x78101a40280682040100010013084019ce0406678001a40200682020100008013082019ce00066301019400405e,
  0x31600b0c5c0431800198608067102004cc0804000e8028e02035180809c60202500e8028e02035180809c602025,
  0x200017840006560e80a160202820e809483a02700e80d4e0200a31000b0c440431810198610067104004cc10040,
  0x60e80a160202820e809483a02700e80d4e0200a291010ca4002c50a01a06040696140188a380621880020600064,
  0x38007a4e001e800e801c620008297010ca5802c50801a060006960e0188a5006218a00206040642010178404065,
  0x2871ce001f11860238e001f038007bce001ee70007b5c4a0e778007b083e00a30007acc001ea00d837c80200f,
  0x78007f1e001fb78007e9e001f978007e1e001f778007d9e001f540482c90160be78007d02121f31860230e001f2,
  0x38007c861808c7868201e002057800811e0020338681f800a07d3800808e002013800800e001ff38007f8e001fd,
  0x38007d4e001f638007dce001f8780081ce4a1e2780081860606838007b8e001ef38007c061808e38007c4e321c7,
  0x7800835e0020c38007f4e001fe38007fce002003800804e0020238c81f402207e780082de0020a7800825e00208,
  0x19580a1e240bc3808304e380c2188002060200738007a0e001e918e803d60e0df30007a8c001eb780083de0020e,
  0x3800838e0020f380080ce0020438008150220803800820e002093800828e0020b38007e4e001fa38007ece001fc,
  0x61187cce001f429082f8a460b278e030803a0c158902f1a520283818028e001ec017839cc001ed3800830e0020d,
  0x71288180340603801694e000731809644e005a438c87c8e0007c1828234e0008840f81a0e002064978788e00207,
  0x78016bde005ae78016b5e1a07538016b0e005ab18696a8e005a938016a0e1a056008969ce1a07f7801698e06596,
  0x1801324e004c638c037860000738c037460000678016d1e005b37800881e005b278016c5e005b07800ae5e00321,
  0x881fce1a5a70088158e005a838016a48225aa38016ace005ac00f80a5e020a231202ecc480ba00e804003a00e,
  0x3808038c0201078016ede005ba78016e5e005b83800c84e002b938016c0e005b178016dd8265a178016d9e005b5,
  0x380169083a59138001cce005a520f8025e060a47800cf960044e1800018e300dd180001ce300de38013186004c9,
  0x38016e8e005bb38016c8e0022038016cce005b478016f14120b151500b54160bd380022083208d38001f000a1f2,
  0x20d018005e20660f9658e005a61801138e0033e20f8290e0600939202e8e480bb40e828960602938016e0e005b9,
  0x3800ce003a00938016d4e005b63879684e005b740881d4e005ad38016b8e005af39082f565402d39182c4e005bc,
  0x38120c8e0483178020d1e00833380186ce0026238020c8e0083138120c0e040e53810ce003a00938020c0e000e5,
  0x180098860061b38681c800482d38120d8e0483538681c800082d38020d8e0083578120d1e04833381186ce04262,
  0x18020d460083620020b40220727810901e045d018120c4604832181098860461b7800901e005d018020c4600832,
  0x20120b4022072181174060424018120cc60483441402ec2380bb3808024600338180039460083018120dde00837,
  0x180174060024018020cc60083440e02ec2500bb3808024604338181039460483018020dde0483718120d4604836,
  0x7802479e0091d380199ce002cd3802470e0091b20120c00020263810cdc83a00920020c00020263800cdc83a009,
  0x38681cce049213812480e0491f38681cce009213802480e0091f7812479e0491d381199ce042cd3812470e0491b,
  0x180248402207378108f1e045d1181246c60491c1810b3460466778008f1e005d1180246c60091c1800b34600667,
  0x181174460423c181247460491e71402e8e380ba180802460033738e80980008301812489e00922180247c600920,
  0x180247460091e70e02e8e500ba180802460433738e80980048301802489e04922181247c6049201812484022073,
  0x780089de003bd71701e9e00386300059cc000fb20e94c400a0781800164e0007938027a0e00076180174460023c,
  0x78027a9e009e970002d5e0009678002cc62400c102000ce180d62860318a000c618200046200013800358420003,
  0x306059cc180fb1860164e1807920e94c400a07838627a0e1807678002a9e002287801ad1e0038738627a5e009eb,
  0x78602cc60c00c108000ce000d618800046080012800318a180c63860358408003786089dc5807a7860ef5e18386,
  0x38601e461805930603ecc1816778602a9e182287861ad1e1838738027a4e009ea38027ade189e970602d5e18096,
  0x38001e460005938c81e060253130003ecc0016779281ed60653371304b8c4c16c38601d8e189e838c81e0602531,
  0x3860e1ce186b438608a0e180aa3800e1ce006b438008a0e000aa79281ed60653371504b8c5416c38001d8e009e8,
  0xf94cc25e07b3800e19e5c07a3800ef4e0022739305b1e4c12e00f94cc25e07b3860e18e183bd79601e8e18227,
  0x1802a98e00aa518e00080000003830030e180b33860258c180b53890030e000b33800258c000b539505b1e5412e,
  0x285a00080fa380020ce02aa93802aa4e00aa8700030c0080b4780031003c00b1002a9c038aa6002035c000002,
  0x7802ab0038aab7802aade00aaa7800ef1e002267800e15e006b67808ef1e022267808e15e026b620e0208008168,
  0x205a08380827810211c4a16d71205b4c4812d180020803808338c85a0038aa938c05a003aaa938c03e8038aa8,
  0x3801ad8e003853800898e003bc41704b5e4a16d01705b483c0843802aa0e00aa900eaaa4e0008300203e8e32168,
  0x3808e14e023bc00e2aa0e300fa380aaa4e3016800e2aa400a16800e020c60008200e0ef003838500e08980386b6,
  0x181002ce300b440e03110380c300000006380023802a94600aa600000080080d700e2a98400aa73809ad8e02226,
  0xe889803a6b639204b5e4816d01785b560408440e1ad903822640e0e150383bc3802aa8e00aab40e2aace00aac,
  0x40e9ad903a38540e889903a3bc00e030c0380c478c02d0e0400b20f002ce000c440202d0c000c300e8ef003a385,
  0x48201b920806d70101b180406b78101a844000870001b180006b78001a845800800f021025c16d09785b525c12d,
  0x2050184010069380818102a068404005981004548401b921006d2030184008069380818102a0684020059808045,
  0x38180fce0603e404005981004548401b921006d7870034a58053390814ca5805b7860034a40053390814ca4005b,
  0x39080ace4202a39180fce4603e38080ace0202a38180fce0603e402005980804548201b920806d38080ace0202a,
  0x78001a845800838080b4e0202c3818110e060432050184010069390818105606839080b4e4202c3918110e46043,
  0x39080b4e4202c3918110e4604339080ace4202a39180fce4603e7860034a40053380814ca4005b70001b180006b,
  0x380814ca5805b70101b180406b78101a844000838080b4e0202c3818110e0604320301840080693908181056068,
  0x780085de002163890030e2400b7000855c00214780084de002127800845e002103890028e240097870034a58053,
  0x780088de00222303872cc0e1f73908885e42220780087de0021e7800875e0021c700086dc0021a7800865e00218,
  0x78008bde0022e78008b561809178008b1e0022b78008a961809030388a4c0e228300089c016226187889402a224,
  0x20688ec81a23a78008e5e0023838688dce1a2363818114c0e23500588d00162333818119e0023278008c5e00230,
  0x78008b1e0022b78008a96180903868181012068206890481e24078008fde0023e38688f4e1e23c58601b961806d,
  0x7800875e0021c780091de00246780091404e0807800911e002437800908e4207478008bde0022e78008b5618091,
  0x780093de0024e7800935e0024c780092de0024a7800925e0024830c872cc321f73808885e02220780087de0021e,
  0x7800955e00254312894ce522527800945e00250780093de0024e7800935e0024c780092de0024a7800925e00248,
  0x3918121e0025a7800965e002583918114c3223500e88d003a2333918119e0023278008c5e00230312895ce52256,
  0x39688dce5a2367000855c00214780084de002127800845e002103890028e24009391811de0025d7800971e0025b,
  0x780091de0024678009140220807800911e002437800908e0207458601b961806d21688ec85a23a78008e5e00238,
  0x300089c03a2261978894056224780088de00222381811de0025d7800971e0025b3818121e0025a7800965e00258,
  0x780085de002163890030e2400b309895ce2e2567800955e00254309894ce2e2527800945e0025030c88a4c32228,
  0x4880241220091396818103e068216890485e24078008fde0023e39688f4e5e23c700086dc0021a7800865e00218,
  0x196971c04e5c6196971404e5c4780170de005c239181d00560807801705e005c078016fde005be78016f4c3222d,
  0x387974481e5d0780173c80c0617801738008069386973481a5cc386972c81a5ca78017250080167801721808045,
  0x780176cc321ca7800200c321f87869769e005d97869761e1a5d77801759e003107801755e005d4386974c81a5d2,
  0x7801791e005e33918054e46016780178803a5e17801780c325df7801778c325dd7801770e0259478001d5e025b4,
  0x7969769e005d97969761e5a5d77801759e003107801755e005d43918078e4601f78017a1e005e77801799e005e5,
  0x396972c85a5ca780172500801678017218080457800b0002a31b7800afde0031c38182a5c260a8381829ce060a6,
  0x78017b16005eb78017a96005e93810029e302133810025e3021278017b16005eb78017a96005e9396973485a5cc,
  0x7800200c0e1f83810031e30219381002de3021878017c16005ef78017b96005ed3810029e302133810025e30212,
  0x7800db4e303bd58702100163bc38182b0c0e0ab79401ecc0e0aa7801770e4259478001d5e425b4780176cc0e1ca,
  0x78017880165e17801780c0e5df7801778c0e5dd7801705e005c078016fde005be78016f4c0e22d4880241220091,
  0x39182b0c320ab79401ecc320aa7800b0005631b7800afde0031c39182a5c4a0a8391829ce460a63818054e06016,
  0x78017b96005ed396974c85a5d2397974485e5d0780173c80c06178017380080697800db4e303bd587021003a3bc,
  0x186971c0225c618697140225c4780170de005c238181d002a0803810031e30219381002de3021878017c16005ef,
  0x78120e181c00d78020e9e0083978020e181800d3818078e0601f78017a1e005e77801799e005e57801791e005e3,
  0x7810999e0461f78120f1e0483b7801b95e003c17801a81e003697800999e0061f78020f1e0083b78120e9e04839,
  0x78120f1e0483b78701ad80483f78120f9e0483d78601ad80083f78020f9e0083d7811b95e043c17811a81e04369,
  0x781210de048427812105e048407800999e0061f78020f1e0083b780210de008427802105e008407810999e0461f,
  0x7809855e042ab7811b95e043c17811a81e04369191995de003077909855e002ab781210de048427812105e04840,
  0x780210de008427802105e0084078601ad80083f78020f9e0083d78020e9e0083978020e181800d181995de04307,
  0x78120e181c00d181995de003077809855e002ab7801b95e003c17801a81e00369191995de043077909855e042ab,
  0x60120e8a58053781248de1c00d60020e8a40053780248de1800d78701ad80483f78120f9e0483d78120e9e04839,
  0x7811a7de043687810b59e046707812495e049247801b99e003c27801a7de003687800b59e006707802495e00924,
  0x7810b59e046707812495e0492470701b081a83d781249de0492670601b081a83d780249de009267811b99e043c2,
  0x78124a5e0492878124ade0492a78124a5e049287800b59e006707802495e0092478024ade0092a78024a5e00928,
  0x1819959e043067809851e042aa7811b99e043c27811a7de043681919959e003067909851e002aa78124ade0492a,
  0x7909851e042aa78024ade0092a78024a5e0092870601b085a83d780249de0092660020e8a40053780248de1800d,
  0x60120e8a58053781248de1c00d1819959e003067809851e002aa7801b99e003c27801a7de003681919959e04306,
  0x3808248e060b070003fdc0016f78005fde205405800079e0004878027b5e009ec70701b085a83d781249de04926,
  0x7000329e000dc7000325e000db78027bce2400578027b8e240043808250e060b2380824ce060b13970110a5c043,
  0x78627bce0c0057060325e180db78627b8e0c0041918340e460e4191833ce460e35158d00e4600a7979a60e46009,
  0x78605fde0854078627b5e189ec2050115e005df78008d5e005dd08501b5e0089b78027c1e0097b7060329e180dc,
  0x78627b8e0c0043808250e060b23960110a58043380824ce060b13808248e060b070603fdc1816f5860079e18048,
  0x1918340e460e45158d00e4600a191833ce460e37979a60e460097060329e180dc78627bce0c0057060325e180db,
  0x8b01b5e1889b78608d5e185dd78627c1e1897b7000329e000dc7000325e000db78027bce2400578027b8e24004,
  0x78027c9e541c478027c562458720b0115e185df08b01b5e1889b78608d5e185dd78627c1e1897b20b0115e185df,
  0x78627c560c5872050115e005df78008d5e005dd08501b5e0089b78027c1e0097b38680a9e541a938780f962456e,
  0x70003fdc0016f78005fde205405800079e0004878027b5e009ec38680a9e4c1a978627c9e4c1c438780f960c56e,
  0x50a8d00e0600a181833ce060e37879a60e0600970603fdc1816f5860079e1804878605fde0854078627b5e189ec,
  0x50a8d00e0600a7879a60e0600939680a9e4c1a978627c9e4c1c439780f960c56e78627c560c5871818340e060e4,
  0x3908248e460b039680a9e541a939780f962456e78027c9e541c478027c56245871818340e060e4181833ce060e3,
  0x3908250e460b23960110a58043390824ce460b13908248e460b03908250e460b2390824ce460b13970110a5c043,
  0x591838d6460e45979a5d05633f191802464600a7001e6dc00aaf402036d0080dc7802ab9e00aad20f001083c005,
  0x38082dce020b638082fce020c078005f90080fe60e15050081707802ad1e00ab37802ac9e00ab17002ac00567bc,
  0x40e2ab903879b78008cde00234780178501001678025e9e0089a7802ad521006e38082e4e020b838082f4e020be,
  0x21101b8a4401640e226903823440e2ad50385e140e25e90382333810015e300dc40e2ab5038aaf3810011e300db,
  0x780178501001678025e9e0089a7802ad521006e38780fce1a02b40f15b525c1a87802adde00ab640f161925c1c3,
  0x7802ad1e00ab37802ac9e00ab1392070ce481a840e2ad8e1a02b181161860456d40e2adce1e03f78008cde00234,
  0x40e2ad103817e40e2ac5e3017040e2acde300fe40e2ac960054140e2ad103817e78005f90080fe60e1505008170,
  0x3808300e020be38082d8e020b838082fce020bd38082dce020b940e2ac5e3017040e2acde300fe40e2ac9600541,
  0x4158cfc0567bc19180256460e35979a5d038ab03810015e300dc40e2ab5038aaf3810011e300db40e2ab903879b,
  0x40e2ad50385e140e25e90382337001e6dc00aaf402036d0080dc7802ab9e00aad20f001083c00519180296460e4,
  0x5879a5d038ab0392070ce481a840e2ad8e5a02b181161860456d40e2adce5e03f21101b8a4401640e2269038234,
  0x39082e4e420b839082f4e420be39082dce420b639082fce420c018180296060e440a8cfc02a7bc18180256060e3,
  0x581838d6060e45879a5d02a33f181802460600a3908300e420be39082d8e420b839082fce420bd39082dce420b9,
  0x110000c040002190000400000039780fce5a02b40f15b525c1a87802adde00ab640f161925c1c37002ac002a7bc,
  0x190001c6400065002e01040b7f5902df44000034002dfc000b7e1902df00000025802df4600b7c7802dec600001,
  0x30101b1c02b847002e11c00b8320101ad802b826002e09800b8138101a9e028807802201e009621900020642007,
  0x7038615c0e1847030615c0c1847901549e405507802e2502854f780ae21e02b877802e21e00b877802e19e00b85,
  0x30307ecc0c1fc79016ede405b97802e41e00b8f7802e39e00b8d015151de00b8c7802e2de00b8a303040cc0c102,
  0x3909671e425b9780ae40056547780ae3de02b8c780ae39e02b8b780ae35e02b8a3030740c0c1cf3901678e4059c,
  0x2822795a089e97802e49e40b91682a7a5e00aab7802e452101293038740c0e1fb303873cc0e1fc3909679e425bb,
  0x79022006000077102e0d840b8179025886000062822799a089eb28d2795a369e930327ade00aac68d27a5e40aab,
  0x396016c85a827216209ce1891231101b084406b39101a8600008710ae11842b82790a2006020077102e11840b82,
  0x790ae35e42b8a3870034e18053386814ce1805b396014de02b93216206c81a827396814c81881b7802e4c818827,
  0x30c8740c321fb30c873cc321fc3809679e025bb3809671e025b9790ae4002a547790ae3de42b8c790ae39e42b8b,
  0x7902e61e40b96780ae61e02b97780ae59e02b957802e61e42b967802e5de40b957802e59e42b957802e55e00b94,
  0x7030615c0c1847901549e405507802e2502854f790ae21e42b877802e21e00b877802e19e00b857802e65e42b98,
  0x7902e3de40b8c3801679e005bb7902e39e40b8b3801671e005b97902e35e40b8a303040cc0c10270c8615c32184,
  0x3801679e005bb7902e39e40b8b3801671e005b97902e35e40b8a30c0740c301fb7902e4002854730c073cc301fc,
  0x780ae21e40b867038611e00550780ae1de40b8530c0740c301fb7902e4002854730c073cc301fc7902e3de40b8c,
  0x68da7a5e00aab7802e4521012930c040dc301857902e25e40b8830c0409c30184415153de40b877038615e00552,
  0x780ae31e02b8a2822799a089eb28d2795a0a9e930327ade00aac68d27a5e40aab2822795a089e97802e49e40b91,
  0x3038740e4259e780ae41e02b8e30387ede425bb015951de02b8b303873ce4259c780ae3de02b8d30387f1e425b9,
  0x5902df44000034002dfc000b7e1902df00000025802df4600b7c7802dec600001110000c0400021900004000000,
  0x700ae11802b82780a2006420077102e11840b8279022006000077102e0d840b8179025886000065002e01040b7f,
  0x790ae59e42b957802e61e02b967802e5de40b957802e59e02b957802e55e00b9431101b084406b39101a8600008,
  0x30c873ce0259c790ae3de42b8d30c87f1e025b9790ae31e42b8a7802e65e02b987902e61e40b96790ae61e02b97,
  0x7802e39e00b8d015151de00b8c7802e2de00b8a30c8740e0259e790ae41e42b8e30c87ede025bb00a951de42b8b,
  0x70c8611e00550790ae1de40b853030740c0c1cf3901678e4059c30307ecc0c1fc79016ede405b97802e41e00b8f,
  0x190001c64000630c040dc301857902e25e40b8830c0409c30184415153de40b8770c8615e00552790ae21e40b86,
  0x30101b1c42b847002e11c00b8320101ad842b826002e09800b8138101a9e428807802201e009621900020602007,
  0x396814ce1805b396014de02b93216206c85a827386814c81881b7802e4c818827396016c81a827216209ce18912,
  0x10281cc00a07218681c44080081808024e1a04d30e81c061a06f1808024e1a04d30e81c061a06f3870034e18053,
  0x38881d8a1000c00201e080807738881d8a0800c00481d561a07410281cc00a07218681c441000800481d561a074,
  0x9701eda5c07a3870030e1a079186814461a05909101eda4407a3860030e1a079186814461a05900401e0810077,
  0x5868079e1a04829000a8a4403e186807061a01a38680f4e1a03b20a811422a06d30881048220401888170222067,
  0x29600a8a5c03e186807061a01a38680f4e1a03b20a811422a06d308810482204018881702220673968110a5a043,
  0x7800995e00264182817020a067000898c0022623800984e00260380097ce0025e3968110a5a0435868079e1a048,
  0x78009c1e0026f78009b9e0026d38009b0e0026b38009a8e0026938009a0e002673880028e2000908481b5002266,
  0x38009e823a08c38009e4e00278388017443000878009dde0027678009d5e0027478009cd00a27278009c4a4800d,
  0x18e802461805c3800a14e002843868a0ce002823800a04e0028078009fde0027e78009f5e2006038009f0e0027b,
  0x3800a44e002907800a3de0028e7800a356380683890181e0028c7800a2de0028a7938a25e002887800a1de00286,
  0x3800a74e0029c3800a6ce1a29a6978a65e002987800a5de002963868104e002953800a50e002933868108e00292,
  0x60f0aade3c2aa7800aa5e002a87800a9de002a67800a95e002a47800a8de002a23800a84e002a03800a7ce1a29e,
  0x7800ae1e002b77800ad9e002b57800ad1e002b37800ac9e002b16178ac1e002af6178ab9e002ad3868111e002ac,
  0x38017c480804130e894ce322525890b016242bf7800af9e002bd7800af1e002bb3948771e5220b1878ae961e2b9,
  0x38017e4e005f8088023c22008d381876de3a5f778017d9e005f53868754e1a1d938017d0e005f338017c8008014,
  0x7809809e04061012980404a60078097fc85e0605800185e3a5fe78017f5e005fc100017ce005fb1800178e005fa,
  0x780182de0060a7800c39c382a23801824e00608380181ce006063801814e002f53808a68e0229e7801811e00603,
  0x7179855c5e614780184d256612780076de006113868048e1a01400295c8e00610380183c63260e380983463260c,
  0x380187400261c380015800261b3801868c0a04138001f880a0407801865e3a0a87801861e0061758780b5e00616,
  0x7801895e00624180002800a2c31800024e002c4380188ce1a1333801888e00621780188100261f7801878812045,
  0x387963de1e5b13148769c5220978018ade0062a29680fde006293810035e002c678018a1e0062778018984125d9,
  0x78682bde1a0ae78018cde0063278018c5e006303920944e4825078682a5e1a0a778698bde1a62e78018b5e0062c,
  0x8a01dce048463812114e0484408801dce008463802114e0084478018dde0063678018d5e006347800dade003a7,
  0x3802130a20014781212de0484a3812124e04848381211c81c00c780212de0084a3802124e00848380211c81800c,
  0x3812140e0484f780214de008522060178e008513802140e0084f3812138e0484d3812130a280143802138e0084d,
  0x3802164e00858380215ce008567802155e008543801b88e003a43801a70e00364781214de048522070178e04851,
  0x381215ce048567812155e048543811b88e043a43811a70e043644061799238259780216de0085a78008e9e005ca,
  0x38124b4e0492c00801e0e0086238024b4e0092c4071799250259781216de0485a78108e9e045ca3812164e04858,
  0x4a4c1e0492f381217800a08138124b8e1c00b004a4c1e0092f380217800a08138024b8e1800b00a01e0e04862,
  0x78024dde00936306017ce0093538024d0e0093338124c8e0466b38124c482804138024c8e0066b38024c4820041,
  0x38024ece0093a78024e5e009383801b8ce003a33801a6ce0036378124dde04936307017ce0493538124d0e04933,
  0x78124e5e049383811b8ce043a33811a6ce043635861791e3825878024fde0093e78008d9e005cb38024f4e0093c,
  0x3801e6401800538027cce200045871791e5025878124fde0493e78108d9e045cb38124f4e0493c38124ece0493a,
  0x38080ece205691800068e0003b386a7e0e1a9f7392a7d801403378027d4c529f41868320e1a0da10200bc00802e,
  0x502835400a0ed7879c20a4800d7800b49e0066e21080f9e009f920500f90026e57800e79e0040e1808068c00192,
  0x386a7e0e1a9f7392a7d9e189f500b00ccc529f41868320e1a0da3861e6400000510800bc02002e38627cce08004,
  0x7860b4884203e78619b9e189f920b00f90026e57860e79e1840e1808068c181921860068e1803b38080ece08569,
  0x78027f8a140443000104e029fd380a7f0e229fb1800170e0a026388a7e860a034502835400a0ed7879c21e0c00d,
  0x7861059e189ff78627f8a2c0443060104e029fd1860170e0a026380a7f0e229fb388a7e860a0347801059e009ff,
  0x3878249e1e0b77800ec1e006ed7800e09e006b93950111e02a02786a805e02a003930111e02a02786a805e02a00,
  0x394849de1a163794860d61e53a387824de1e0b93878249e1e0b77860ec1e183827861bb5e186b9387824de1e0b9,
  0x7801b49e0039c38080f460201c20e15a0008191386aaece1aaba3802ae4e00ab8394849de1a163794860d61e53a,
  0x394ab04c4aac0394aafde00abe3802af4e004ee186836000a0d93802af0e007ca20e0010a3000540500a80023c1,
  0x388aa200080143802b14e00ac418280d862200978019b5e002d17802b0de00ac210290f400a0ec1879d9d24c00d,
  0x1888024e3001400e2b10038ac618280d8e22a8800e2b14038ac778029b9e00a5978029c121402d3802b1ce00ac6,
  0xe2af0038abd786a991e1aa63386a954a5802d59300b4e1aa63786a954e1aa6421000b5038a5940e29c1038a6e,
  0xe2ae4600568386aaece0203d40e2af8e4aac0314aafcc52ac1180001400a0d900e1f280384ee180001061a0d8,
  0x3879d9d40a43d40e2b090382d140e2b0d03866d40e0e710023c140e1b48a4002a00e2ae0e30191386aae860201c,
  0x3868590c5212578794edc521827801bbde003af7801ae1e0038158682c461e0bd58682c061e0bf381003500a0ec,
  0x7802e6de00b9a38782fce1e0bd18682c061a0b140e0e050383af40e1ae10386ef7948608e5212558794ede1a164,
  0x3978110a5e043201a0a8002834797a299a5e8c9797a615a5e9a55808079e020483030650e4056b7802e75e00b9c,
  0x78ea821c3aad37801e9de007de78eae95c3aba47802e8de00ba27802e85e00ba07802e7de00b9e00d0014e40004,
  0x7802eb5e00bac7802eade00baa7802ea5e00ba87802e9de00ba63948ce861e68e3900028e4000970c92a9e324f7,
  0x784018de400627802ecde00bb27802ec5e00bb07802ebde00bae78280a4e0e0397800b65e002da78019d1e00676,
  0x3910184e440607802eede00bba780227de008987802601e009787802ee5e00bb87802edde00bb67802ed5e00bb4,
  0x7802efde00bbe394869061e56339486fc61e57e7802a05e00a497802ef5e00bbc7802c19e00b2a7802c15e00b29,
  0x78ea821e3aba570eab4dc3aba47802f15e00bc47802f0de00bc27802f05e00bc0587ac7d61eb1b38600b4e1c044,
  0x79019d9e40baa7902e8de40ba17902e7ce000057902e89e40ba07902e78e0000470c92a9e407a778c93dde407de,
  0x7902ea5e40ba73948ce8e0000a7902ea1e40ba61879a38e000097900b65e40bad7900b69e40bac79019d1e40bab,
  0x797a299e5e985297810c002834697a325a5e9a55808078c301947902e75e40b9b7808120e0056b7902e71e40b9a,
  0x3810181e40bba7902261e409787902a05e40b067902925e40b2a7902ef5e40b057902ef1e40b29397811080682a,
  0x187958c61e57e7902f15e40bc17902f11e40bc07902f0d61eb1f7902f0961eb1b3810185e40bbb790227de40980,
  0x7902ecde40bb17902ebde0a0297902ec9e40bb07902eb8e0e03939600b5e40bbf3948690e521bf3970111e40bbe,
  0x3803424008526380342061800238027900000007902ee5e40bb77902ed5e000637902ee1e40bb67902ed1e00062,
  0x380003060005118081440008163803444e02d103803440e00d0f7803439e00d0d780343021409b380342ce00d0a,
  0x3803460e00d177803459e00d157803450e1c00b09081ede02864780b44de02d1209001ede00864780344de00d12,
  0x380b470e02d1b388009862003400b00cde02d1a7803469e00d1910800bc02002e380a398e028fa3802398e008fa,
  0x7809bede0276e780b48de02d22780b484a420447800ed9e006f77800e61e006d5380b480e02d1f380b478e02d1d,
  0x780348de00d217803488a400443803480e00d1c380347ce00d1b3803478e2202638034746220347808f31e02445,
  0x78034b5e00d2c78034ade00d2a78034a5e00d28306017ce02d273860174e02d25380349ce00d263803494e00d24,
  0x7800f31e004457801bede0076e7808ed9e026f77808e61e026d578034c5e00d3078034bde00d2e786018de02d2d,
  0x79485ed61c555780b4c5e02d2f780b4c1e02d2e7971549a5c5507872e18e1cb85780b4ade02d29780b4a9e02d28,
  0x3808158e0207f38081f802207d38081cce0207238081f021000838081cce0207238081f02080083940489e5017b,
  0xc814803205a186002ce0208100c814803205a78081d5e020803808158e0207f38081f802207d78081d5e02080,
  0x2150211e5207b381020ca100762140208e3a07820f0211e5207b380020ca0807620e0208e3a078187002ce02081,
  0x21081b8a4201659580b525602c182002483206638e8050a3a01340c807d83204700c806c03201d20c80e8e1803c,
  0x59580b525602c184002483206638e8050a3a01340c807d83204700c806c03201d20c80e8e1c03c29100fca4002b,
  0x7800b14c4800d30009acc0026c3880b10e022c33800b08e002c1188002462000a29700fca5802b21081b8a42016,
  0x3000b480082d17800b41e002cf0028b3800a2cd3800b30e002cb3808b28e002c93800b20e002c730009cce202c6,
  0x3800b80e002df3800b78e002dd3800b70e002db6040b698102d97800b61e002d74028b59e002d57800b51e002d3,
  0x3800ba4e002e83800b9c6380883800b98e002e53800b9062208d10c01a1e002e37800b89e002e1186019c620066,
  0x3800bd800a2f57800bd1e002f37800bc9e002f17800bc1e002ef7800bb9e002ed7800bb1e002eb7800ba820c060,
  0x20c8100e003033800c08e003017800c01e002ff7800bf9e002fd3800bf0e002fb3800be8e002f93800be0e002f7,
  0x7800c3425a2a57800c31e0030b7800c29e0030920c810de0030840f0c1d63c30608200286200363800c14e00304,
  0x38900fde0031a0158c65e003187800c5de003167800c55e003147800c4de003127800c4500a3107800c3c03630e,
  0x88023022008e7800a25036321096877525a20a7800c81e0031f7800c79e0031d08689580222575890c70e0231b,
  0x38019088080403801904008013016990005a63f78018f8e1e06838018f4e0063c38018ec03263a38018e4e00638,
  0x780193de0064e7869935e1a64c780192de0064a7801925e00648780191de000693801918e006453801910e00643,
  0x40d80b1e02658714995dc5265620c804c8320113801954e00654386994ce000353801948e000347869945e1a650,
  0x780198083660b780197d61e31b7801979e0065d28e16040222f60029820e0065c380196c61a5813801968e00659,
  0x3800024e302693800028e3026a380199460062130e04bc8321337801991e006637801989e006610168c3c05a2a3,
  0x49580ac23866d38099b003266b00801f4e0066a38019a400a66838001fc00a6675810035e022727801998600627,
  0x3920950e4825560c8298a120a878019dda4067678019d5a4067478019cde0067278019c500a67078019bce3066e,
  0x78019e9e006797910ad0c402a25910acde00678385076d05a20820d96418365b07800e99e0036c60c82b5e0403e,
  0x12178e0485d381217001c00b0002178e0085d380217001800b78019fde0067e78019f5e0067c4029765e0067b,
  0x3802198e00865003a191e04863002a188e048613812180e0485f003a191e00863002a188e008613802180e0085f,
  0x38121a0e0486778021b1e0086b38021a8e0086938021a0e0086718701780048513812198e048651860178000851,
  0x20600e8e003673801b84e003a178021c5e0087038021bce0086e38021b4e0058d78121b1e0486b38121a8e04869,
  0x3811b84e043a178121c5e0487038121bce0486e38121b4e0458d7801731e0023b78021cde00872006179423825c,
  0x381250061c00c0002124032079380250061800c7811731e0423b78121cde04872007179425025c20700e8e04367,
  0x3a519e049453812510e049433812508e04941003a519e009453802510e009433802508e009410012124032079,
  0x780253de0094e3802534e0094c380252ce0094a3070194e049493812520e049473060194e009493802520e00947,
  0x1081820e003a07802551e009533802548e009513802540e005aa781253de0494e3812534e0494c381252ce0494a,
  0x7812551e049533812548e049513812540e045aa7801735e002377802559e00955186178ce3825b38600ece00366,
  0x38000f460001c380280ce022f57811735e042377812559e04955187178ce5025b38700ece0436610a1820e043a0,
  0xc8320e020d918080806200043809f2441800530009dce2062a40b80a9e00a0530006b8e00a043881608e02608,
  0x4029b99e003c07801049e0039f016a82024e4aa016a81de00a067808355e020ec60d9dd0c4800d18200bc8320d8,
  0x3809f2440000530609dd02e02a38218a9e18a0530606b8e18a0438600f461801c3821608e02608386280ce022f5,
  0x16a82005aa0709392a9e18a067808355e020ec60d9dd060c00d18800bc8320d8180808060800400c8320e020d9,
  0x786a835e1a417086019ce00a0c2060100e00a0b00215c8e0060d00ca828032a094029b99e183c07861049e1839f,
  0x215010de18722786a835e1a417080019ce18a0c00815c8e1860d2000100e18a0b00ca828032a09213010de00722,
  0x40d94e5e000a87800e11e003ae780876de006ec7862841e18a0f7861c91e18a0e7802841e00a0f7801c91e00a0e,
  0x38901118360b620d82518360b8395059425a12840d94e5e180a87860e11e021db7860eb9e186ec393059425a128,
  0xd9e5d44c00d30013b8c00abd00c8368e0002e3802b24e00ac838c001403800438301118360b620d82518360b8,
  0x20e18a40082767802b41e00acf20e16040081ad3802b38e00acd38c0bd8e00acc3802b2ce00aca38090f5e020ed,
  0x3802b64e00ad800cab5c032ad63802b54e00ad401393dc25aad37802b4825aad10028f09e006e47800e75e006d3,
  0xe2b50038ad800cab5860006600e2b54038ad900cab5c40801341300b1e00adb3869061e00ada28c004c838066,
  0x20bd860058140e2b71038ade40e2b75038adf7802b7de00ade7802b75e00adc40e2b69038adb7869060c5802c,
  0x38000140320da00e2b242384ee40e2b3ce3027640e2b4060062900e2b28038acd00e2b30e301ad00e2b2c038ace,
  0x40e0e7500a3c2016ab4405aad340e2b4824e4f75810034e020ed20d9e5de0243d380001003802e00e2b20238abd,
  0x20f010c0360c040c82c80360be7800eb5e003837801bb9e006b70168499e48166416860560431b40e1b4d0386e4,
  0x190001043400500f0c6c25c166496860425a12640e1add03838340e1bb90383ad20d82f88360c000c82c9e04043,
  0x7002ea1c00ba96002e99800ba700d9a3c25a33b190002464000a7002e89c00ba36002e81800ba17802f1de00bc6,
  0x3901891e025d97802f41e00bcf7802f39e0231030306c0e405847802f35e00bcc7802f2de00bca7802f25e00bc8,
  0x580808d022bd97802f61e00bd7203a45400a91e60daf58836bd5195af50256bd3195af48256bd130309bcc0c270,
  0xd95fc25a1c041301a0e400697802f6de00bda7802265e0089e78025e5e0097f18100cd022ac1406a7d921aac0,
  0x7802f95e00be47802f8d832be27802f85e00be07802f7de00bde387010ce1802c7802f75e00bdc00d959025a1a5,
  0x60daed4836bb47802fa9e00be960daee4836bb87802fa1e00be77802f9803c31b7802679e008c2510a90dc300a8,
  0x3801891e40bce7809765e0231028e00a1e00bef7802fb9e00bed18100e5e00a5d78028a1e00a5b7802fb1e00beb,
  0x486ab01e40bd730c06c1e40bcd7902f2de40bc93801611e40bcc7902f29e40bc830c09bde40bd030c09c1e40bcf,
  0x203a455836bd6195af50656bd2002a478836bd5095af4c256bd119100cd602023408ab05022bd9406a7d9e40bd8,
  0xd9a3c6000097102ea5840ba70968cec60000a7102e89840ba07902f1c6000047102e8d840ba17902f18600005,
  0x7902f91832be27902f81e40bde7902fa1e4099e7902f9de408c27902f99442a430040c6dc0c0a87102ea1840ba6,
  0x7902fa4836bb828500a06100397902fbde40a5d7902fb9e40a287902fb5e40a5b7902f95e40be37902f85e40bdf,
  0x40801a1e40bdb7902265e4097938001a5e40bda7902279e4097f7902fb1836bb57902fa9836bb97902fac836bb4,
  0x2080e00d3638034d4e00d3438034cce00d32397010de40bdd00d959003657f39600b1e40bdc096869425a1c0,
  0x38034f8e00d3d38034f0e00d3b38034e861800138034e441800371701e800484b78034e1e00d371800164e00079,
  0x18800d86080097802519e00d48780351de00d467803515e00d44780350de00d427803505e00d4078034fc61c00c,
  0x3803550e00d533803548e00d517803541e00d4f780353922e02d3803534e00d4c380352ce00d4a380352480058d,
  0x7801b5de003997803565e00d58780355de00d5619590e0256437195b094256c2418600c8e009d638e00c0e00d55,
  0x6120189e00d617803581e00d5f1820020e0059b2060178e00d5e3803574e00d5c380356ce00d5a7801be1e003b7,
  0x78035ade00d6a78035a5e0074878035a1e00430380359ce00d663803594e00d64380358ce00d620080b0ce00133,
  0x78035dde00d7678035d5e005a158b0629e00d7478035cde00d7278035c5e00d7078035bde00d6e78035b5e00d6c,
  0x70b061542c1843870121e0076c7800f35e0044479405f425a12340d955125a17a7800e69e006d47800ed04285d9,
  0x2023458008d157803ba003400b202342c808d090023428e005263803b9ce00ee618c00080000007872e20e1cb87,
  0x7803bbde00eee780a4c1e02ef0780bbbde02eee0022434e02eed3803bb4e00eec3803bace02eea3803ba8e00ee9,
  0xc0194030064380bbd8e02ef53803bd8e00ef53803bd0e00ef3003343800cd0d7803bc9e00ef178024c1e00ef0,
  0x78010bd80e5a13803bf8e00efd3803bf0e025a73803bece00efa3803be480a5aa1860189e02ef87803be1e00ef7,
  0x380bbf0e02ef9380169c8085aa7803c21e00f077803c19e00f057803c11e00f037803c09e00f017803c01e00eff,
  0x3803c30e02f0a00c80c4e00f0b3803c28e00f09780bc11e02f02780bc0de02f01380bbf8e02efb380bbf4e02efa,
  0x7801b59e006f97800e6de003b57803c3de02f0e7803c39e00f0d20d811de02c28780b099e02c273800014030031,
  0x5910409e0054f20d011de00c2678030a1e00c27780bc21e02f07780bc19e02f05780bc01e02eff78090bd80c5a1,
  0x86021c618086180021441800840d154d25817c49685f02581247809b59e0239b7809be5e023b5791040d834b89,
  0x3808038e0203800a01f0e0407100801f0e00071186001c60008a180812460205400402240280880020224020088,
  0x3800c98e003253800c90e003233800c88e0200929601a8e5005d0940190e0200e38080e0a4006a38e0174238064,
  0x7800cc9e003313800cc0e0032f3800cb8a08042380822ce0032d3800cb0e0032b2908ca9e0032938e8ca0a3a327,
  0x14874462433e7800cf5e0033c7800cede0033a18080d8e0033900e0ce06383373800cd8e003353800cd0e00333,
  0x61a246186887801a1de006863801a14e006843801a0c02207f3801a08e006813801a000300665958d0125633f,
  0x20c01982326923808028e006913801a40e004b57801a3de0068e3801a344225a73801a30e0068b180809ce0068a,
  0x18021d860087518021d00180087801a69e006996919a6124669779207b1e020a57801a582366953801a50a32693,
  0x38021fce0087e38121f4e0487c38021f4e0087c186012860087b18021e860087938121e0e0487738021e0e00877,
  0x3802568e00959180256000204a180255c6020070972200e3259b09407a0e0487f38121f824488038c966c2381e8,
  0x1861230e381e93802584e00960381257ce0495e380257ce0095e106001860095d180257060095b3812568e04959,
  0x380034ce000e93802848a0800b3800eece006df38201d8e00a11697258861c48c39407a4e049613812581a44962,
  0x3802858e00a157862851e18a13386034ce180e93862848e0800b3860eece200763861b7ce18a117802851e00a13,
  0x79302542580c4795085d6245f0793085d60c5f07802865e00a1838201e4e18a173862858e18a1538801e4e00a17,
  0x3860204e00ae83802b9ce00ae67802b95e00ae43801b78e003ba3802b8ce00ae23802b84e000e83802b8020000c,
  0x18000300380e800e2b80038ae100e2b880383ba00e2b8c0386de40e2ba5e00ae900e2b98038ae800e2b9c020081,
  0x7802fd1e00bf37802fc9e00bf17802fc0a0000d40f17b925c21679202cc25c0b339208586045ee40e2b91038ae5,
  0x7802fe1e00bf77802fd9e0072e290814de00bf520620e0e189237802895e00b037801e61e007737800efde006e7,
  0x7902fc1e0000d7902895e407987902c0de407737900efde40bf47901b9de40bf37801dd1e007977801c21e00767,
  0x290814de40bf521620e0e589237901dd1e407087901e5de407677902fe1e40bf67902fdde4072e7902fc9e40bf1,
  0x3803600e00d7f38035f820a05c78035f5e00d7c38035ece007fb38035e8e180093800134e008a238035e4e00d78,
  0x380361ce00d863803614e00d8438c0098e00d833803608e00d817801a55e00c133801a4ce006923801ff0e00af7,
  0x3803c50e00f133803c48e00f113803c4083000a7801a61e00697394084061c5ea780362de00d8a7803625e00d88,
  0x7803c79e00f1d3803c70e00f1b3803c6800853738600d4e00f193803c60e00f1778037c5e00f163802604e00f15,
  0x7800d01e0033f7803c8d606c747803051e0032a3808108e003283802bd8e003273803c88e00f213803c80e00f1f,
  0x620746030891804224601088381421ce05086380421ce010861004214001084180420c00000000d17b0258211,
  0x3812dece109e41812a94e0308b380c228e00b7b3822790600aa5380c22ce0308a381422ce0508a380422ce0108a,
  0x5888055e220461888048622011388810823000a3870028e0408b3120130c480553860028e0008b30c0130c30055,
  0x212023404808c10c822044800820c023403008c10c82204300085888055e220461888048622011388810824800a,
  0x30c023cc3008e38981814320681920024622066186817061a067389818143206818c0024622066186817061a067,
  0x296018123c06858681b961a06d4080201e0007438c01f4e3007000801f8e0006f0130245c300903808234e0208c,
  0x58681b961a06d40a0201e0407439201f4e4807000a01f8e0406f00d0245c480903808234e0208c312023cc4808e,
  0x5880055e003497800d21e0034718800486200113800d18e003453800d10e003433800d08e003412900181254068,
  0x7800d51e2402b7800d4de003527800d45e003503800d3ce0034e3800d34e0034c3800d2ce0034a3880074e2001c,
  0x3800d7ce0035e3800d746380823800d70e0035b3820030a0800b7800d69e003597800d61e003577800d59e00355,
  0x60f0da5e3c36828200f0e2003d20e0d9ce3836638880f4e0036520e0d90e383637800d89e003617800d80a1000d,
  0x18685ace003703800dbce0036e18e88940322245890db463808438800fd62436c6128ab962436b38880fde0036a,
  0x3800dece0204c3800de8e003793800de0e020553928ddca4a3767800dd5e0037418681e0e003733800dc8e00371,
  0x18681ece2e3873950e1862638578b0e116243837950e0925c3817800e01e0037f7800df9a080463800df4e0037c,
  0x7800e55e003947800e4de003927800e45e003903978e3ca5e38e7800e35e0038c7800e2de0038a7800e25e00388,
  0x61a7060003a1861a6c60003b38b8e7ce2e39e1898e7462639c0118e6d63c39a18f8e6463e3987800e5de00396,
  0x180002ce003b83801a8ce006a230e05acc3807858980ade006a12071a80e1c69f3888070e2201d3801a78e0069d,
  0x3920ab4e4831a78882bc60003e392088ce4822278882b0c3807b58000354323be7801a95e006a41800030e003b9,
  0x28681d8e006ad7801ab1e006ab7801aa9c3806e18e9aa403066b18e9aa003a6a73801a98e0066c38081c0e0207d,
  0x70e01e8e266b628b9ad4a2e6b47801acca526b221001b82526b130e03e4c3807700c020ce006b03801abce006ae,
  0x7801af9e000163801af4e006bc0020b38e006bb3801ae8e000143800b28e000133921ae44461db0941ae06046b7,
  0x7801b1d0083107801b19e006c5180006ce022f61800068e006c43801b0c0082f53801b08e006c17801b01e006bf,
  0x7801b45e006d07800fb1e003eb7801b3de006ce7801b35e006cc5868a25e006cb38100a9e006ca7801b25e006c8,
  0x7801b65e006d8586908961a41e38f9b5c4466d638f9b5461c6d43899b4ce266d228b9048a2e40e7808fd1e023f3,
  0x3802210818026207003ce048833812208e04881206003ce008833802208e008817801b74a566dc7801b6c2566da,
  0x380222ce0088a380222481800a7812221e048873812218e04885381221081c0267802221e008873802218e00885,
  0x700d4250305007183c250291406178123823100600d4238305006183c238291381222ce0488a381222481c00a,
  0x780225de008963802254e00894380224ce008927802245e00890380223ce0088e3802234e0088c4071781250231,
  0x3812254e04894381224ce048927812245e04890381223ce0488e3812234e0488c38ba26c62689a207226481c898,
  0x3070040e049653812590e049633060040e009653802590e0096338ba26c62689a2062264818898781225de04896,
  0x38025ace1800978125a9e0496938125a0e049673812598e1c02578025a9e0096938025a0e009673802598e18025,
  0x38e9834e502905861779e3823018600d0e3830438e9834e38290381228002807f38125ace1c009380228002007f,
  0x38025d4e0097438025cce0097278025c5e0097038025bce0096e38025b4e0096c5871779e5023018700d0e50304,
  0x38125cce0497278125c5e0497038125bce0496e38125b4e0496c38ba5ec62697a38725e4e1c97878025dde00976,
  0x1880170220067380286ce200143802868e2001238ba5ec62697a38625e4e1897878125dde0497638125d4e04974,
  0x1880070e00a1e1880068e00a1d3800a78e0029a38013f8e004af7800f0c22806d7801bc9e00a1c186924861a4d3,
  0x3862868e08012586874d61a1f3583168de2402d7930c81e4c2b23940a8960c6375880079e00a1f7801451e004bd,
  0x1820068e18a1d38613f8e184af7860f0de186f208401b5e18a1c186924861a4d3386286ce080141820170208067,
  0x589168de0c02d7950c80e482a27950ac96246375820079e18a1f7861451e184bd1820070e18a1e3860a78e1829a,
  0x7800351e000eb7899e60a1000d3820104e220e218883384320e13820108e2200a38e9ff0e22009586874d61a1f3,
  0x3898249e260bf7860351e180eb7899e61e0800d3880104e220e23880108e2200a18883384320e138e9ff0e22009,
  0x30b835042e0eb7800f49e0045f011a88c63ea22011a88463ea203820111e260c03898249e260bf3880111e260c0,
  0x78611fde183e17801201e003e278011fde003e130b835042e0eb7860f49e1845f011a88c046a2118fa88863ea20,
  0x40e007de00aef780145de00aee00e006c03801d3802bb4e00aec380140ce005043802bace00aea7861201e183e2,
  0x58116f183c02c7802bd5e003c47802bd1e006f33802bcce00af2186933461a4d03802bc4e00af020e0044838013,
  0x3802be4e00af8188838060004018eabdc032af6188802462200a3920ac4e4831f18118d460467879207d061a1d2,
  0x3899dcd03843e188802883804000cabd8038af818880246220e018eabdc038af978010f9e000ea1899dcd21400d,
  0x180004461a4cd00e2bc4038af338982dce260b618882c060004320e010c6260b658882c06260b758000350380ea,
  0xe1410e0001d00e2bac038aed00e140ce0001b40e1bcd0383c440e2bd1038af5180004c61a4d000e2bc0038af2,
  0x38100b161a1d200f16f025c1f440f19e125c31f40f18d525c2b140e2bb9038aef40e145de0001f00e2ba8038aec,
  0x40e11e503847878011e1e0046978011e5e0046838fabf4446afc38fabec446afa30990f88260ea78010eca2e45f,
  0x20621cc8188543862558e1893838b917c0260ea40e10ec42643e011abe8046afc18fabec63eafd40e11a1038469,
  0x3900058e4001539100b4e4402c7802ff1e00bfb20620a481c8333862450e1c91d39100ace4402a7802fe9e00bf9,
  0x780301de00c067803015e00c04780300de00c027803005e00c007800f15e00bff7800f19e00bfe7801bc5e00bfd,
  0x7803041e00c0f7803039e008c67803035e009a27803031e00c0b7803029e00c097803021e0074f390007ce4001e,
  0x38ba84c626ae43850030a1400b7803061e00c177803059e00c15011b05063ec133898028e260097803049e00c11,
  0x7803085e00c203900114e4004640cac05032c1f78ea891e3ac1e58eac0963ac1d7803071e00c1b7803069e00c19,
  0x390011ce40048415309965c76c7803095e5c6fb780309165c76e709b071826c1a780308de00c22309b06c826c19,
  0x7903019e40c027903015e40c017903011e40c007802f49e008a67802f51e009857802f45e008c97802f4de009a5,
  0x7903041e40c0d790303de409a27900f15e403c67901bc4e000167902ffde40bfe7902ff4e00015790301de40c03,
  0x2162150e589387903031e40c0a7903020e0001f790302de40c097901d3ce0001e7903049e40c0e7903045e408c6,
  0x38100b5e40bfc21620a4e5891438100b1e40bfb21720cce5c91d38100ade40bfa21621cce5895638100a9e40bf9,
  0x78ea89163ab023800119032c1f78eb07963ac1d709b070c26c1b609b068826c19790308de40c217903089e40c20,
  0x380012161c76c7871bed61c76e7902f49e40bd17902299e408c97902f51e40bd37902615e409a53800115032b01,
  0x189ab90e0000b7903061e40c16011b050e2600a790305de40c1518fb04ce26009380011d028c267903095e40c24,
  0x3803640e00d8f3803638e00d8d380363061800f38801746300087903071e40c1a38ba84ce0000c790306de40c19,
  0x7803669e00d9918c0024e002833860098e00d98380365ce00d963803654e00d94780364de00d927803645e22060,
  0x3803694e00da4380368ce00da27803685e00da0780367ce1c0287950a25e00d9e7803675e00d9c78600a5e00d9b,
  0x38036b4e00dac38036ace00daa3800764e001d500a01d5e008a378036a5e00da810801cc020072380369ce00da6,
  0x3940735e501fa187167461c5b83940c2c61c6613940a5861c1db78036cde00db278036c5e00db038036bce00dae,
  0x38036f8e00dbd78036f1e00dbb78036e8e1c00938036e4e00db838036dce00db638036d462200738036d0618006,
  0x18600e4e1ca5d7872c14e1cb297801b71e006da7803079e00c1d10600dce00dc218600e0e00dc13803700e00dbf,
  0x7803731e00dcb7803729e00dc97803721e00dc77803719e00dc57803711e00dc37972e3da5cb8c7972e35a5cb8a,
  0x7803759e00dd57803751e00dd37803749e00dd17803741e00dcf7801ac9e006b17802881e00afb7803739e00dcd,
  0xc003803001060c00a1e00f2c7803cade00f2a20c00948300273803ca4e00f283803c9ce00f263803c94e00f24,
  0x7803ce1e00f377802c888340297803cd9e00f357803cd1e00f333803cc8e00f313803cc0e00f2f3803cb8e00f2d,
  0x7803cf883400a38037a0e00de6380379ce005433803cf4e00f3c00c001c0300087803cede00f3a78fb901446f39,
  0x3898119e0038f780307de0038e186002063000f3803d00e00f3f18880e0e00dde18eb704e00ddd78037bde00df0,
  0x3803d14e00f4438004e0e00f433803d08e00f411952e38654b900952e2ce0054719300a0834bef60d2ef4834bbc,
  0x3803d3ce00f4e3803d340081613803d30e00f4b3803d280081607802609e00f497803d21e00f4738004f0e00f46,
  0x7803d51e00f5358686282581ce00d16e92581f900d198c25830c00d184c2582977803d49e00f517803d41008178,
  0x7803d81e00f5f7803d79e00f5d7803d71e00f5b7803d69e00f5978037a9e00de97803d61e00f577803d59e00f55,
  0x3814234e0508c3800064e0108e3804234e0108c7802885e003777802be9e003767803d89e00f6118fb735e00de1,
  0x781424de050923814244e05090381423ce04020780424de010923804244e01090380423ce000203810064e0508e,
  0x78227b9600aae30c8080600ac838227cc600abc3814258e050953814250e040043804258e010953804250e00004,
  0x3804270e0109b7804269e01099108c2580230953804260e0109778427b9604aae30c8080604ac838427cc604abc,
  0x7814269e05099108c2580230953814260e05097395a7b825eaae3812f1ce04b9e7804281e0109f3804278e0109d,
  0x38044146180f01880004000000395a7b825eaae3802f1ce00b9e7814281e0509f3814278e0509d3814270e0509b,
  0x38080c0e38d1800c3c30638d5518eb554638d17780442de0110a7804424e240043804420839105380441ce01106,
  0x7892e49e24b916922e4561812970c808de02ba5780af65e02ba470c008de00ba57802f65e00ba410c0014e00030,
  0x18800606200177880091e031117804445e011103880088e20021380c43ce0310e380443ce0110e3804434e0110c,
  0x780c479e0311d780c470e24023780446de0111a7804465e01118380445ce011163804454e01114380444ce01112,
  0x7804474e26023380c45ce03113380c458e03112380c454622018380c450622017780c489e03121780c481e0311f,
  0x78044a9e0112978044a1e0112710605408031261860550e0312420044980011253804490e011237804479e0111c,
  0x7804481e0111f780c46de0311a780c465e03118780a81de02ad1780a7d1e02abf186026ce2e9ea38b27a8624aaa,
  0x780281de009f47802b45e00abf08f442c03d10978044b1e0112b780c4a9e03128780c4a5e031277804489e01121,
  0x801fce1800918e810463a04038e8050e3a01318e810463a04038e8050e3a0130113c3c63cd5818fb56063cd19,
  0xc804c03201420c810083204158e8115e3a01600a015860404d00a01fce1c00958e8115e3a016008015860004d,
  0x120020e040893120230c4808d29701a4a5806100c0020e0008930c0230c3008d00c804c03201420c8100832041,
  0x3160184c5c06938c0234e3008c180022423000840c8059832045186002442007f380013442005629101a4a40061,
  0x3920234e4808c181022424800840c8059832045187002442807f381013442805600a01d542007578c0244c48091,
  0x20c80ece003a520e0e90e383a320c80e8e003a220e0e84e383a000801d54280757920244c300913100184c44069,
  0x78b0eb96243ad3800eb0e003ab3800ea803208b3800ea4e003a8388010800a00a0158ac16243a70158c656243a6,
  0x38e0e8c8383a43800e9463a03b0038edc00e3b62858ed563c3b47800ecde003b27800ec5e200467950ec125c3af,
  0x3000eec0083ba3880ee4e203b83000d7cc0035e7890e99c4e3197890e9dc4e2b038e0e808383a13800e8863a03a,
  0x78f0f0983c3c11108f0063a03e20400358103bf5068ef9c003623950ef40363bc11088a4442228302003080800b,
  0x202002cc0800c7890eb5a2c3ae4170ebdc543b03888028e200423800ea0e003a938e822ce003aa3800eace003ac,
  0x1880f186203c57880f11a183c379188a1e4622958f8ef0c543bd3000d78c0035f3880ee0e203b90020ee8c003bb,
  0x7040efcc1000d78f0ed102e3b55898ed96263b73880118e003b13800ec8e003b34820055e003c97800f21e003c7,
  0x3800f1ce003c83800f242080152860f0ce203c45880f156203c620c80f9e463c040f0f0563c3c23000d89a023be,
  0x18e806863a01b01082ac0420aa792089c8362261801a88e306df38e01e02386de38c0d74e0000c1860208e0000b,
  0x3871b9881c6e520d9b9063e02a58e82b963a0ad3120abcc483181861b8c0086080061b880186e13801b8041a581,
  0x69182a9a460ab380002c6180823800030e3035d08e1b78e3807838c1b7c6006a25801a91a406e778c0d85e0000d,
  0x141bbce046ee3121bb4a106ec18e81bc41a07e3801bace006ea3801ba46000403801ba060004178f8899c48227,
  0x2809604e006e00061b840186e200218206186e35801bcca400167821bc8e006f170e01b5e006f07801365e00498,
  0x1800104e006e81800100e006e93801ba8e006eb28081f883206f3920c60e482af60c82b58320ae20c806c83201a,
  0x71b9461c6e63859be480e6f8402176480e6f758001150326f67801bd5e006f43841bb0e486ed1811bb82506ef,
  0x7801bc4e086f239000586006f33801260e004d93801bc0c3806d3800034e303617901b9c6006a440d80a9e3e6e4,
  0x386994c2503022869838238294386994c2383027899bdc0085d97899be142e6f93801bd0e006f578e9bd8600045,
  0x206227c81889e3812274e0489c201220ce1c00f207227c81c89e3802274e0089c200220ce1800f2869838250294,
  0xd88d04425df20600240008a238022848008a00140c080026530140a5040260e00e0c0800265300e0a5040260e,
  0x2002288018009407227901c89f186003c000883180227060089d00d88d04425df20700240048a238122848048a0,
  0x406227901889f187003c004883181227060489d1812291e008a4001228d8008a3791977d63e23400022806008a1,
  0x2869830e382931861948e383011802291e048a4000228d8048a3791977d63e23400122806048a1201228801c009,
  0x38125f8e0497d38125f0c1c0373872600e1c97f38025f8e0097d38025f0c180372869830e502931871948e50301,
  0x3860028008981380022c80088b3140c04e1c6523140a4c40260c30e0c04e1865230e0a4c40260c3862600e1897f,
  0x58725fd61c98010600dc60097c18025f460097e00d88cc4425dd3870028010981381022c80488b00d88cc4425dd,
  0x10700dc60497c18125f460497e181260de009830042609408982791977563e233000222c60008b102260461800a,
  0x3801fa4e2003b180260de049830022609410982791977563e233001222c60408b104260461c00a58625fd618980,
  0x30801048200403808ca083200a7950ad1e0c6367130c79c4c2b438200ece187e93861eace007ab38200f4e2003d,
  0x7801e49e20048003a89000e6b220a0114a1637720d824d8360bd20d82518360be00c83388320e02029a4c832009,
  0x7930ad1e4c31e58318d9c542b438800ece007e938800f4e0803d3801eace187ab3861fa4e0803b7801e41e00701,
  0x39ac8a1637720d824d8360bd20d82518360be00c83388320e030201048080402029a4c8320093808ca083200a,
  0x18e802801a3282080100c2004118e802462269318e8380e3a0ce7861e41e187017861e49e08048003a890810045,
  0x38f82f5e3e09318e802801a32818e80246226932020100c0804118e8380e3a0ce38f82f9e3e09438f82f5e3e093,
  0x40b8ddcc280455899ac9626a245820035828a2540803a9c180d42040035810a2540203a9c000d438f82f9e3e094,
  0x7042894c1000d3820120e187923861c04e1879040b8ddd6266b23040115626a243880120e007923801c04e00790,
  0xc8024a020e10029a48238af900c80280320e22808c9c238af830603500200ea70a289460800d30003500080ea,
  0x3120accc4831d3802c00038aff3801f9060003a3802bfce00afe20e00e860003c40c82c40360b940c82c80360b8,
  0x8e2be4e226921068384e3a0090039ac400eb022858dd8a16b017801de5e007587801ddd83804738118d125c2b3,
  0x3889a4841a3271068384e3a0e23002be4c00af858f82e1e3a0b258f82e5e3a0b108e2be041a32738e8388e3a00a,
  0x48e10f9a40b0378c03ade0000d4050034014b0340203adc0043e38e82c4e3a0b278f82e5e3e0b838e8024e3a00a,
  0xc80280320093920c74e482b34170acc60463418000f083803a3802bf8e00aff18000e8e007e400e2bfce00b00,
  0x385ac0480eb023858dd880e6b120d82e08360b900c82c80320b13002be0c00af900c8388a020e12808c9c00a692,
  0x1052c0d41400d40bac0502e376589ac096266b120e011ce007773801d60e00779580011d03875840e1ddd038779,
  0xe1de403877700e1d606000477899ac542e376789ac0942eb013800034e300eb7902c0c23843e30010f80080eb,
  0x78010dd65c44551530a1e5c3cd415309d65c444602a88980a6dc402abf500a6da780a88de0238f680abf1a0238e,
  0x38000fde40c2a21621c8e589553862554e1893920621c881885578030a9e00c2939000fce4003e78010e1e5c3cc,
  0x2858ca883600a3862454e1c91e20620a881c8347802f59e00bd53900110e4004338000f9e40c292162154e58939,
  0x5068e3941aafc4068e3d01aa237889b69e22afd5889b71622a22710305d840c150039a548360097103061840c16,
  0x40b8ca96266956003059800c157003061c00c175971111054c277970f35454c285971115e004377970f31e00438,
  0x6003069800c197003071c00c1b380010de40bd521720d0e5c91e3800111e40bd621620a8e5891538f8028e3e009,
  0x38624e4e18955710306d840c1900e2b9460000b7103071840c1a30c285060000c305003081400b3032850014ae5,
  0x396255485887279030a8e0003f39624e485885579030a4e0003e39000f8e4003f78030a5e00c2a2062154818872,
  0x7902f58e00044397247885c8347902f54e00043700305dc00c186003055800c160039a54a1632a20d802483600a,
  0x7870f3161c4457870f3561c444602a88900aafd780a88da02afc6029b7100a6da7808e3da0238e396245485882a,
  0x6103055c40c17390010ce400447802f55e00bd620720d081882a3872478e1891579010e1e4043750a30a1028c27,
  0x700306dc00c1c6003065800c1a0052b94c0ca14205002cc1400c38f802902e32a6103059c40c1838f8025626695,
  0x7889b696226dc506abf101aa23788abf5622a221800030c30a146103069c40c1c180002c038ae56103065c40c1b,
  0x3803760618036380375c6180345871111e1c3cd5871115e1c3cc40a309d428c2879010dde404385068e3901a38f,
  0x202b70000adbf3803780e00ddf380b778a02ddd3940a6061c6113940c2461c6623803770e00ddb3803768e00dd9,
  0x7803795e00de4780378ce1c03920a018400edcc7803788a16de17872c18e1cb2a78728a0e1ca5b308017c82005e,
  0x18001c46180083871988c503093871844c5029818600d0e00dd718600d8e00dd83803764e00dda380376ce00ddc,
  0x437a8010de940022456000743871670e1c5b9314073dc501fc10237a0008de7102379800854300021e0618007,
  0x1872ca961cb06106b77401adde380377ce00de0388b6fc622dc02080178c2005f78037b9e00ded78037b1e00deb,
  0x79407f0e501cf18716e461c59c1860020600071186001c000878002150c408de6002379c408de8187296d61ca28,
  0x3803790e00de540bb784e00de2589b730c280617802c09e00a247802bf5e00a223870028010df140237c1408def,
  0x10237bc008df010437c461c00a38037ace00dec38037b4e00dee18001d000089110437a4410dea18700e4e00de3,
  0x60d2fb8834bed00c80dc80ade0002b70800addf18c803ce00f64280bcfce00f633802888e00afd3802890e00b02,
  0x389984842e29900d199025830a3803da4e00f683803d9ce005373803d98e00f6500c00d4e1800a60d2a04834a49,
  0x3803d9083a00f388b77ce22dc2188b780c3a037003b73800ede2285bd85e00f6d7803db1e00f6b7803da9618028,
  0xc001863a0070022568e00f6e00236d8008db820236dc808db900d2fb5034bee00d2925034a813803d8c41af3f,
  0x3803da0e00f697802bf1e00b01780288de3e04520d002400cd7d40236ed808dbc00d16ed2581fb00d16782581d0,
  0x3803db800895a00c801c0300060160c288346647858a6580e61238600280300353803d94e00f6638014dce00f67,
  0x7803dc5e00f70003371800cdc57803dbd008971016074083459e41607ec8345bb20236e4808db700236e0008db6,
  0x20236f0008dbb20335f40340093803db502ef61589b789626dce18600a0e00f6a3803dace00f6c78005e1e00f72,
  0x3809f24600ac93803dc0e00f713803dc8e0017800225c4e00f6f203371480cdc620d8114e00a233802c04e00afc,
  0x3814284c480303812e7ce04bc6380428ce010a23804284c300303841e646047ca3809f24604ac93821e646007ca,
  0x3801f20e010a43812b2401a7c93811f28a107993802b2401a7c93801f28a087993802e7ce00bc6381428ce050a2,
  0x38c00c06010a118042886010a37802ab5a089ef3810014e050a53811f20e050a47812ab5a109ef3800014e010a5,
  0x18142886050a3181429de010a71814299e010a638427bc604aad18042906007c818042946000055812f19604b9f,
  0x180429de050a71804299e050a638227bc600aad18142906047c818142946040055802f19600b9f39200c06050a1,
  0x38044b8e0112d1892f5c6247de5892f616247a718e3544030f0a388a3e8e229d638e3548e3a031188a398e3a032,
  0x3890015e0113460cc299e0113338b27a4624aab38b279525a9e9108000c02000238044c8e0113138044c0e0112f,
  0x3891f78e24bd700c80c880a8e600c80c4e38d52002a75800a8fa00c3c28638d517802b4de00ac17802820c34033,
  0x38b27d4624abe38b2818624ad238044e4e0113838044dce0113638044d403201918e80802080047891e9de24bd8,
  0x38044bce0113038044c4e011320080008420003003b56400ed1a0113c3863cd5678044f1e0113b78044e963a023,
  0x82001083202038e8064e0113538044d8e0113738044e0e01139397a7a4a2c9e53892aaca2c9e938044b4e0112e,
  0x38044d0624005780450de011427804505e011406820091e0113f78044f9e0113d3892b48a2ca063892af8a2c9f5,
  0x38f3558444f0e589b469626d5960c808ce0113a38044ece0113c10d00cce00a083802b04e00ad338044cd63b0a6,
  0x84414030001382441463800118c03c00000003804500e011413804508e0114338044f4e0113e38044fca08024,
  0xc00bc620d54188b550018f0b00c00b8e20d53388b54c418f0901027980409eb79127ac834aac3024420031087,
  0xc421cc09108702442d03109a7824424e3c00478012a9e009f678013dde00ac078092a9e029f678093dde02ac0,
  0x2354ce3802e2023550e3802f00d2ab1a449eb11027ac4409e600000006300f018e0004e0910500c0004021105,
  0x78e426922110b4062b010189f640613dd0184aa380ab00e024f7380a7d8e024aa2803c24e22d533803c2c622d54,
  0x406ab0101a4f7406a7d901a4aa1063c2400ad53388354c03002e0063c2c80ad54188355003002f20d0011021109,
  0x3b55ca14f0d00692a801a9f600693dc01aac038e00bc808d5438e00b8008d53202b550e00f0b002b54ca00f09,
  0x18f0010e0910900c4268c0910b3802b00e004f738027d8e004aa40b3c3480ed57589355c83403378f00cc00cd57,
  0x789b55d42cf0d3853c35626d57203355d63c033088442ce3909a008442403400400612a80184f700627d8018ac0,
  0x7800251e0009338b8111e000927810251e040933918111e040927800251e000933918111e0009200d00cde24d57,
  0x3908111e00092702025c4080967820254a3c00c7810251e0409338b8111e04092702025c4080967820254a3c00c,
  0x18a80e5e3009a18482646120987800251e0009338a8111e000927810251e040933908111e040927800251e00093,
  0x7820254a3c00c7800251e000933858111e0009218a80e5e3009a18482646120987810251e0409338a8111e04092,
  0x702025c4080967820254a3c00c18480e5e3009a18a826462a0987800251e000933848111e00092702025c408096,
  0x3848111e04092702025c4080967820254a3c00c7810251e040933858111e0409218580e5e3009a1908264642098,
  0x18580e5e3009a1908264642098702025c4080967820254a3c00c18480e5e3009a18a826462a0987810251e04093,
  0x7800f504140d450a835502a0ec7800f4c6143d27800f45e003d03888f3de003ce7878f35e1e3cc7800f2de003ca,
  0x1848295e003d718b80d862e0347800f45e003d038e8f3de003ce78d8f35e363cc7800f2de003ca7800f59e003d5,
  0x19180d86460347800f59e003d57800f504140d451083550420ec7800f4c6143d2104828dc003da38a8f64e2a3d8,
  0x7800f45e003d03828f3de003ce7818f35e063cc7800f2de003ca105828dc003da3908f64e423d81858295e003d7,
  0x3808f3de003ce7838f35e0e3cc7800f2de003ca7800f59e003d57800f504140d450483550120ec7800f4c6143d2,
  0x50583550160ec7800f4c6143d23898f88e263e17800f81e003df7800f79e003dd7800f71e003db7800f45e003d0,
  0x7800f2de003ca38f8f88e3e3e17800f81e003df7800f79e003dd7800f71e003db7800f59e003d57800f504140d4,
  0x10a828dc003da3848f64e123d818a8295e003d718580d86160347800f45e003d038c8f3de003ce78f8f35e3e3cc,
  0x7800f81e003df7800f79e003dd7800f71e003db7800f45e003d03868f3de003ce7898f35e263cc7800f2de003ca,
  0x7800f79e003dd7800f71e003db110828dc003da3858f64e163d81908295e003d718480d86120343838f88e0e3e1,
  0x19080d86420347800f59e003d57800f504140d451183550460ec7800f4c6143d23818f88e063e17800f81e003df,
  0x7800f59e003d57800f504140d450b835502e0ec7800f4c6143d210b828dc003da3918f64e463d818b8295e003d7,
  0x38b8f64e2e3d81918295e003d718a80d862a03438d8f88e363e17800f81e003df7800f79e003dd7800f71e003db,
  0x38c8121e006fc7839bede006fa3878f88e1e3e17800f81e003df7800f79e003dd7800f71e003db111828dc003da,
  0x7819bede006fa7801c1de007067801c15e007047801c0ce460487801c08e267017801c01e006ff7801bf9e006fd,
  0x7801c2de0070a78003b1e007097869c21c1e3d460d0034e260eb7801c01e006ff7801bf9e006fd3868121e006fc,
  0x78003b1e0070978c9c21c363d460d0034e3e0eb7801c1de007067801c15e007047801c0ce2e0487801c08e3e701,
  0x7801c0ce420487801c08e0e7017801c01e006ff7801bf9e006fd38e8121e006fc7899bede006fa7801c2de0070a,
  0x3819c34a0670c7801c01e006ff7801bf9e006fd3888121e006fc78f9bede006fa7801c1de007067801c15e00704,
  0x7801c1de007067801c15e007047801c0ce2a0487801c08e06701190802402a0a43858099e004893819c3ca0670e,
  0x7801bf9e006fd3808121e006fc7879bede006fa18a80240420a43848099e004893839c3ca0e70e3839c34a0e70c,
  0x3828121e006fc78d9bede006fa7801c2de0070a78003b1e007097809c21c063d460d0034e0e0eb7801c01e006ff,
  0x60d0034e060eb19180240120a438b8099e004893879c3ca1e70e3879c34a1e70c7801c01e006ff7801bf9e006fd,
  0x18b80240160a43918099e0048938d9c3ca3670e38d9c34a3670c7801c2de0070a78003b1e007097829c21c0e3d4,
  0x78003b1e0070978e9c21c3e3d460d0034e360eb7801c1de007067801c15e007047801c0ce160487801c08e36701,
  0x3899c3ca2670e3899c34a2670c7801c1de007067801c15e007047801c0ce120487801c08e1e7017801c2de0070a,
  0x38f9c34a3e70c7801c2de0070a78003b1e007097889c21c263d460d0034e1e0eb18480240460a438a8099e00489,
  0x78122a1e048a7790a299e048a578022a1e008a7790a299e008a5185802402e0a43908099e0048938f9c3ca3e70e,
  0x184a2a4e2e02978122a1e048a778aa299e048a57801f09e0051f184a2a4e2e02978022a1e008a778aa299e008a5,
  0x78022a1e008a778ba299e008a578122a1e048a7791a299e048a578022a1e008a7791a299e008a57801f09e0051f,
  0x784a299e008a578022b5e008ac78022ade008aa78122a1e048a778ba299e048a578022b5e008ac78022ade008aa,
  0x78022b5e008ac78022ade008aa78022a1e008a7785a299e008a57801f09e0051f18aa2a4e1602978022a1e008a7,
  0x18aa2a4e1602978122a1e048a7784a299e048a578022b5e008ac78022ade008aa7801f09e0051f190a2a4e12029,
  0x7801f09e0051f190a2a4e1202978022b5e008ac78022ade008aa78122a1e048a7785a299e048a57801f09e0051f,
  0x78aa615e00984781261de04986790a615e04984780261de00986790a615e0098478022b5e008ac78022ade008aa,
  0x6001f080120a2184a621e2e029781261de0498678aa615e049846001f080120a2184a621e2e029780261de00986,
  0x7802629e00989780261de0098678ba615e00984781261de04986791a615e04984780261de00986791a615e00984,
  0x780261de00986784a615e00984112a631e0098b7802629e00989781261de0498678ba615e04984112a631e0098b,
  0x190a621e12029114a631e0098b7802629e00989780261de00986785a615e009846001f0802a0a218aa621e16029,
  0x6001f0802a0a218aa621e16029781261de04986784a615e04984116a631e0098b7802629e009896001f080420a2,
  0x7802629e009896001f080420a2190a621e12029114a631e0098b7802629e00989781261de04986785a615e04984,
  0x68028b0e2405e78028ac44000878028a9e00a29788a8a1e18a27782a8a1e00a2718380e5e00a26116a631e0098b,
  0x7909855e00a2f78028a9e00a2978ea8a1e18a27780a8a1e00a2718180e5e00a2660028b9e00a2d68628b0e0c05e,
  0x60028b9e00a2d68628b0e0c05e68028b0e2405e78028ac440008383a7fde00a303019054e2a7203818111e00a01,
  0x782a8a1e18a27788a8a1e00a2718380e5e00a26381a7fde00a303039054e427203838111e00a0178a9855e00a2f,
  0x78ea8a1e00a2718180e5e00a2660028b9e00a2d68628b0e0c05e68028b0e2405e78028ac44000878028a9e00a29,
  0x78028ac440008383a7fde18a303818111e18a013019054e2a7207909855e18a2f78028a9e00a29780a8a1e18a27,
  0x381a7fde18a303838111e18a013039054e4272078a9855e18a2f60028b9e00a2d68628b0e0c05e68028b0e2405e,
  0x3079054e127203878111e00a017919855e00a2f78028a9e00a2978ca8a1e18a27786a8a1e00a2718780e5e00a26,
  0x3079054e127207919855e18a2f78028a9e00a29786a8a1e18a2778ca8a1e00a2718780e5e00a26389a7fde00a30,
  0x78b9855e18a2f38fa7fde00a3030d9054e1672038d8111e00a0178b9855e00a2f389a7fde18a303878111e18a01,
  0x60028b9e00a2d68628b0e0c05e68028b0e2405e78028ac44000838fa7fde18a3038d8111e18a0130d9054e16720,
  0x68628b0e0c05e68028b0e2405e78028ac440008387a7fde00a303099054e467203898111e00a017849855e00a2f,
  0x38f8111e00a017859855e00a2f387a7fde18a303898111e18a013099054e467207849855e18a2f60028b9e00a2d,
  0x78eac15e00b0438da7fde18a3038f8111e18a0130f9054e2e7207859855e18a2f38da7fde00a3030f9054e2e720,
  0x301904de00b0938a9c8ce0ea0e790985125c2ac7802c20e0ea0f40e2c11038b0778eac19e00b07780ac15e02b06,
  0x40e299d600a693810175e00a6720f017483c05f40e2c11038b07788ac19e00b07782ac15e0ab06788ac15e00b04,
  0x3810175e00a6720f017483c05f303904de00b093909c8ce06a0e78a985125c2ac7802c20e06a0f301017d038a69,
  0x7802c20e26a0f40e2c11038b0778cac19e00b07786ac15e1ab0678cac15e00b04301017d038a6940e299d600a69,
  0x40e2c11038b07786ac19e00b0778cac15e32b06786ac15e00b04307904de00b093849c8ce26a0e791985125c2ac,
  0x3859c8ce3ea0e78b985125c2ac7802c20e3ea0f389a83ce26a0e3920ab1038b0940e2c20e127237919850c1e413,
  0x788ac15e22b06782ac15e00b0438fa83ce3ea0e3920ab1038b0940e2c20e1672378b9850c3641330d904de00b09,
  0x780ac15e00b04301017d038a6940e299d600a693810175e00a6720f017483c05f40e2c11038b07782ac19e00b07,
  0x383a83ce0ea0e3920ab1038b0940e2c20e2a7237909850c0641340e2c11038b07780ac19e00b0778eac15e3ab06,
  0x3920ab1038b0940e2c20e4272378a9850c0e413301017d038a6940e299d600a693810175e00a6720f017483c05f,
  0x3810175e00a6720f017483c05f309904de00b093919c8ce1ea0e784985125c2ac7802c20e1ea0f381a83ce06a0e,
  0x7859850c3e41330f904de00b0938b9c8ce36a0e785985125c2ac7802c20e36a0f301017d038a6940e299d600a69,
  0x301017d038a6940e299d600a693810175e00a6720f017483c05f38da83ce36a0e3920ab1038b0940e2c20e2e723,
  0x7879a6060600958030b5e00c2c78030ac21005c387a83ce1ea0e3920ab1038b0940e2c20e467237849850c26413,
  0x381a7b1e00c3278030c5e00c30580125de004d778030bc0100145801ef5e007fe78030b8810041181833d6060e3,
  0x78030ac21005c30185bde00c3878030dde00c3638a9501e00c3578030d1e00c333818121c2425a7911799e445e4,
  0x580125de004d778030bc0100145801ef5e007fe78030b8810041183833d60e0e378d9a6060e00958030b5e00c2c,
  0x189833d640c2d790135de407fe589838de40c2c79030bde40c2e78f9a61e40c2b00f005083c041189802423c05c,
  0x3909501e00c3578030d1e00c333838121c2425a7911799e445e4383a7b1e00c3278030c5e00c30590125d6407bd,
  0x58f838de40c2c79030bde40c2e7899a61e40c2b00f005083c04118f802423c05c30385bde00c3878030dde00c36,
  0x187833d61e0e37819a6061e00958030b5e00c2c78030ac21005c590125d6407bd18f833d640c2d790135de407fe,
  0x7911799e445e4387a7b1e00c3278030c5e00c30580125de004d778030bc0100145801ef5e007fe78030b8810041,
  0x58030b5e00c2c78030ac21005c30785bde00c3878030dde00c363849501e00c3578030d1e00c333878121c2425a,
  0x7811791e40c30580125de004d778030bc0100145801ef5e007fe78030b881004118d833d6360e37839a60636009,
  0x30985bce465403898120e269ec79030e1e40c357120969e40c3279030dde40c347811799e40c3179030d9e40c33,
  0x78030dde00c363859501e00c3578030d1e00c3338d8121c2425a7911799e445e438da7b1e00c3278030c5e00c30,
  0x79030e1e40c357120969e40c3279030dde40c347811799e40c3179030d9e40c337811791e40c3030d85bde00c38,
  0x78030b8810041189833d6260e378f9a6062600958030b5e00c2c78030ac21005c30f85bce2e54038f8120e3e9ec,
  0x79030bde40c2e78d9a61e40c2b00f005083c041183802423c05c580125de004d778030bc0100145801ef5e007fe,
  0x7899a6063e00958030b5e00c2c78030ac21005c590125d6407bd183833d640c2d790135de407fe583838de40c2c,
  0x79030d9e40c337811791e40c30580125de004d778030bc0100145801ef5e007fe78030b881004118f833d63e0e3,
  0x181802423c05c30385bce425403838120e0e9ec79030e1e40c357120969e40c3279030dde40c347811799e40c31,
  0x590125d6407bd181833d640c2d790135de407fe581838de40c2c79030bde40c2e7879a61e40c2b00f005083c041,
  0x3818120e069ec79030e1e40c357120969e40c3279030dde40c347811799e40c3179030d9e40c337811791e40c30,
  0x3919501e00c3578030d1e00c333898121c2425a7911799e445e4389a7b1e00c3278030c5e00c3030185bce2a540,
  0x58d838de40c2c79030bde40c2e7839a61e40c2b00f005083c04118d802423c05c30985bde00c3878030dde00c36,
  0x38f8121c2425a7911799e445e438fa7b1e00c3278030c5e00c30590125d6407bd18d833d640c2d790135de407fe,
  0x7811799e40c3179030d9e40c337811791e40c3030f85bde00c3878030dde00c3638b9501e00c3578030d1e00c33,
  0xf005083c041187802423c05c30d85bce1654038d8120e369ec79030e1e40c357120969e40c3279030dde40c34,
  0x7811791e40c30590125d6407bd187833d640c2d790135de407fe587838de40c2c79030bde40c2e7819a61e40c2b,
  0x30785bce125403878120e1e9ec79030e1e40c357120969e40c3279030dde40c347811799e40c3179030d9e40c33,
  0x502165d01259678037dde1c06178037d9e1c06078037d5e00df478005050105483829671e00df378aae35e00df2,
  0x3948949e00df9381829de00df878037d5e00df478005050105483809671e00df3790ae35e00df278032e1e00ce2,
  0x383829de00df878032e1e00ce2502165d01659678037dde1c06178037d9e1c060780058d60453a78037ede00dfa,
  0x78037d5e00df478005050105483889671e00df3784ae35e00df2780058d60453a78037ede00dfa3968949e00df9,
  0x780050501054838e9671e00df3785ae35e00df278032e1e00ce2502165d02a59678037dde1c06178037d9e1c060,
  0x78037dde1c06178037d9e1c06038382ade00dff3839ad5e00dfe78037f5e00dfc38185b860c53278037d5e00df4,
  0x791ae35e00df238182ade00dff3819ad5e00dfe78037f5e00dfc38385b860c53278032e1e00ce2502165d042596,
  0x780058d60453a78037ede00dfa3928949e00df9387829de00df878037d5e00df478005050105483869671e00df3,
  0x3899ad5e00dfe78037f5e00dfc38785b860c53278037d5e00df4780050501054838c9671e00df378bae35e00df2,
  0x78037f5e00dfc38d85b860c532780058d60453a78037ede00dfa3938949e00df938d829de00df838982ade00dff,
  0x389829de00df878032e1e00ce2502165d02e59678037dde1c06178037d9e1c06038f82ade00dff38f9ad5e00dfe,
  0x78032e1e00ce2502165d04659678037dde1c06178037d9e1c060780058d60453a78037ede00dfa3978949e00df9,
  0x78037ede00dfa3958949e00df938f829de00df838782ade00dff3879ad5e00dfe78037f5e00dfc38985b860c532,
  0x790ae3cc321cf7803dd1e00f7338d82ade00dff38d9ad5e00dfe78037f5e00dfc38f85b860c532780058d60453a,
  0x7803dd1e00f737803df9e00f7d7803df0052f7b38182a4c4a2537803de8c1ef797803de1e00f777803dd9e00f75,
  0x780165d808cb87803379e00ce07878785e00f7f60d01818340617803de1e00f777803dd9e00f7578aae3cc1a1cf,
  0x7803379e00ce078d8785e00f7f60d01818340617803df9e00f7d7803df005af7b38382a4c4e2537803de8c36f79,
  0x38782a4c522537803de8c06f797803de1e00f777803dd9e00f75791ae3cc3a1cf7803dd1e00f73780165d808cb8,
  0x381b885e00f807803de1e00f777803dd9e00f7578bae3cc221cf7803dd1e00f737803df9e00f7d7803df004af7b,
  0x7803df9e00f7d7803df004ef7b38d82a4c5a2537803de8c0ef797899ad1e260aa7803e11e00f837803e09e00f81,
  0x7803dd9e00f75784ae3cc021cf7803dd1e00f7378f9ad1e3e0aa7803e11e00f837803e09e00f81383b885e00f80,
  0x785ae3cc0a1cf7803dd1e00f73780165d808cb87803379e00ce07818785e00f7f60d01818340617803de1e00f77,
  0x60d01818340617839ad1e0e0aa7803e11e00f837803e09e00f81387b885e00f807803de1e00f777803dd9e00f75,
  0x7819ad1e060aa7803e11e00f837803e09e00f8138db885e00f80780165d808cb87803379e00ce07838785e00f7f,
  0x7803379e00ce078f8785e00f7f60d01818340617803df9e00f7d7803df005ef7b38982a4c562537803de8c3ef79,
  0x7803e09e00f81389b885e00f807803df9e00f7d7803df0056f7b38f82a4c5e2537803de8c26f79780165d808cb8,
  0x38fb885e00f80780165d808cb87803379e00ce07898785e00f7f60d018183406178d9ad1e360aa7803e11e00f83,
  0x78142a9e050a93812ed5e050a878042a9e010a93802ed5e010a87879ad1e1e0aa7803e11e00f837803e09e00f81,
  0x78042ade0006278142a9e050a93812ed5e050a87802a11e00b7a78042ade0006278042a9e010a93802ed5e010a8,
  0x78042a9e010a93802ed5e010a878142a9e050a93812ed5e050a878042a9e010a93802ed5e010a87802a11e00b7a,
  0x3802ed5e010a8789c2bde010ae78042b5e010ac78142a9e050a93812ed5e050a8789c2bde010ae78042b5e010ac,
  0x783c2bde010ae78042b5e010ac78042a9e010a93802ed5e010a87802a11e00b7a78042ade0006278042a9e010a9,
  0x78042ade0006278142a9e050a93812ed5e050a8781c2bde010ae78042b5e010ac7802a11e00b7a78042ade00062,
  0x7802a11e00b7a78042ade00062783c2bde010ae78042b5e010ac78142a9e050a93812ed5e050a87802a11e00b7a,
  0x780452921e1d37804525e01148786ae20620b86780451de011467804515e01144781c2bde010ae78042b5e010ac,
  0x7804525e0114878cae20620b86780451de011467804515e01144780130de005233868248e1a0bf7801f1481a094,
  0x38c8248e320bf7801f1483209478045292361d37800795e001e47804541e0114f7804539e0114d7804531e0114b,
  0x780451de011467804515e011447800795e001e47804541e0114f7804539e0114d7804531e0114b780130de00523,
  0x7804515e01144780130de005233808248e020bf7801f1480209478045292061d37804525e01148780ae20620b86,
  0x300824de00cc650c168de01151780340de00d0129200b4a4c0447804525e01148782ae20620b86780451de01146,
  0x50c168de01151780340de00d0129200b4a4c044780130de005233828248e0a0bf7801f1480a094780452920e1d3,
  0x7804539e0114d7804531e0114b7804525e0114878eae20620b86780451de011467804515e01144302824de00cc6,
  0x29200b4a4c0447804525e01148788ae20620b86780451de011467804515e011447800795e001e47804541e0114f,
  0x7800795e001e47804541e0114f7804539e0114d7804531e0114b306824de00cc650c168de01151780340de00d01,
  0x38e8248e3a0bf7801f1483a094780452923e1d330c824de00cc650c168de01151780340de00d0129200b4a4c044,
  0x7801f1482209478045292261d37800795e001e47804541e0114f7804539e0114d7804531e0114b780130de00523,
  0x7804531e0114b308824de00cc650c168de01151780340de00d0129200b4a4c044780130de005233888248e220bf,
  0x30e824de00cc650c168de01151780340de00d0129200b4a4c0447800795e001e47804541e0114f7804539e0114d,
  0x40648e1e0123840c1689e385a278048dde385a040648d402c55240648d9e0123670f8615c361856851549e01235,
  0x386824de0123938682f525402d40648d402c55240648d9e012367098615c1e1856851549e0123540c1681019237,
  0x38c82f525402d40c168101923740648e1e0123840c1689e385a278048dde385a04883319e0123a78033fd250044,
  0x40648d402c55240648d9e0123670d8615c3e1856851549e012354883319e0123a78033fd25004438c824de01239,
  0x40648d9e012367078615c261856851549e0123540c168101923740648e1e0123840c1689e385a278048dde385a0,
  0x40c1689e385a278048dde385a039300b4e1a0bd3920111018cff40648e4e1a09340648e9c08cc640648d402c552,
  0x6851549e0123539300b4e320bd3920111018cff40648e4e3209340648e9c08cc640c168101923740648e1e01238,
  0x4883319e0123a78033fd250044380824de0123938082f525402d40648d402c55240648d9e012367038615c06185,
  0x3920111018cff40648e4e0209340648e9c08cc640648d402c55240648d9e012367018615c0e1856851549e01235,
  0x40648e4e0a09340648e9c08cc64883319e0123a78033fd250044382824de0123938282f525402d39300b4e020bd,
  0x38e82f525402d40c168101923740648e1e0123840c1689e385a278048dde385a039300b4e0a0bd3920111018cff,
  0x40c168101923740648e1e0123840c1689e385a278048dde385a04883319e0123a78033fd25004438e824de01239,
  0x78033fd250044388824de0123938882f525402d39300b4e3a0bd3920111018cff40648e4e3a09340648e9c08cc6,
  0x5804a600400027804a5c00000039300b4e220bd3920111018cff40648e4e2209340648e9c08cc64883319e0123a,
  0x780a0b9e0129c4004a6c00129a48c4a640040d74864a6400c0d75884a600100024804a640240d75824a60028002,
  0x7804a85e032a07804a81e0129f7842edde1929e786ca79e1929d78a2edde0129e780ca79e0129d782018de0082e,
  0x48c4a640040d74864a6400c0d75884a600100024804a640240d75824a600280025804a600400027804a5c000000,
  0x7824a81e0929f786ca79e3129d7902edde0929e780018de0882e780ca79e0929d780a0b9e0929c4004a6c00129a,
  0x78cca79e1929d78a2edde0129e782ca79e0129d782018de0082e782a0b9e0129c7824a85e032a07852edde3129e,
  0x7902edde0929e780018de0882e782ca79e0929d782a0b9e0929c7804a85e0b2a07804a81e0129f7842edde1929e,
  0x5824a600280025804a600400027804a5c0000007824a85e0b2a07852edde3129e7824a81e0929f78cca79e3129d,
  0x782018de0082e780a0b9e0129c4004a6c00129a48c4a640040d74864a6400c0d75884a600100024804a640240d7,
  0x7804a5c0000007804a85e032a07804a81e0129f7842edde1929e780ca79e1929d78a2edde0129e786ca79e0129d,
  0x4004a6c00129a48c4a640040d74864a6400c0d75884a600100024804a640240d75824a600280025804a60040002,
  0x78b2edde3929e7912edde2129e786018de2082e7884a81e2129f786ca79e3929d780ca79e2129d780a0b9e2129c,
  0x7842edde1929e782ca79e1929d78a2edde0129e78cca79e0129d782018de0082e782a0b9e0129c7884a85e032a0,
  0x786018de2082e7884a81e2129f78cca79e3929d782ca79e2129d782a0b9e2129c7804a85e0b2a07804a81e0129f,
  0x4804a640240d75824a600280025804a600400027804a5c0000007884a85e0b2a078b2edde3929e7912edde2129e,
  0x780018de0882e786ca79e0929d780a0b9e0929c4004a6c00129a48c4a640040d74864a6400c0d75884a60010002,
  0x5804a600400027804a5c0000007824a85e032a07852edde3129e7824a81e0929f780ca79e3129d7902edde0929e,
  0x780a0b9e2129c4004a6c00129a48c4a640040d74864a6400c0d75884a600100024804a640240d75824a60028002,
  0x7884a85e032a078b2edde3929e7912edde2129e786018de2082e7884a81e2129f780ca79e3929d786ca79e2129d,
  0x7852edde3129e7824a81e0929f782ca79e3129d7902edde0929e780018de0882e78cca79e0929d782a0b9e0929c,
  0x7912edde2129e786018de2082e7884a81e2129f782ca79e3929d78cca79e2129d782a0b9e2129c7824a85e0b2a0,
  0x78eca79e1929d78a2edde0129e788ca79e0129d782018de0082e788a0b9e0129c7884a85e0b2a078b2edde3929e,
  0x7902edde0929e780018de0882e788ca79e0929d788a0b9e0929c7804a85e232a07804a81e0129f7842edde1929e,
  0x78eca79e0129d782018de0082e788a0b9e0129c7824a85e232a07852edde3129e7824a81e0929f78eca79e3129d,
  0x788ca79e2129d788a0b9e2129c7804a85e232a07804a81e0129f7842edde1929e788ca79e1929d78a2edde0129e,
  0x788a0b9e0929c7884a85e232a078b2edde3929e7912edde2129e786018de2082e7884a81e2129f78eca79e3929d,
  0x7824a85e232a07852edde3129e7824a81e0929f788ca79e3129d7902edde0929e780018de0882e78eca79e0929d,
  0x78b2edde3929e7912edde2129e786018de2082e7884a81e2129f788ca79e3929d78eca79e2129d788a0b9e2129c,
  0x7810285e040a0712027de180337800279e0009d70c0271c3009b7800279e0009d70c0271c3009b7884a85e232a0,
  0x7800289e000987800285e000a070c027de1c0337800285e000a070c027de1c0337810285e040a0712027de18033,
  0x2150025e000a57800291c000a32150025e000a57800291c000a300f00a5e000997800289e0009800f00a5e00099,
  0x780029de000a678002a582c0a8780029de000a620f0025e040a57810291c040a320f0025e040a57810291c040a3,
  0x78002bd60603e78002b9e000ad78002b1c3a07b20502ac8140aa78002b1c5207b20502ac8140aa78002a582c0a8,
  0x20302ac80c0aa78102a58240a8781029de040a678102a58240a8781029de040a678002bd60203e78002b9e000ad,
  0x78102bd60203e78102b9e040ad78102bd60603e78102b9e040ad78102b1c3a07b20302ac80c0aa78102b1c5207b,
  0x7800fa1e003e77800f99e003e57800f91e003e37800fa9e003e97800fa1e003e77800f99e003e57800f91e003e3,
  0x7800fb9e003ed7808fb1e023eb7800fc9e003f17800fc1e003ef7800fb9e003ed7818fb1e063eb7800fa9e003e9,
  0x7800fd1e003f37800fe9e003f97800fe1e003f77800fd9e003f57800fd1e003f37800fc9e003f17800fc1e003ef,
  0x7800535e0014f7800ff9e060a07800ff5e003fc7800fede060a17800fe9e003f97800fe1e003f77800fd9e003f5,
  0x7801011e004037801009e004017001001c003ff7800535e0014f7800ff9e020a07800ff5e003fc7800fede020a1,
  0x7801021e00407700101963840538900bce2402e7801011e004037801009e004017001001c003ff38900bce2402e,
  0x7801031e0040b38900c8e2403178010296384097801021e00407700101963840538900c8e240317801029638409,
  0x851049e004117801041e0040f0851039e0040d7801031e0040b0851049e004117801041e0040f0851039e0040d,
  0x3879060e1e4170051059e004157801051e004137801069e004193869060e1a4170051059e004157801051e00413,
  0x7801079e0041d7801071e0041b7801089e004217801081e0041f7801079e0041d7801071e0041b7801069e00419,
  0x7801091e0042378010a9e0042978010a1e004277801099e004257801091e004237801089e004217801081e0041f,
  0x78010c9e0043138f10c044442f78010b9e0042d78010b1e0042b78010a9e0042978010a1e004277801099e00425,
  0x18090e060243778010d9e0043578010d1e0043378010c9e0043138f10c044442f78010b9e0042d78010b1e0042b,
  0x7801c446060207801c4005000478010e9e0043918190e060643778010d9e0043578010d1e0043378010e9e00439,
  0x780853961c0235801c55e007145801c4de007127801c446020207801c400500045801c55e007145801c4de00712,
  0x7801c65e067187801c61e007177801c59c48121781853961c0237801c65e027187801c61e007177801c59c48121,
  0x5801c71e0071b7801c68c4803070e0564e1c0055801c79e0071d5801c71e0071b7801c68c4803070e0564e1c005,
  0x7801c85e006587801c81e0071f0911c9103402c7801c8da107227801c85e006587801c81e0071f5801c79e0071d,
  0x7801c99e007257819a8503402b7801ca9e007297801ca1e007277801c99e007250911c9103402c7801c8da10722,
  0x7800ef903000d7801cbd85a72e7801cb5e002727801cb1e0072b7809a8503402b7801ca9e007297801ca1e00727,
  0x3148629e007347801ccde007327801cc5e007307800ef903000d7801cbd84272e7801cb5e002727801cb1e0072b,
  0x7801ce9e007397801ce1e007377801cd9e0073530e8629e007347801ccde007327801cc5e007307801cd9e00735,
  0x7801cf9e0073d7809bc1e0073c70e81b5e0073b7801ce9e007397801ce1e007377819bc1e0073c71481b5e0073b,
  0x7801bd9e007425808115e007417801d01e0073f7801cf9e0073d7801bd9e007425818115e007417801d01e0073f,
  0x7801d1d00e5a17801d19e007457801d11e007437801d25e1c7487801d1d0165a17801d19e007457801d11e00743,
  0x7801d35e0074c7801d2de0074a7801d4060674f7801d3885a01e7801d35e0074c7801d2de0074a7801d25e1c748,
  0x7801d49e007517801d5de007567801d5442867d7801d51e007537801d49e007517801d4060274f7801d3884201e,
  0x78022c5e008b078022bde008ae78022c5e008b078022bde008ae7801d5de007567801d5442867d7801d51e00753,
  0x78122cde048b278122d5e048b478122cde048b278022d5e008b478022cde008b278022d5e008b478022cde008b2,
  0x581808de008bb78022e9e008b900e04ade008b878022dde008b600e04ade008b878022dde008b678122d5e048b4,
  0x78022f5e008bc580808de048bb78122e9e048b9581808de048bb78122e9e048b9580808de008bb78022e9e008b9,
  0x780230c45c8c27802305e008c0780230c45c8c27802305e008c078022fde008be78022f5e008bc78022fde008be,
  0x78122f5e048bc78122fde048be78122f5e048bc780231c6068c67802315e008c4780231c6028c67802315e008c4,
  0x781231c6028c67812315e048c4781230c4448c27812305e048c0781230c4448c27812305e048c078122fde048be,
  0x7802649e009917802641e0098f7802639e0098d7802641e0098f7802639e0098d781231c6068c67812315e048c4,
  0x7812651e049937812649e049917812651e049937812649e049917802651e009937802649e009917802651e00993,
  0x78005398008b9181808de0099778005398008b930e04b181a8b67802659e0099530e04b181a8b67802659e00995,
  0x780266de0099a7802665e00998180808de0499778105398048b9181808de0499778105398048b9180808de00997,
  0x7802685e009a0780267dc5c99e7802675e0099c780267dc5c99e7802675e0099c780266de0099a7802665e00998,
  0x781266de0499a7812665e04998781266de0499a7812665e04998780268c6069a27802685e009a0780268c6029a2,
  0x7812685e049a0781268c6029a27812685e049a0781267dc4499e7812675e0499c781267dc4499e7812675e0499c,
  0x78028c8e3c1db78028c5e005f778028d9e00a3578028d1e00a3378028c8e3c1db78028c5e005f7781268c6069a2,
  0x78028e1e00a3778028ec05a63f78028e9e00a3978017fc85c06078028e1e00a3778028d9e00a3578028d1e00a33,
  0x78028fd83484078028f9e00a3d780180884406178028f1e005fe78028ec04263f78028e9e00a3978017fc85c060,
  0x78628c8e341db78628d1e18a3378628c5e185f778028fd83484078028f9e00a3d780180884406178028f1e005fe,
  0x78628e9e18a3978628e1e18a3778628d9e18a3578628c8e341db78628d1e18a3378628c5e185f778628d9e18a35,
  0x78628f1e185fe78628ec04263f78617fc85806078628e9e18a3978628e1e18a3778628ec05a63f78617fc858060,
  0x78628fd83c840786180884006178628f9e18a3d78628f1e185fe78628fd83c840786180884006178628f9e18a3d,
  0x780039da0070e38300d5e0070d7801165a0070c0160029e0070f780039da0070e38300d5e0070d7801165a0070c,
  0x786039da1870e7861165a1870c0170029e1870f38900d5e1870d786039da1870e7861165a1870c0160029e0070f,
  0x780132d8007b80160021e00a40209003dc187b9203003dc007b9780132d8007b80170029e1870f38900d5e1870d,
  0x780291d00e0a87802919e00a457802911e00a437802909e00a410160021e00a40209003dc187b9203003dc007b9,
  0x7862911e18a437862919e18a457862909e18a41780291d0160a87802919e00a457802911e00a437802909e00a41,
  0x780292884ea4920128a5e00a48786291d0160a87862911e18a437862919e18a457862909e18a41786291d00e0a8,
  0x78029e1e00b0a780292c036029786292884ea497802928836a4920128a5e00a48780292c0360297862928836a49,
  0x7802c34042640784a8e5e00b0c7802c2dc482ea78029e1e00b0a7802c3405a640782a8e5e00b0c7802c2dc482ea,
  0x7802c45e00b107802c3de00b0e7801935e0064c7802c4de00b127802c45e00b107802c3de00b0e7801935e0064c,
  0x7802c55e00b147801945e006507802c60e1c9287802c5de00b167802c55e00b147801945e006507802c4de00b12,
  0x7800f60e040345800349e001d17800f64e040365801e4de007947800f60e040347802c60e1c9287802c5de00b16,
  0x20f00d083c03640e1e510381d140e0f610383d940e1e4d0380d25800349e001d17800f64e040365801e4de00794,
  0x40e1fe0e0403840e123de007f8700123cc0403720f00d083c03640e1e510381d140e0f610383d940e1e4d0380d2,
  0x40e1935038b1140e2c3d038b1320f00dc83c03840e1fe0e0403840e123de007f8700123cc0403720f00dc83c038,
  0x40e2c2d038b0d40e1931038b1040e2c39038b1240e1935038b1140e2c3d038b1340e1931038b1040e2c39038b12,
  0x40e2c29038b0c0170ba804264040e29e1e12a3940e2c2d038b0d40e2c29038b0c0170ba805a64040e29e1e0aa39,
  0x40e2c5182492840e1945038b1740e2c55038b1840e1941038b1640e2c5182492840e1945038b1740e2c55038b18,
  0x7802c71e00b1b7802c69e00b197802c81e00b1f7802c79e00b1d7802c71e00b1b7802c69e00b1940e1941038b16,
  0x7802979e00b2140e2c84e06b2260daa04e02b2240e297984ea817802979e00b217802c81e00b1f7802c79e00b1d,
  0x40e2c65038b1d40e2c6d038b1f40e2c69038b1e40e2c71038b2040e2c84e02b22613aa04e06b2240e2979836a81,
  0x78030f5e00c3c78030ec84207478030e9e00c3940e2c65038b1d40e2c6d038b1f40e2c69038b1e40e2c71038b20,
  0x78030ec85a07478030e9e00c39780311005a5c7780310de00c42780310405a5c57803101e00c3f78030f9c48242,
  0x7801761e005d778031100425c7780310de00c4278031040425c57803101e00c3f78030f9c4824278030f5e00c3c,
  0x7803141e00c4f7803139e00c4d7803131e00c4b7803129e00c497803121e00c477803119e00c457801769e065d9,
  0x7803139e00c4d7803131e00c4b7803129e00c497803121e00c477803119e00c457801769e025d97801761e005d7,
  0x780315c81c86b7803159e00c557803151e00c537803149e00c517819771e060753861651e185b47803141e00c4f,
  0x7803159e00c557803151e00c537803149e00c517809771e020753861651e185b47803168e1c94e7803165e00c58,
  0x7803181e04ab7780317de00c5e78031754545877803171e00c5b7803168e1c94e7803165e00c58780315c81c86b,
  0x780317de00c5e78031754545877803171e00c5b7800ab961e03f7800ac1e00319780318d45456e7803189e00c61,
  0x700319dc00c667003195c00c647800ab961a03f7800ac1e00319780318d45456e7803189e00c617803181e04ab7,
  0x7003195c00c6419100f482c03c19100ec64403a78031bde00c6e78031b5e00c6c78031ade00c6a78031a5e00c68,
  0x19100f482c03c19100ec64403a78031bde00c6e78031b5e00c6c78031ade00c6a78031a5e00c68700319dc00c66,
  0x191010464404078031d5e00c7478031cde00c7278031c5e00b707802a2de00b5f70031c1c00b5070029d1c00b47,
  0x78031d5e00c7478031cde00c7278031c5e00b707802a2de00b5f70031c1c00b5070029d1c00b47191010804a00a,
  0x790311de025d97903139e40c4a7903119e405d87903135e40c497903115e405d7191010803200a1910104644040,
  0x7903139e40c4a7903119e405d87903135e40c497903115e405d77903141e40c4c7903121e405da790313de40c4b,
  0x7903148e585947903161e40c557903145e585b47903141e40c4c7903121e405da790313de40c4b790311de065d9,
  0x7903161e40c557903145e585b47903169e40c577903151e025dc397253885c86b790314de020757903165e40c56,
  0x79030f1e40c397903169e40c577903151e065dc397253885c86b790314de060757903165e40c567903148e58594,
  0x7903111e40c4179030f9e40c3b016971c05a5c57090908842074790310de40c4079030f5e40c3a7903109e40c3f,
  0x79030f9e40c3b010971c0425c5709090885a074790310de40c4079030f5e40c3a7903109e40c3f79030f1e40c39,
  0x18100f1e40c6e79031a9c40c6618100ede40c6d79031a5c40c6518100e9e40c6c79031a1c40c647903111e40c41,
  0x79031a9c40c6618100ede40c6d79031a5c40c6518100e9e40c6c79031a1c40c6418100f5e40c6f79031adc40c67,
  0x1810105e40c737902a2dc40a741810101e40c727902d7dc40b4718100f5e40c6f79031adc40c6718100f1e40c6e,
  0x7902a2dc40a741810101e40c727902d7dc40b471810109e40c7579031c5c40c7000c8029e40c747902dc1c40b50,
  0x7900c65e40c617903179e40c5b1810109e40c7579031c5c40c700128029e40c747902dc1c40b501810105e40c73,
  0x7903179e40c5b7900ab9e40c637903181e40c5d58780fd42856e7912add4285877900ac1e40c62790317de40c5c,
  0x7900ab9e40c637903181e40c5d58680fd42856e7912add4285877900ac1e40c62790317de40c5c7900c65e40c61,
  0x780380de00e027803805e025907803801e0258f7803815e00e04780380de00e027803805e065907803801e0658f,
  0x7803821e00e07780381961ea78783165ce065967803829e00e097803821e00e07780381961aa787803815e00e04,
  0x780382de065947801669e005997803839e00e0d7803831e02595780382de02594783165ce025967803829e00e09,
  0x7803859e00e157803851e00e137803849e00e117803841e00e0f7801669e005997803839e00e0d7803831e06595,
  0x7803865c502f27803861e00e17381163de045b17803859e00e157803851e00e137803849e00e117803841e00e0f,
  0x7803871e00e1b78018bde0062e7803869e1e64d7803865c502f27803861e00e17381163de045b17803869e1a64d,
  0x7803881e00e1f780387861e5d87803875c382487803871e00e1b78018bde0062e780387861a5d87803875c38248,
  0x7800895e00e2400b08a5e00e237803889e00e217803881e00e1f7800895e00e2400b08a5e00e237803889e00e21,
  0x58600f9e00e2978038a1e00e277803899e00e2558600fde00e2a58600f9e00e2978038a1e00e277803899e00e25,
  0x78004d940853c78038b1e00e2b5860119e00e2e5860115e00e2d78004d940853c78038b1e00e2b58600fde00e2a,
  0x78038c1e00e2f78038d9e00e3578038d1e00e3378038c9e00e3178038c1e00e2f5860119e00e2e5860115e00e2d,
  0x78038f1842b9578038ed618b9478038e9e00e3978038e1e00e3778038d9e00e3578038d1e00e3378038c9e00e31,
  0x78038fde00612104163c4105b178038f9e00e3d78038f185ab9578038ed618b9478038e9e00e3978038e1e00e37,
  0x7803e1de00f86788a8dde00f857803905e00e4078038fde00612104163c4105b178038f9e00e3d7803905e00e40,
  0x78196c5e065b07803e2de00f8a7803e25e00f887803e1de00f8678aa8dde00f857803e2de00f8a7803e25e00f88,
  0x7803e45e00f907803e3de00f8e7803e35e00f8c78096c5e025b07803e45e00f907803e3de00f8e7803e35e00f8c,
  0x7803e55e00f947803e4de00f9278096d1e025b37803e5de00f967803e55e00f947803e4de00f9278196d1e065b3,
  0x7803e69e00f997803e61e0053249108a1e002247803e6de065337803e69e00f997803e61e005327803e5de00f96,
  0x6023895808e2740c00f903003f7803e7de00f9e7803e75e00f9c6023895808e2749108a1e002247803e6de02533,
  0x40c01150300467803e89e0053e7803e85e00fa060238ade0053c40c00f903003f7803e7de00f9e7803e75e00f9c,
  0x7803e9de00fa6786b855e00fa57803e91e00fa340c01150300467803e89e0053e7803e85e00fa060238ade0053c,
  0x7803eb1e00fab7803ea9e00fa950abe99e00fa87803e9de00fa6787b855e00fa57803e91e00fa3508be99e00fa8,
  0x7803ec1e00faf7803eb9e00fad4160bc5e1e64c7803eb1e00fab7803ea9e00fa97803eb9e00fad4160bc5e1a64c,
  0x7803ed1e00fb3408092461e5da7803ec9e00fb17803ec1e00faf7803ed1e00fb3408092461a5da7803ec9e00fb1,
  0x7803ee9e00fb97803ee1e00fb77803ed9e00fb57803ef1e00fbb7803ee9e00fb97803ee1e00fb77803ed9e00fb5,
  0x7803f01e00fbf7803ef9e00fbd7803f09e00fc17800a65e00f397803f01e00fbf7803ef9e00fbd7803ef1e00fbb,
  0x7803f11e00fc37803f21e00fc710b2e5442cb967803f19e00fc57803f11e00fc37803f09e00fc17800a65e00f39,
  0x78042c9e010b178042c0042a4f78042c9e010b178042c0042a4f7803f21e00fc710b2e5442cb967803f19e00fc5,
  0x78142d1e050b378142d9e050b578142d1e050b378042d9e010b578042d1e010b378042d9e010b578042d1e010b3,
  0x61400a1e010b87801475e007c37800305e008a978042dde009887800305e008a978042dde0098878142d9e050b5,
  0x78042e9e010b960e00a1e050b87811475e047c360e00a1e050b87811475e047c361400a1e010b87801475e007c3,
  0x78042fdc58a5d78042f9e010bd78042fdc58a5d78042f9e010bd78042f1e010bb78042e9e010b978042f1e010bb,
  0x78142e9e050b978142f1e050bb78142e9e050b97804309e00be27804305e010c07804309e00be27804305e010c0,
  0x7814309e04be27814305e050c078142fdc40a5d78142f9e050bd78142fdc40a5d78142f9e050bd78142f1e050bb,
  0x7804548e0253a780094de002577804555e01154780454ce065397804548e0653a7814309e04be27814305e050c0,
  0x58801116200437804569e011597804561e011577804559828a0e780094de002577804555e01154780454ce02539,
  0x7804579e0115d780457143053f780456d43054058801116200437804569e011597804561e011577804559828a0e,
  0x7804589e011617804581e0115f58801216200477804579e0115d780457143053f780456d4305405880121620047,
  0x585040161407804599e011657804591e011637804589e011617804581e0115f7804599e011657804591e01163,
  0x78045b1e0116b78045a9e0116978045a1e01167003850400e14078045b1e0116b78045a9e0116978045a1e01167,
  0x78045c1e0116f78045b9e0116d7800521e0014778045c9e0117178045c1e0116f78045b9e0116d7800521e00147,
  0x7892b7da2ca0f7802dd9e00b5378045d1e0117300b27fde00a827892b7da2ca0f7802dd9e00b5378045c9e01171,
  0x78045d9e011755860595e01178380858de011777803ffde00f7978045d9e0117578045d1e0117300b27fde00a82,
  0x58605c5e0117c58605bde0117b7882ad1a189ec78045e9e011795860595e01178381858de011777803ffde00f79,
  0x7804601e0117f78f35c1444f0578045f9e0117d58605c5e0117c58605bde0117b7882ad1a189ec78045e9e01179,
  0x7804619e011857804611e011837804609e011817804601e0117f78f35c1444f0578045f9e0117d7804609e01181,
  0x7804631e0118b7804629e011897804621e011877804619e011857804611e011837804629e011897804621e01187,
  0x7804641e0118f7804639e0118d5882e35620b8a7804631e0118b7804641e0118f7804639e0118d5882e35620b8a,
  0x4102839e0123c78048ede3804460d2b75e380437024559e0123d4102839e0123c78048ede3804460d2b75e38043,
  0x78048f9e002527803fede002567804905e012407803dede0123f78048f9e002527803fede002567024559e0123d,
  0x60c05f9e38047702456de012444061501e012437804909e3804860c05f9e380477804905e012407803dede0123f,
  0x40c010ce3cadd40648f0a44a0e40c011101923b40648f5221156702456de012444061501e012437804909e38048,
  0x40648fd018f7b406094901923e406490101924140c010ce3cadd40648f0a44a0e40c011101923b40648f5221156,
  0x40c0121019242406491122115b4060959018ffb40648fd018f7b406094901923e40649010192414060959018ffb,
  0x7804914e0654840c011d63817e406490de0054040c0121019242406491122115b40c011d63817e406490de00540,
  0x7804929e012497804920e02546780491de012467804914e025487804929e012497804920e06546780491de01246,
  0x38095190192484064919019247406492501924a381952101924538195190192484064919019247406492501924a,
  0x4064931e0124c780492d03054d78e153501924b78e153103054c4064931e0124c780492d03054d3809521019245,
  0x50b1671e0124d7804940e24d6e10b16e442cf06780493de0124e50b1671e0124d78e153501924b78e153103054c,
  0x4064934e1459c7853c19e145b9406493901924f60335b90192507804940e24d6e10b16e442cf06780493de0124e,
  0x4064951e01254406494de012537804949e012514064934e1459c7853c19e145b9406493901924f60335b9019250,
  0x7804a9085482a7804a8de012a240649450192524064951e01254406494de012537804949e012514064945019252,
  0x7804a8de012a27804abde012ae7804ab5e012ac7804aade012aa7804aa5e012a87804a9ce300447804a99e012a5,
  0x7804abde012ae7804ab5e012ac7804aade012aa7804aa5e012a87804a9ce300447804a99e012a57804a9085482a,
  0x7824aade092aa7824ab5e092ac7824aa5e092a87824a9ce180447824a9085c82a7824a99e092a57824a8de092a2,
  0x7824ab5e092ac7824aa5e092a87824a9ce180447824a9085c82a7824a99e092a57824a8de092a27824abde092ae,
  0x7804ad1e012b33882860e1800c7824ac9e44c1a7804ac9e2cc1a7804ac5e012b07824abde092ae7824aade092aa,
  0x3882860e1800c7824ac9e44c1a7804ac9e2cc1a7804ac5e012b07804adde488ad7824ad9e092b57804ad9e012b5,
  0x7864aa5e192a87864a9084c82a7864a8de192a27804adde488ad7824ad9e092b57804ad9e012b57804ad1e012b3,
  0x7864a9084c82a7864a8de192a27864abde192ae7864ab5e192ac7864a9ce380447864a99e192a57864aade192aa,
  0x7884a8de212a27864abde192ae7864ab5e192ac7864a9ce380447864a99e192a57864aade192aa7864aa5e192a8,
  0x7884abde212ae7884aade212aa7884a9ce000447884a9085882a7884ab5e212ac7884aa5e212a87884a99e212a5,
  0x7884aade212aa7884a9ce000447884a9085882a7884ab5e212ac7884aa5e212a87884a99e212a57884a8de212a2,
  0x3822860e0000c7884ac9e40c1a7864ad9e192b57864ad1e192b37864ac9e14c1a7864ac5e192b07884abde212ae,
  0x7884ac9e40c1a7864ad9e192b57864ad1e192b37864ac9e14c1a7864ac5e192b07864adde508ad7884ad9e212b5,
  0x78c4aade312aa78c4a9084882a78c4aa5e312a878c4a8de312a27864adde508ad7884ad9e212b53822860e0000c,
  0x78c4a9084882a78c4aa5e312a878c4a8de312a278c4abde312ae78c4a9ce2004478c4ab5e312ac78c4a99e312a5,
  0x78e4aa5e392a878e4a8de392a278c4abde312ae78c4a9ce2004478c4ab5e312ac78c4a99e312a578c4aade312aa,
  0x78e4a8de392a278e4abde392ae78e4a9ce0804478e4aade392aa78e4a9085082a78e4ab5e392ac78e4a99e392a5,
  0x78e4abde392ae78e4a9ce0804478e4aade392aa78e4a9085082a78e4ab5e392ac78e4a99e392a578e4aa5e392a8,
  0x3802860e0800c78e4ad9e392b578e4ac9e28c1a78c4ad9e312b578c4ac9e10c1a78c4ad1e312b378c4ac5e312b0,
  0x78e4ad9e392b578e4ac9e28c1a78c4ad9e312b578c4ac9e10c1a78c4ad1e312b378c4ac5e312b078c4adde588ad,
  0x9132d2012bc184001de012bb582037da092ba580037da012ba7804ae52012b878c4adde588ad3802860e0800c,
  0x184001de012bb582037da092ba580037da012ba7804ae52012b81840021e012be190003da092bd18a003da012bd,
  0x3132d2192bc586037da192ba7864ae52192b81840021e012be190003da092bd18a003da012bd009132d2012bc,
  0x586037da192ba7864ae52192b818a0021e192be191003da212bd18a001de192bb588037da212ba184003da192bd,
  0x78c4ae52312b818a0021e192be191003da212bd18a001de192bb588037da212ba184003da192bd003132d2192bc,
  0x1900021e312be190001de312bb18b003da392bd58e037da392ba185003da312bd58c037da312ba001132d2312bc,
  0x190001de312bb18b003da392bd58e037da392ba185003da312bd58c037da312ba001132d2312bc78c4ae52312b8,
  0x1804c08e053013804c05e013007804bfce300f139203c46000017804bf8e300f039203c00000001900021e312be,
  0x3804c05e013007804bfce300f139203c46000017804bf8e300f039203c00000001804c14e053043804c11e01303,
  0x7804c1ce0052a7804c18e00019780cc18e0201971403d4e180041804c14e053043804c11e013031804c08e05301,
  0x7804c18e00019781cc18e0601971403d4e180043804c35e0130c380cc2de0330a3804c2de0130a3804c25e01308,
  0x780cc19c380f53808064e1c0043804c35e0130c381cc2de0730a3804c2de0130a3804c25e013087804c1ce0052a,
  0x3818064e1c0043814c34e0330b7814c31e0330a3814c2ce053097814c29e053087814c1de0530638114a8e04019,
  0x3814c34e0730b7814c31e0730a3814c2ce053097814c29e053087814c1de0530638114a8e04019781cc19c380f5,
  0x952fa4618062780cb19e07310780cc41e030d37804b19e053107804c41e010d37904a7de0530f7804c3de0130e,
  0x780cb19e03310781cc41e030d37804b19e053107804c41e010d37904a7de0530f7804c3de0130e7804c4423cbe9,
  0x7804c6de0331a7804c65e013187804c5de013167804c55e013147804c4de013127804c4423cbe90952fa4618062,
  0x7804c65e013187804c5de013167804c55e013147804c4de013127804c7c606bfc7804c7885e02d7804c75e0331c,
  0x7814c61e053167814c55e053137814c51e053127804c7c602bfc7804c7884602d7804c75e0731c7804c6de0731a,
  0x7814c55e053137814c51e053127814c7de0531e181aff085e02d7814c75e0531b780cc71e0331a7814c65e05317,
  0x780cc4de033127814c7de0531e180aff084602d7814c75e0531b781cc71e0731a7814c65e053177814c61e05316,
  0x780cc7c604bfc780cc65e03318780cc7885c02d780cc5de03316780cc75e0131c780cc55e03314780cc6de0131a,
  0x781cc65e07318781cc7885c02d781cc5de07316781cc75e0131c781cc55e07314781cc6de0131a781cc4de07312,
  0x7804ca000c00c780cc8de033227804c9de013267804c95e013247804c8de013227804c85e01320781cc7c604bfc,
  0x781cc8de073227804c9de013267804c95e013247804c8de013227804c85e013207804ca4014a14780cc9de03326,
  0x7804cc1e0132f7804cb9e0332b7804cb5e0132c7804cade0132a7804ca4014a14781cc9de073267804ca000c00c,
  0x7804cb9e0732b7804cb5e0132c7804cade0132a7804cc9e01331780ccc1e0332d780ccc52282a2780ccbde0332c,
  0x780cc6de033137814c69e033127804cc9e01331781ccc1e0732d781ccc52282a2781ccbde0732c7804cc1e0132f,
  0x7814c69e07312780cc7de033191802ff1e03318780cc79e0331721100b5e03316780cc75e033157814c71e03314,
  0x781cc7de073191802ff1e07318781cc79e0731721100b5e07316781cc75e073157814c71e07314781cc6de07313,
  0x32851e033267814ca1e033230050031e033227814c9de053257814c99e053247814c8de053217814c89e05320,
  0x7814ca1e073230050031e073227814c9de053257814c99e053247814c8de053217814c89e053207814ca5e03327,
  0x4880a89e0332c7814cc1e0532e7814cbde0332b7814cb5e0532b7814cb1e0532a7814ca5e073270032851e07326,
  0x7814cc1e0532e7814cbde0732b7814cb5e0532b7814cb1e0532a7814cc9e033307814cc5e0332d780ccc5e0332f,
  0x217810de040b078002c9e000b1217810de000b07814cc9e073307814cc5e0732d781ccc5e0732f4880a89e0732c,
  0x70402d5a080b478402ccc3c00b78002e5e000b878002dde000b670202d44080b478202cc23c00b78102c9e040b1,
  0x71202edc480ba78102c9e040b1216810de040b078002c9e000b1216810de000b078102e5e040b878102dde040b6,
  0x7810301e040bf78102f9e040bd18980a1e000bc70c02edc300ba7800301e000bf78002f9e000bd18980a1e040bc,
  0x78002f9e000bd18380a1e040bc71202edc480ba78002e5e000b878002dde000b670202d44080b478202cc23c00b,
  0x70402d5a080b478402ccc3c00b38f00306000c438202584000c3786030805a0c10168289e0a0297800301e000bf,
  0x168289e0a0297810301e040bf78102f9e040bd18380a1e000bc70c02edc300ba78102e5e040b878102dde040b6,
  0x7801105e0044078010fc80c43e10890f50220ed78010f0a0c43b38f00306000c438202584000c3786030805a0c1,
  0x7801131e0044b58e0cf9e0044a189809c6260257801125e00448780111de004463869114e1a444780110de00442,
  0x7801161e0045701780d4e2600a7801159e004557801151e004537801149e004517801141e0044f58e1139c0044d,
  0x78010f0a0c43b30503ade004614058f55e00460380917de0045e7801175e0045c700116dc0045a013916404e0e7,
  0x7801125e00448780111de004463809114e02444780110de004427801105e0044078010fc80c43e10290f500a0ed,
  0x78011bde0046e78011b5e0046c18191ade0046a38991a4e26468780119de004667801195e00464780118de00462,
  0x78011ece4e44078011e840c0ea01791e405e47878011dde0047678011d5e0047478011cde0047278011c5e00470,
  0x7801141e0044f58e1139c0044d7801131e0044b58e0cf9e0044a183809c60e02578011f9e0047d78011f061445f,
  0x38391a4e0e468780119de004667801195e00464780118de004627801159e004557801151e004537801149e00451,
  0x7801211e004837801209e004817809201e0247f78011c5e0047078011bde0046e78011b5e0046c18791ade0046a,
  0x7801161e0045701680d4e0e00a1888024e0a026780122de0048a0168291e204897001221c004877801219e00485,
  0x78011cde0047230503ade0046140b8f55e00460386917de0045e7801175e0045c700116dc0045a01591640560e7,
  0x78011f9e0047d78011f061445f78011ece5644078011e840c0ea01691e405a47878011dde0047678011d5e00474,
  0x780122de0048a0178291e204897001221c004877801219e004857801211e004837801209e004817869201e1a47f,
  0x7801d89e007617801d81e0075f7801d79e0075d7801d71e0075b7801d6885e0477801d64e267581828024e22026,
  0x3809db1e0076b7801da9e0076978003b5e007681879d9dc1a43f00d0034e260ea7801d99e007657801d91e00763,
  0x7801dd9e000d51839da1e0077579391e983477401790f88347737801dc9e007717801dc1e0076f3809db9e0076d,
  0x7801d71e0075b7801d6885a0477801d64e0e7587801df9e0077d7801df1e0077b7801de805e7797801de005e777,
  0x7801e016004b77801dfd6004b67801d99e007657801d91e007637801d89e007617801d81e0075f7801d79e0075d,
  0x3838f6060a0347801e21e007877801e19e007857801e11e007837801e09e007810168029e020e738380d5e02459,
  0x7809e49e007917809e41e0078f7801e39e0078d7801e31e0078b30e07b4c381ec5801e29e007893838f6460a036,
  0x7801dc1e0076f3869db9e0076d3869db1e0076b7801da9e0076978003b5e007681819d9dc0243f00d0034e0e0ea,
  0x7801e11e007837801e09e007810178029e1a0e738980d5e1a4597801e016004b77801dfd6004b67801dc9e00771,
  0x78010f5e007952178094e3044b217809ce3044c0169e5005a793016874405a0d27801e21e007877801e19e00785,
  0x7801dd9e000d51899da1e0077579591e983477401690f883477360d1e61e020d420d1e5d0164617801e5985a709,
  0x5801e29e007893898f646220363898f606220347801df9e0077d7801df1e0077b7801de805a7797801de005a777,
  0x179e5005e793017874405e0d27869e49e007917869e41e0078f7801e39e0078d7801e31e0078b30e07b4c381ec,
  0x616a325e008c860d1e61e1a0d420d1e5d02e4617801e5985e70978010f5e007952168094e3044b216809ce3044c,
  0x7802341e008cf7802339e008cd7801305e0051e780233085e028781232de048ca616a325e048c8780232de008ca,
  0x617a325e048c8780232de008ca617a325e008c87812341e048cf7812339e048cd7811305e0451e781233085e028,
  0x23500008d37812349e048d17802361e008d77802359e008d57802351e008d37802349e008d1781232de048ca,
  0x7802349e008d17802341e008cf7802339e008cd7801305e0051e780233085a0287812361e048d77812359e048d5,
  0x38380e5e008dc780201de008db7802369e008d960022b18008ad7802361e008d77802359e008d57802351e008d3,
  0x7812359e048d500023500008d37812349e048d17812341e048cf7812339e048cd7811305e0451e781233085a028,
  0x780269de009a6616a695e009a438380e5e008dc780201de008db7802369e008d960022b18008ad7812361e048d7,
  0x78126a185e02878026b1e009ab78026a9e009a960013046000bc78026a185e028781269de049a6616a695e049a4,
  0x781269de049a6617a695e049a4780269de009a6617a695e009a478126b1e049ab78126a9e049a960113046040bc,
  0x78126c9e049b108026c1e049af78126b9e049ad78026d1e009b378026c9e009b178026c1e009af78026b9e009ad,
  0x78026c1e009af78026b9e009ad78026b1e009ab78026a9e009a960013046000bc78026a185a02878126d1e049b3,
  0x78126a185a02818380e5e009b878c02698008db78026dde009b678026d404298c78026d1e009b378026c9e009b1,
  0x78126d1e049b378126c9e049b108026c1e049af78126b9e049ad78126b1e049ab78126a9e049a960113046040bc,
  0x686293400c05e680293402405e780293024000818380e5e009b878c02698008db78026dde009b678026d404298c,
  0x58180b5e00a5520e0aade00a544012921e00a537862949e18a517802949e00a517802941e00a4f6002938000a2d,
  0x7802989e029fe7802985e00a60780297dc28a5e181a975e00a5c181a96de00a5a383a965e00a58780295de00a56,
  0x303017de00a6a40829a5a00a683830174624064782299c4240657802999e00a652169c85e024167802991e00a63,
  0x7862949e18a517802949e00a517802941e00a4f6002938000a2d686293400c05e680293402405e7802930240008,
  0x786297dc10a5e181a96de18a5a383a965e18a5858180b5e18a55786295de18a5620c0aade18a544012921e00a53,
  0x788299c40c0657862999e18a657862991e18a632169c85e024167862989e029fe7862985e18a60181a975e18a5c,
  0x389a965e00a58780295de00a5658780b5e00a5520e0aade00a54309017de18a6a389017460c06440229a5a18a68,
  0x58780b5e18a55786295de18a5620c0aade18a547802985e00a60780297dc28a5e187a975e00a5c187a96de00a5a,
  0x7802809e00a0078029b1e00a6b7862985e18a60187a975e18a5c786297dc10a5e187a96de18a5a389a965e18a58,
  0x7802989e1a9fe017a9c1e18a6f7862809e18a00017a9b9e18a6d78629b1e18a6b017a9c1e00a6f017a9b9e00a6d,
  0x303017de00a6a40829a5a00a683830174624064782299c4240657802999e00a652179c85e1a4167802991e00a63,
  0x389017460c06440229a5a18a68788299c40c0657862999e18a657862991e18a632179c85e1a4167862989e1a9fe,
  0x16a9b9e18a6d78629b1e18a6b016a9c1e00a6f016a9b9e00a6d7802809e00a0078029b1e00a6b309017de18a6a,
  0x7802ca1e00b277802c99e00b257802c90e0eadc2080aa983c6167802c8ce0eade016a9c1e18a6f7862809e18a00,
  0x3010194a30a6800229a8008a683810190e30a6a20f019083c0657802cb9e00b2d7802cb1e00b2b181aca8606b29,
  0x78228b4e0405e5802cd1e00b3338f017842800840e2cbd038b3240e2cc5e00b3240e2cc1e00b317802cc1e00b2f,
  0x2080aa983c6167802c8ce26ade7809c91e00b3b0059051e00b3a780a841e00b397802ce1e00b375002cd9c00b35,
  0x1860aa9038b267802cb9e00b2d7802cb1e00b2b187aca861eb297802ca1e00b277802c99e00b257802c90e26adc,
  0x40e2c9d038b2b187aca5038b2d40e2ca1038b2c187aca9038b2e389ab78e26adc3811859038b2540e2c8d038b24,
  0x40e2cf805eadf40e2cf5038b4140e2cfc05eadd017ab7405eadf7802d05e00b407802cfde00b3e7802cf5e00b3c,
  0x40e2cc1e00b317802cc1e00b2f3010194a30a6800229a8008a683810190e30a6a20f019083c06540e2cf1038b40,
  0x181aca9038b2e383ab78e0eadc3811859038b2540e2c8d038b241860aa9038b2640e2cbd038b3240e2cc5e00b32,
  0x40e2cdd038b3a40e2ce5038b3b40e2ce0016414780a841e0272440e2c9d038b2b181aca5038b2d40e2ca1038b2c,
  0x78228b4e0405e5802cd1e00b3338f017842800818a002083c05e40e2ccd038b352010179008a2d40e2cd1038b36,
  0x7802cfde00b3e7802cf5e00b3c7869c91e00b3b00b9051e00b3a786a841e00b397802ce1e00b375002cd9c00b35,
  0x786a841e1a72440e2cf1038b4040e2cf805aadf40e2cf5038b4140e2cfc05aadd016ab7405aadf7802d05e00b40,
  0x18a002083c05e40e2ccd038b352010179008a2d40e2cd1038b3640e2cdd038b3a40e2ce5038b3b40e2ce002e414,
  0x78031f1c020ff78031ede00c7a78031e5e0217f7090961c2425979117a160201e78031e1e00c7778031d9e029ed,
  0x3040105e00c821801ff9600c811808024e1a697580838dc44ab01840171e00c8018030b1600c7f78031f9e00c7d,
  0x7803229e00c897803221e00c877803219e00c8520f010003c01308f019ce440661040051e00c84180135d600c83,
  0x7103231e40c8a7903218210067710322de40c897903214e040667001eedc004967003231c00c8b7801ff5e004d6,
  0x7803239e00c8d191019863c06710f004cc3c0407101eede407fd79032208100407101259e404d6790321c010013,
  0x383aac5e00c977803259e00c957003251c00c937003249c00c916003225800c8a60013598007fd7803241e00c8f,
  0x78031d9e1a9ed2169505e00ca0780327de00c9e00585c1e00c9d7803271e00c9b383aac9e00c9a7803265e00c98,
  0x78031f9e00c7d78031f1c1a0ff78031ede00c7a78031e5e1a17f7090961c2425979117a161a01e78031e1e00c77,
  0x180135d600c833040105e00c821801ff9600c811868024e02697586838dc44ab01840171e00c8018030b1600c7f,
  0x7903281e40c9d7903269e40c97790327de40c9c7903265e40c967903279e40c9b7903261e40c951040051e00c84,
  0x790323c61006771032498404d6790323841001371032458407fd7903234c10040217950402e170389aac8e26ab1,
  0x78032a1e00ca77803299e00ca57803291e00ca37803289e00ca17103251840c897903240604066710324d840c8a,
  0x7903299e40ca201685f9e40ca97903295e40ca1017aacc05eab439583f805e17e78032b1e00cab78032a9e00ca9,
  0x20f010003c01308f019ce44066016aacde40cac79032a1e40ca4016aad1e40cab790329de40ca339383f9e40caa,
  0x7903214e040667001eedc004967003231c00c8b7801ff5e004d67803229e00c897803221e00c877803219e00c85,
  0x7101eede407fd79032208100407101259e404d6790321c0100137103231e40c8a7903218210067710322de40c89,
  0x383aac8e0eab17903281e40c9d7903269e40c97790327de40c9c7903265e40c967903279e40c9b7903261e40c95,
  0x710324d840c8a790323c61006771032498404d6790323841001371032458407fd7903234c100402169504016170,
  0x7120965e40c7779031f1e40c7978117a1e40c7670083fde0217f5808079e029ed7103251840c897903240604066,
  0x190135c6407fe580838c640c2c590320d640c817012ac1640c7f79031f9e40c7b7120961e40c7879031f5e40c7a,
  0x7803239e00c8d191019863c06710f004cc3c04010f0050c3c041180802463c05c7903211e40c823869a5de40c80,
  0x389aac5e00c977803259e00c957003251c00c937003249c00c916003225800c8a60013598007fd7803241e00c8f,
  0x7803289e00ca12179505e00ca0780327de00c9e00b85c1e00c9d7803271e00c9b389aac9e00c9a7803265e00c98,
  0x16aacc05aab439383f805a17e78032b1e00cab78032a9e00ca978032a1e00ca77803299e00ca57803291e00ca3,
  0x79032a1e40ca4017aad1e40cab790329de40ca339583f9e40caa7903299e40ca201785f9e40ca97903295e40ca1,
  0x79031f5e40c7a7120965e40c7779031f1e40c7978117a1e40c7670683fde1a17f5868079e1a9ed017aacde40cac,
  0x3809a5de40c80190135c6407fe586838c640c2c590320d640c817012ac1640c7f79031f9e40c7b7120961e40c78,
  0x78032dde00ce15021698008596780390de18069780390800806810f0050c3c041186802463c05c7903211e40c82,
  0x7803935e00e4c30e0941e00e4b3860afde00e4a7803925e00e484041519e00140780391de00e467803915e00e44,
  0x780395de00e567803955e00e54780394de00e527803945e00e50616ae29e00e4f18196e5e00e4e3120495c48182,
  0x78039080080687803975e00cdd7803971e00cdf780396d408068780396861806958114ede001647803965e00e58,
  0x7803925e00e484041519e00140780391de00e467803915e00e4478032dde00ce15021698008596780390de18069,
  0x780399de00e667803995e00e64780398de00e627880ef5e00e617880e19e00e60780397de00e5e71304b8c4c16c,
  0x4023381e00e704023379e00e6f78039b9e00e6d78039b1e00e6b78039a9e0222901694cc21607b78039a5e00e68,
  0x18796e5e00e4e3120495c481827803935e00e4c30e0941e00e4b3860afde00e4a3870185e00e723870181e00e71,
  0x7880ef5e00e617880e19e00e60780397de00e5e71304b8c4c16c780394de00e527803945e00e50617ae29e00e4f,
  0x388089de00e7778039d9e00e7578039d1e00e7378039a5e00e68780399de00e667803995e00e64780398de00e62,
  0x780395de00e567803955e00e5478039f5e00e7c78039ede00e7a78039e5e00e78392049de4818379301e8e4c16e,
  0x1794cc22e07b7803975e00cdd7803971e00cdf780396d408068780396861806958114ede001647803965e00e58,
  0x3870185e00e723870181e00e714023381e00e704023379e00e6f78039b9e00e6d78039b1e00e6b78039a9e1a229,
  0x78039ede00e7a78039e5e00e78392049de4818379301e8e4c16e388089de00e7778039d9e00e7578039d1e00e73,
  0x79287f185ab8c7803f41e00fcf7803f39e00fcd7803f31e00fcb20c0b000202517803f29e00fc978039f5e00e7c,
  0x7803f5de00fd67801699808cb70023374008cdf7868819e00fd528001a18300697803f51e00fd37803f49e00fd1,
  0x6023971808e5d0023385e005967803f7de00fde00c01a5e000687803f75e00fdc7803f6de00fda7803f65e00fd8,
  0x7803f31e00fcb20c0b000202517803f29e00fc97803f9de00fe67803f95e00fe47803f8de00fe27803f85e00fe0,
  0x7803fade00fea7803fa5e00fe87803f51e00fd37803f49e00fd179487f185eb8c7803f41e00fcf7803f39e00fcd,
  0x7803fd9e00ff57803fd1e00ff37803fc9e00ff17803fc1e00fef7803fb9e00fed7898e15e263bc780b889e00fec,
  0x7804009e010017804000016fff7803ff9e00ffd7803ff0a36ffb417889905e6b67803fe9e00ff97803fe1e00ff7,
  0x7803f6de00fda7803f65e00fd87803f5de00fd67801699808cb70023374008cdf7808819e00fd528001a1830069,
  0x7803fc1e00fef7803fb9e00fed7838e15e0e3bc786b889e00fec7803fade00fea7803fa5e00fe87803f75e00fdc,
  0x60239bd808e707804021e010077804019e010057804011e010033808e1ce022287803fd1e00ff37803fc9e00ff1,
  0x6023971808e5d0023385e005967803f7de00fde00c01a5e0006820d01808340617804029e010094169659008ce2,
  0x7803fe9e00ff97803fe1e00ff77803fd9e00ff57803f9de00fe67803f95e00fe47803f8de00fe27803f85e00fe0,
  0x7804011e010033868e1ce1a2287804009e01001780400002efff7803ff9e00ffd7803ff0a3effb416889905a6b6,
  0x5812ed1e010c320d01808340617804029e010094179659008ce260239bd808e707804021e010077804019e01005,
  0x7804329e010c97804321e010c77802d55e00aa47804318a380627814315e050c45802ed1e050c37804315e010c4,
  0x5802ed1e050c37804315e010c45812ed1e010c37814329e050c97814321e050c77812d55e04aa47814318a50062,
  0x7814339e050cd7814331e050cb7804349e010d17804341e010cf7804339e010cd7804331e010cb7814315e050c4,
  0x7804331e010cb7804329e010c97804321e010c77802d55e00aa47804318a380627814349e050d17814341e050cf,
  0x780018de010d87802a8de010d77804359e010d578043500430d37804349e010d17804341e010cf7804339e010cd,
  0x7814341e050cf7814339e050cd7814331e050cb7814329e050c97814321e050c77812d55e04aa47814318a50062,
  0x780464901a0b278046456181f4780018de010d87802a8de010d77804359e010d578043500430d37814349e050d1,
  0x780466de0119a7804665e011981882e1461eb87780465de011967804655e01194780464de0052058682c161e0b7,
  0x780469de011a67804695e011a4780468de011a27804685e011a07800835e0020c780467de0119e7804675e0119c,
  0x7801485e011af78046b984e1f37802034a4a0be3800838e0020f78046b5e011ac78046ade011aa78046a5e011a8,
  0x780465de011967804655e01194780464de0052058082c16060b778046490020b278046456181f478046c5e011b0,
  0x78046d1e011b350082c5e00cc550c16f1e011b27803409e00d0031200b0c4c0437804665e011981882e14606b87,
  0x7803a85e0103278046f1e011bb78033f88120b9293010ca4802c78046e9e011b978046e1e011b778046d9e011b5,
  0x780467de0119e7804675e0119c780466de0119a30482e1e0080c5858749e011bf7801309e0052278046f9e011bd,
  0x7803409e00d0031200b0c4c043780469de011a67804695e011a4780468de011a27804685e011a07800835e0020c,
  0x7804705e011c078046e9e011b978046e1e011b778046d9e011b578046d1e011b350682c5e00cc550c16f1e011b2,
  0x7804725e011c8780471de011c67804715e011c4780079de001e639200b4e4c04439282f5030cff780470de011c2,
  0x7801485e011af78046b98561f37802034a520be3800838e0020f78046b5e011ac78046ade011aa78046a5e011a8,
  0x7801309e0052278046f9e011bd7803a85e0103278046f1e011bb78033f882a0b9293010ca4802c78046c5e011b0,
  0x780079de001e639200b4e4c04439482f5030cff780470de011c27804705e011c030a82e1e0080c58b8749e011bf,
  0x40c16d90192554064959e0125640c16dde385b77804955e385b67804725e011c8780471de011c67804715e011c4,
  0x833f945004358682c5e0125b58782e545402c406495d0192584064969e0125a4064965e012597804961e01257,
  0x59500b5020d03780498d2211c17804989e012617804981e0125f6851541e0125e40b8611e0125d4883315e0125c,
  0x7804955e385b678049a5e01268780499d03059f7804998e385b57804994e3a5a15940111020d0178049912211c0,
  0x406495d0192584064969e0125a4064965e012597804961e0125740c16d90192554064959e0125640c16dde385b7,
  0x406497d019260406497802c550406498501926221300b161e0b9212010ce08cfe406496d61a0b14064971c08cc5,
  0xc16d501926640649a101926970247050192637024701019264782340ca4c02d7823404a48044406497502e184,
  0x4058611e0125d4883315e0125c00833f945004358082c5e0125b58182e545402c38e968501926578e167d019267,
  0x21300b16060b9212010ce08cfe406496d6020b14064971c08cc57804989e012617804981e0125f6851541e0125e,
  0x39300b0e08d0278049adc08ea178049a9c090324064975016184406497d019260406497802c5504064985019262,
  0x59500b5020d03780498d2211c148840c901926a008340925402c4883a8501926b0083401250043392010ce08d00,
  0x7823404a4804478049a5e01268780499d03059f7804998e385b57804994e325a15940111020d0178049912211c0,
  0x38c968501926578e167d01926700c16d501926640649a101926970247050192637024701019264782340ca4c02d,
  0x8340925402c4883a8501926b0083401250043392010ce08d0039300b0e08d0278049adc08ea178049a9c09032,
  0x7864b11e192c37864b09e192c17804b11e012c37804b09e012c17802465e010af7804b01e012bf48840c901926a,
  0x6864b28a0c0c62810314e3c0d66804b28a240c638127906400017804b244400037804b21e012c7616cb19e012c5,
  0x7824b11e092c37822465e090af7824b09e092c17824b01e092bf201031de012cd6004b316012cb2870314e340d6,
  0x38327906280016824b28a3c0c67824b244280037824b21e092c778c4b11e312c3616cb19e092c578c4b09e312c1,
  0x78934b5e012d07804b3de012ce203031de092cd28d0314e1c0d66024b316092cb68c4b28a040c62830314e240d6,
  0x7824b3de092ce7804b69e012d97804b61e012d77804b59e012d57804b51e012d3616aed5e012d2616aee5e012d1,
  0x7824b69e092d97824b59e092d57824b61e092d77824b51e092d3616aed5e092d278f34b5e092d0616aee5e092d1,
  0x616cb19e012c57864b11e192c37864b09e192c17804b11e012c37804b09e012c17802465e010af7804b01e012bf,
  0x2870314e340d66864b28a0c0c62810314e3c0d66804b28a240c638127906400017804b244400037804b21e012c7,
  0x7882465e210af616cb19e212c578e4b09e392c17884b09e212c17884b01e212bf201031de012cd6004b316012cb,
  0x6084b316212cb68e4b28a1c0c66884b28a340c67884b244100037884b21e212c778e4b11e392c37884b11e212c3,
  0x7864b51e192d378334b5e192d07864b3de192ce209031de212cd28f0314e040d62890314e0c0d63892790610001,
  0x616aee5e212d17884b3de212ce7864b69e192d97864b61e192d7616aed5e192d2616aee5e192d17864b59e192d5,
  0x7824b01e092bf7884b69e212d97884b59e212d5616aed5e212d278d34b5e212d07884b61e212d77884b51e212d3,
  0x7824b21e092c778c4b11e312c3616cb19e092c578c4b09e312c17824b11e092c37822465e090af7824b09e092c1,
  0x28d0314e1c0d66024b316092cb68c4b28a040c62830314e240d638327906280016824b28a3c0c67824b24428003,
  0x7884b11e212c37882465e210af616cb19e212c578e4b09e392c17884b09e212c17884b01e212bf203031de092cd,
  0x38927906100016084b316212cb68e4b28a1c0c66884b28a340c67884b244100037884b21e212c778e4b11e392c3,
  0x78c4b59e312d578134b5e312d078c4b51e312d378c4b3de312ce209031de212cd28f0314e040d62890314e0c0d6,
  0x616aee5e392d178e4b51e392d378e4b3de392ce78c4b69e312d9616aed5e312d278c4b61e312d7616aee5e312d1,
  0x78934b5e012d07804b3de012ce78e4b69e392d9616aed5e392d278e4b59e392d578734b5e392d078e4b61e392d7,
  0x7824b3de092ce7804b69e012d97804b61e012d77804b59e012d57804b51e012d3617aed5e012d2617aee5e012d1,
  0x7824b69e092d97824b59e092d57824b61e092d77824b51e092d3617aed5e092d278f34b5e092d0617aee5e092d1,
  0x7864b61e192d7617aed5e192d2617aee5e192d17864b59e192d57864b51e192d378334b5e192d07864b3de192ce,
  0x617aed5e212d278d34b5e212d07884b61e212d77884b51e212d3617aee5e212d17884b3de212ce7864b69e192d9,
  0x617aee5e312d178c4b59e312d578134b5e312d078c4b51e312d378c4b3de312ce7884b69e212d97884b59e212d5,
  0x78e4b61e392d7617aee5e392d178e4b51e392d378e4b3de392ce78c4b69e312d9617aed5e312d278c4b61e312d7,
  0x7804ce1e013377804cd9e013357804cd1e0133378e4b69e392d9617aed5e392d278e4b59e392d578734b5e392d0,
  0x7814cd9e053347814cd5e053337804d09e013417804d01e0133f7804cf9e0133d7804cf1e0133b7804ce9e01339,
  0x7804d11e013437814d09e053407814d05e0533f7814cf9e0533c7814cf5e0533b7814ce9e053387814ce5e05337,
  0x7804d3de0134e7804d35e0134c7804d2de0134a7804d25e013487804d1de02d3f7804d19e01345617b070058a13,
  0x7804d6de0135a7804d65e013587804d5de013567804d548469157804d51e013537804d4985ebd67804d45e01350,
  0x7814d2de053497814d29e053487814d1de05346780b4fde05345617b071e05344010284de053437804d75e0135c,
  0x7814d61e053567814d55e05354211a455e053537814d49e05351617af59e053507814d3de0534d7814d39e0534c,
  0x7804ce9e013397804ce1e013377804cd9e013357804cd1e013337814d75e0535b7814d71e0535a7814d65e05357,
  0x7814ce5e053377814cd9e053347814cd5e053337804d09e013417804d01e0133f7804cf9e0133d7804cf1e0133b,
  0x7804d7ce0048c5804d786000cb7814d09e053407814d05e0533f7814cf9e0533c7814cf5e0533b7814ce9e05338,
  0x7804d95e01364016804005a00e3801331e004ca1811324e044c63804d8de013627804d84e0259b5804d806000cc,
  0x7804dcde013727804dc5e013707804dbde0136e7804db5e0136c7804dade0136a7804da5e013687804d9de01366,
  0x168039e044ca1801324e053633801319e053627814d85605360380966c6040cc7814d7d60535e38112306040cb,
  0x7814dbde0536d7814db9e0536c7814dade053697814da9e053687814d9de053657814d99e053640168040e044cc,
  0x7804d25e013487804d1de1ad3f7804d19e01345616b070058a137804d11e013437814dcde053717814dc9e05370,
  0x7804d548429157804d51e013537804d4985abd67804d45e013507804d3de0134e7804d35e0134c7804d2de0134a,
  0x5804d806000cc7804d7ce0048c5804d786000cb7804d75e0135c7804d6de0135a7804d65e013587804d5de01356,
  0x7804d9de013667804d95e01364017804005e00e3801331e004ca1811324e044c63804d8de013627804d84e1a59b,
  0x58012386004907804dcde013727804dc5e013707804dbde0136e7804db5e0136c7804dade0136a7804da5e01368,
  0x1800018e480dd38c0375e01379180001ce480de38c0379e013787804ddd6053765804dd86013757804dd160448e,
  0x7804e05e013800102865e0537f7804dfde0137e7804df5e0537c7804df1e0d2b37802631e0537b7804dede0137a,
  0x7814d2de053497814d29e053487814d1de05346786b4fde05345616b071e05344010284de053437804e09e05381,
  0x7814d61e053567814d55e05354210a455e053537814d49e05351616af59e053507814d3de0534d7814d39e0534c,
  0x7814d85605360386966c6040cc7814d7d60535e38112306040cb7814d75e0535b7814d71e0535a7814d65e05357,
  0x7814da9e053687814d9de053657814d99e053640178040e044cc0178039e044ca1801324e053633801319e05362,
  0x7804dd160448e58012386004907814dcde053717814dc9e053707814dbde0536d7814db9e0536c7814dade05369,
  0x7804dede0137a1800018e480dd38c0375e01379180001ce480de38c0379e013787804ddd6053765804dd8601375,
  0x7804e09e053817804e05e013800102865e0537f7804dfde0137e7804df5e0537c7804df1e0d2b37802631e0537b,
  0x14a680000d72864fdda193f6005035c0080022804fdda013f600b035c0200023804fd5e013f41960008000000,
  0x7864ffde1b3fe7864ff9e193fd7804ffde033fe7804ff9e013fd7804ff1e033fb7804fede013fa2004fe58013f8,
  0x780501de014066162fa9858bec7805015e01404780d015e03404780500de014026164c45e034017805005e01400,
  0x780d04de034127805045e01410780d03de0340e7805035e0140c780502de0140a780d025e034087805025e01408,
  0x7805049e0140e780d045e0340d780d041e0340c780506de0141a7805065e01418780505de014167805055e01414,
  0x3800359e292cd0172a98424aa7780d06de03417780d069e03416780d065e03415780d061e03414780504de0140f,
  0x1960008000000102000ca4c0c6780507801541d28603196292cb6805074a0141c1820004e140d63892a94624aa6,
  0x2004fe58013f80014a680000d72864fdda193f6005035c0080022804fdda013f600b035c0200023804fd5e013f4,
  0x7805005e014007864ffde033fe7864ff9e193fd7804ffde1b3fe7804ff9e013fd7804ff1e033fb7804fede013fa,
  0x6172fa985cbec7865015e194047865025e19408786501de19406780d015e03404786500de194026164c45e03401,
  0x7865045e19410786505de194167865055e19414780d03de0340e7865035e1940c786502de1940a780d025e03408,
  0x780d065e03415780d061e03414780d045e0340d780d041e0340c786506de1941a7865065e19418780d04de03412,
  0x6865074a1941c3860359e112cd0162a9840caa7780d06de03417780d069e03416786504de1940f7865049e1940e,
  0x786d015e1b404780500de01402108000ca540c6786507802d41d1880004e2c0d63832a9460caa628003196112cb,
  0x7805035e0140c780502de0140a786d025e1b4087805025e01408780501de014066162fa9858bec7805015e01404,
  0x780506de0141a7805065e01418780505de014167805055e01414786d04de1b4127805045e01410786d03de1b40e,
  0x786d025e1b4086172fa985cbec7865015e194047865025e19408786501de19406786d015e1b404786500de19402,
  0x786d04de1b4127865045e19410786505de194167865055e19414786d03de1b40e7865035e1940c786502de1940a,
  0x780d08de034217805091e0142338034b1e014207805089e01421780d081e0141f786506de1941a7865065e19418,
  0x7865099e19425780d08de034217865089e19421780d081e1941f780509de03426780d091e034227805099e01425,
  0x7805049e0140e786d045e1b40d786d041e1b40c786509de03426780d091e034227865091e1942338634b1e19420,
  0x3800359e292cd0172a98424aa7786d06de1b417786d069e1b416786d065e1b415786d061e1b414780504de0140f,
  0x786d041e1b40c102000ca4c0c6780507801541d28603196292cb6805074a0141c1820004e140d63892a94624aa6,
  0x786d06de1b417786d069e1b416786504de1940f7865049e1940e786d065e1b415786d061e1b414786d045e1b40d,
  0x786507802d41d1880004e2c0d63832a9460caa628003196112cb6865074a1941c3860359e112cd0162a9840caa7,
  0x7805099e01425786d08de1b4217805091e0142338034b1e014207805089e01421786d081e0141f108000ca540c6,
  0x38634b1e194207865099e19425786d08de1b4217865089e19421786d081e1941f780509de1b426786d091e1b422,
  0x204031c0100c62840314050003202031c0080c62820314038003786509de1b426786d091e1b4227865091e19423,
  0x18003306000cb00d0329c320c93810320e040c800a00bc02802f0130329c320c93800320e000c800800bc02002f,
  0x30e8104e040ce3800340e000cf38e8104e000ce30e8104e000ce10e80dcc480cd18103306040cb10e80dcc300cd,
  0x302034c80000c302034c80000c0158348c3e0a310e80d063a03420603448180d13810340e040cf38e8104e040ce,
  0x304034c80400c0158348c3e0a310e80d063a034207034481c0d140a03550280d578c8351c320d4712025c45c0b5,
  0x3801234e0048d18e123063848c10e812c63a04b40803550200d578c8351c320d470c025c4440b5304034c80400c,
  0x380124ce00492380124ce0049210e924460205c18e9244e0205c18e1241c3a48f18f1238c3e03718e032c6380cb,
  0x3801270e0049c780126de0049b7801269e0049a7801265e0049950e926163a498405925c43a4963129254e00494,
  0x18c83200020d93801294e004a4380128ce004a23801284e004a0380127ce0049f3801278e0049e3801274e0049d,
  0x78012ade004ab50692a9e004a970692a9e004a938012a0e004a7380129844c0c910c83208020d93801294e004a4,
  0x38012cce004b238012c4e004b030c8a68c324af38c8a68e324af38012b8e004ad38012b8e004ad78012b1e004ac,
  0x78012e5e004b810e828dc543da18912dc6244b638e12d4e004b418080d860203438e12d4e004b438080d8e02034,
  0x78012fde004bf78012f9e004be70c92f5e324bd78012f1e004bc78012ede004ba78012ede004ba78012e5e004b8,
  0x7801311e001d3617930d85e4c2717930dc5e4c210e826063a09820f130483c4c17801300e060397801301e06039,
  0x3801e74e0079c3129298c3e79b3801e68e0079a3800364e000d93821e64e0879920c00148300057801311e001d3,
  0x7801e95e007a53801e90e007a33801e88e007a13801e80e0079f3801e80e0079f3801e7843a0323801e7863a032,
  0x10e802463a0091808098e020263801ea8e007aa3801ea4e007a97801ea1e007a83801e9ce007a77801e99e007a6,
  0x3801ebce007ae3801eb4e3a03b3801eb0e0a7ab3801eb4c3a03b3801eb0a0a7ab5871139c4844d6829c39a0a70c,
  0x3801edc6007b63801edc6007b67801ed5e007b57801ed1e007b47801ecde007b27801ecde007b23801ec4e007b0,
  0x20c0024e000e110e9a08e007ba20c0024e000e130f80406184cc70c9ee580a7b81860018c380dd1860018c380dd,
  0x7801f05e007c07801f05e007c058e9ab1e007bf50e9ab1e007bf3929ef94167bd3801ef143a7bb18e9a08e007ba,
  0x60d02e18340b87801f118340bf7801f118340bf58080a5e0202938f9f0cc3e7c370e02e9c380ba4061f090187c2,
  0x61ed86004c8180237443a0107801f1d00877c7801f1d00877c7801f19e327907801f19c327907979f15a5e7c5,
  0x3812378e048de18299ac20a66b3802380e008df3802378e008de18299ac20a66b0071ed86044c8181237443a010,
  0x282a398e008e5382a398e008e518123906048e318123886048e118023906008e318023886008e13812380e048df,
  0x38023ace008ea380814460205138023a4e008e938123a0e048e7282a398e048e5382a398e048e538023a0e008e7,
  0x380814460205138123a4e048e978023b9e008ee78023b5e008ed2979c3905045a38023b0e3a02638023b0c3a026,
  0x18026e4c3a01078123b9e048ee78123b5e048ed2979c3903845a38123b0e3a02638123b0c3a02638123ace048ea,
  0x3811aa4e046a938026f0e009bb38026e8e009ba3801aa4e006a91871ed86044c918126e4c3a0101861ed86004c9,
  0x18c80c8e009c118127006049bf18126f86049bd18027006009bf18026f86009bd38126f0e049bb38126e8e049ba,
  0x30ca714e329c53802710e009c4381270ce049c210c80c8e049c118c80c8e049c1380270ce009c210c80c8e009c1,
  0x3812710e049c47802729e009ca7802725e009c92979c31c5045b38027206020093802720e02009380271ce009c6,
  0x7812729e049ca7812725e049c92979c31c3845b38127206020093812720e02009381271ce049c630ca714e329c5,
  0x38029d803800838029d443aa7438029cce00a7238027ece009fb38029c4e00a7118e00d063803410e956063a558,
  0x78029e5e00a79015a9e0856a7860528b9014a6868528b005c06530029dc60805e30029dc60805e38029d8038008,
  0x10ea9d0e18a7238627ece189fb18c00d063003438629c4e18a7110e956063a55878029e9e00a7a7801901e00640,
  0x60b28b902ca6868b28b005806530629dc62005e38629d803000830629dc62005e38629d803000838629d4e18a73,
  0x38c8104e009fc3869838e00a7b1869838e00a7b78629e9e18a7a7861901e1864078629e4056a7878629e4856a78,
  0x30c8104e189fc3869838e18a7b38c8104e189fc1869838e18a7b38029fce00a7e38029f4e00a7c30c8104e009fc,
  0x217aa08c5ea821822a05e18a801822a05e18a801882a05e00a801882a05e00a8038629fce18a7e38629f4e18a7c,
  0x78c2801e30a007862a0de18a8378c905885ea8270c9058c5ea8278e2801e38a007802a0de00a8378c9059c32416,
  0x3802d08e00b423800174e0005d008021c0200877882a116080627882a116080627822a116200627822a11620062,
  0x3802d0ce00a093802d0ce00a0910e95cce3260d18e95ccc3260d6042938604a69684293405405f300017cc0005f,
  0x1869830e1a60c7802d29e00b4a7802d25e00b497802d21e00b487801805e0060110ead1ce00b463802d14e00b44,
  0x186983000829500e2d2c038b4c10fad40e00b4f3802d38e00b4d3802d30e00b4c38c0a54e302953802d2ce00b4b,
  0x3802c18e00b0600e2c19e00b5100e2c19e00b5100e2d34038b4f00e2d38c3eb50386983000829500e2d2c038b4c,
  0xe2d10038b4600e2d1543ab4730c9834038a0938c9834038a0918e95cc038b4310e95cc038b4340e2d45038b51,
  0x40e2d25038b4a314017d03ca690112934044a4e186021c038b4200e017403805f186021c038b4200e017403805f,
  0x7802d51e00b54397ad4ca5eb53780105de004177802d49e00b5240e1805038b4840e1805038b4840e2d25038b4a,
  0x40e2d49038417217ad4d038b54317ad4d038b54780018de0006320f2d5483cb557812d550000637812d55000063,
  0x78032c1e00cb001501cc05407370032bdc00caf78032b9e00cae78032b5e00cad2178234c5e08d40e2d49038417,
  0x78032d5e00cb578032d1e00cb378032d1e00cb330904dd43a53c30904dd63a53c70032c9c00cb278032c5e00cb1,
  0x78732e061ccb778732e061ccb750a165c0285a650a165c0285a66829775e0a5dd78032d9e00cb6682a5ede0a97b,
  0x78032f5e00cbd78032f1e00cbc78032ede00cbb78032e960006178032e960006178032e560006078032e5600060,
  0x6158ac1e320ae7803309e00cc1397907ca5e41f7803301e00cc078032fde00cbf78032f9e00cbe011907824641e,
  0x7923318c48cc53928711e4a1c47803311e00cc4181961d606587780330de00cc34158ac1c320ae7803309e00cc1,
  0x780332084002d780332084002d780331c844044780331c84404430d824c4320b17923318c48cc538d824c6320b1,
  0x31204dcc4813779032cde40cb350e94f163a53c6829775a0a97b7829775e0a97b79032d9e40cb579032d9e40cb5,
  0x19732dc65ccb701516980545a679032e9e40cb9590018564006079032e9e40cb9590018564006079032d1e40cb4,
  0x79032c002807371032bde40cae79032b485e08d71032bde40cae79032b4c5e08d79732e1e5ccb8515165d454597,
  0x392871060658779287116065877903311e40cc37903311e40cc371032c9e40cb179032c002807371032c9e40cb1,
  0x20000b48040447903321e40cc720000b48040444158ac1e40cc26158ac1e40cc270c82b9e40cc178c82b9e40cc1,
  0x919079e40cbd79032f1e40cbb30d824de24cc638d824de24cc610c82c4c24cc518c82c4c24cc57903321e40cc7,
  0x10e94d463a535397907de40cc079032fde40cbe297907de40cc079032fde40cbe0119079e40cbd79032f1e40cbb,
  0x3803a0c80a08d3803a0cc0a08d18117a4e00e823803a04e00e8038039fce00e7f38039f8e00e7e30e04d0c38134,
  0x780171de005c720596500165947803a15e00e8571732c8e00cd23803a1085c06c10216488025911021648002591,
  0x3803a28e00e893803a2160c5ef38c14c0e30530388279ce209e73803a1ce00e873802714e009c57803a19e00e86,
  0x7803a300103ec5871ef585c7bb58730b585cc8c3803a2c0200141021a0860a0093803a2c0200141021a0820a009,
  0x38c1ab8e00e8f38c1ab8e00e8f30c85a4e0853038c85a4e085307803a39e00e8e7803a35e00e8d7803a300103ec,
  0x3803a54e00e9430c80ece009f70001b88e00e9338c80ece009f70001b88e00e9358d17bce00e923803a44e00e90,
  0x7803a6de00e9b78c82adc320ab7803a69e00e997803a69e00e9961110e1e00e9861110e1e00e983803a5ce00e96,
  0x7803a80a5c02d7803a7de00e9f7803a79e00e9e70c9039e00e9d78c9039e00e9d18d14c86345327803a71e00e9c,
  0x3801648e00592380402ce0100b38c8718c321c63828234a0a08d78e3319c38ea178e3319c38ea17803a80a5c02d,
  0x3804040e0100f3804038e0100d3804038e0100d10e94d0e0a13318e94d0a0a13311532c8e00cd1380403105406c,
  0x380405ce010173804058e010167804055e010157804051e01014780404de010137801719e005c63804048e01011,
  0x3804074e0101c0021b8c0203a53804074e0101c18717b4e0101b3804068e010191861ab46186ad3804060e01018,
  0x7804089e010227800f3de003cf0030f31e010210030f31e010213804080e0101f3804078c3ec660021b8c0203a5,
  0x20e017023804138040a0e010273804098e01025082816480a1671828164c0a1673804090e010233804090e01023,
  0x78040ade0102a78040ade0102a184833d034497015322c0544963801244e0102920e01702380413801244e01029,
  0x78040c525004478040c1e0103078040bde0102f21785b0c5e16c78040b9e0102e78040b5e0102c78040b5e0102c,
  0x78040d4e5e40f78040d4a5e40f78040d1e0103378040d1e01033390824cc4209340840c902103278040c5250044,
  0x3804370e010db3804368e010da00818f002063c31229dc604b57181436405006530c29dc600b571804364038065,
  0x18143806050df18143786050dd18043806010df18043786010dd3814370e050db3814368e050da00a18f002863c,
  0x3804390e010e4381438ce050e2282b780e050e1382b780e050e1380438ce010e2282b780e010e1382b780e010e1,
  0x78043a5e010e978043a1e010e868428b1050b35380439ce0005e380439ce0005e3804398e010e538024d0e00934,
  0x78143a1e050e868228b1038b35381439ce0405e381439ce0405e3814398e050e538124d0e049343814390e050e4,
  0x3804744e011d0380473ce011ce3804734e011cd3804730e011cc380472ce011cb3804728e011ca78143a5e050e9,
  0x7804751e011d43801254e011d33801ef824a0d010c83388020e118c83380020e138047480324923804748232492,
  0x10c164843059210c164c4305933803ab8e00eae00c01cc0300737804759e011d67804755e011d5682a889e0aa22,
  0x3804768e011d938047606181c810e964c43a07338047606181c818e964c63a07371232bce011d7380333484806c,
  0x6005081804100600508180417804775e011dd7804771e011dc780476d43a5c1780476d63a5c110eb2bc01eccd,
  0x3804780e011df3828754e001d43804780e011df192833d624c2d6123251848c9320e286ce011de20e286ce011de,
  0x78047a1e011e778047a1e011e77804799e011e57804799e011e53804790e011e33804788e011e12828754e001d4,
  0x78047ade011eb7800779e011ea7800779e011ea50c165d43059758e3975638e5d78047a5e011e97890185e24061,
  0x3829a4ca0a69318c802443200978047bde011ee78047bde011ee78047b56181e378047b56181e378047b1e011ec,
  0xc1630e0126e00c1638e0126d00c1638e0126d40d1ef4054c9140d125c054c9238049b0e0126c20e017083805c,
  0x78049d5e012757829b71a0a6dc78049d1e0127478049cde0127338049c8e0127138049c0e0126f00c1630e0126e,
  0x649b8e3858c7133249c4cc9118f125c63c7bd10c802463200918c017063005c2829a4ce0a69300649b001926c,
  0x40649cd01927440649cd01927400649bc01927000649c401927200649b4e3858e00649b8e3858c00649b4e3858e,
  0x38049dd84ccaf10601cc4185a510601cc4185a538049d801859238049d80185922829b70e0a6dc40649d5019275,
  0x11532bc019277006333105406c38016480192762801694a0007338016480192762801694a0007331301b0e00ccc,
  0x78049e5e012797883971e20e5c58832e1620cb840649e102c5c040649e102c5c02851701e012782851701e01278,
  0x78049e9e3259a78049e9c3259a40649e501927960d018183406060232e1008e5c60232e1008e5c38f0180e3c060,
  0x7804b79e012de7804b75e012dd7804b71e012dc38c2838e30a0e7804b6de012db30c966901927a38c966901927a,
  0x7824b75e092dc7824b75e092dc3862839e092db3862839e092db7804b81e012e07804b7de012df7801851e00614,
  0x7004b890040b47804b8482c00b7804b8482c00b7824b81e092e07824b7de092df7821851e086147824b79e092de,
  0x7864b71e192dc7864b6de192db7024b88e040b47024b88e040b47824b8462c00b7824b8462c00b7004b890040b4,
  0x3802839e212db7864b81e192e07861851e186147864b7de192df7864b79e192de7864b75e192dd38e2838e38a0e,
  0x7884b81e212e07884b7de212df7881851e206147884b79e212de7884b75e212dc3802839e212db7884b75e212dc,
  0x7084b88e1c0b47884b8461400b7884b8461400b7064b8901c0b47864b8481400b7064b8901c0b47864b8481400b,
  0x78c4b7de312df78c4b79e312de78c4b74e20a0e78c4b74e20a0e78c4b71e312db78c4b71e312db7084b88e1c0b4,
  0x78e4b79e392de78e4b74e08a0e78e4b71e392db78e4b74e08a0e78e4b71e392db78c4b81e312e078c1851e30614,
  0x70c4b890340b478c4b8481000b70c4b890340b478c4b8481000b78e4b81e392e078e1851e3861478e4b7de392df,
  0x7912c19e012e57804b91e012e37804b91e012e370e4b88e340b478e4b8461000b70e4b88e340b478e4b8461000b,
  0x7902c19e192e57864b91e192e378b2c19e092e578b2c19e092e57824b91e092e37824b91e092e37912c19e012e5,
  0x78c4b91e312e37852c19e212e57852c19e212e57884b91e212e37884b91e212e37902c19e192e57864b91e192e3,
  0x7842c19e392e578e4b91e392e37842c19e392e578e4b91e392e378a2c19e312e578c4b91e312e378a2c19e312e5,
  0x7814e11e053847814e0de0538301027a40409e97804e15e013857804e11e013847804e0de0138301627a40589e9,
  0x7804e29e0138a50092a9c024aa7804e25e013887804e25e013887804e1de013867804e1de013867814e15e05385,
  0x7814e29c024aa7814e25e053887814e25e053887814e1de053867814e1de053867804e31e0138c7804e2de0138b,
  0x10f80a063e02878102f1e040bc7804e39e0138e7804e35e0138d7814e31e0538b7814e31e0538b7814e294024aa,
  0x7804e41e0138f7804e49e013917804e41e0138f10f80a063e02878002f1e000bc7814e39e0538e7814e35e0538d,
  0x7814e49e053917814e41e0538f7804e59e013967804e55e013957804e51e013947804e4de013937804e49e01391,
  0x7804e616013977814e59e053957814e59e053957814e51e053937814e51e053937814e49e053917814e41e0538f,
  0x30f8028e3e00a412839c04a0e77804e69e0139a5804e6560139910f8095c3844b18f8095c3844b7804e61601397,
  0x7804e7de0139f41608a10582287804e79e0139e7804e75e0139c0161ad1e0139b7804e75e0139c0161ad1e0139b,
  0x7804e9de013a67804e95e013a47804e8de266e67804e89e013a17804e8da266e67804e89e013a17804e81e013a0,
  0x7814e6960539910f8095c5044b18f8095c5044b7814e616053977814e616053977804e9de013a67804e95e013a4,
  0x7814e75e0539c0101ad1e0539b7814e75e0539c0101ad1e0539b30f802904a0e738f802804a0e77814e69605399,
  0x7899b99e053a17814e8de053a26899b99e053a17814e81e0539f7814e81e0539f41008a1e0539e41008a1e0539e,
  0x7801959e0065678050a1e014287814e9de053a57814e99e053a47814e9de053a57814e99e053a47814e8de053a2,
  0x78050bc02400c78050b9e0142e78050b5e0142d78050b1e0142c78050ade0142b78050a9e0142a78050a5e01429,
  0x700025dc0009778050c5e014317800255e000950972b8425cae170050c100009670050c100009678050bc02400c,
  0x78050e5e0143878050dde0143678050dde0143678050d5e0143478050d5e0143478050cde0143278050cde01432,
  0x78650b5e1942d78650ade1942b78650a9e1942a7861959e1865678650a5e1942978650a1e1942878050e5e01438,
  0x962b84258ae170650c101809678650bc00c00c70650c101809678650bc00c00c78650b9e1942e78650b1e1942c,
  0x78650d5e1943478650cde1943278650d5e1943478650cde19432706025dc1809778650c5e194317860255e18095,
  0x6172a05e0143c78050ede0143a78050ede0143a78650e5e1943878650e5e1943878650dde1943678650dde19436,
  0x6162a05e1943c78650ede1943a7805101e0144078050fde0143f78050f9e0143e78050f5e0143d6172a05e0143c,
  0x7805109e014417865101e1944078650fde1943f78650f9e1943e78650f5e1943d6162a05e1943c78650ede1943a,
  0x7865111e194437865109e194417865111e194437865109e194417805111e014437805109e014417805111e01443,
  0x7805131e0144b7805129e014497805129e014497805121e014477805121e014477805119e014457805119e01445,
  0x7865129e194497865129e194497865121e194477865119e194457865121e194477865119e194457805131e0144b,
  0x1502cc0540b5300034de0144d01302cc04c0b5300034de0144d01302cc04c0b57865131e1944b7865131e1944b,
  0x100527040149c0000008000002180526c60149b0000000000000306034de1944d01502cc0540b5306034de1944d,
  0x580d27960349e1805274e0149d1805274e0149d10e15e463857910e15e46385794034a6ca0941c4834a6443caa7,
  0x180d2886034a218052846014a158052816014a00110ffc0443ff580527d60149f580527960149e580d27d60349f,
  0x180d2986034a63809830e0260c380d298e034a618052946034a418052906014a330c017cc3005f18052886014a2,
  0x30dad40c36b5058052ad6014ab58052a96014a958052a96014a9580d2a16034a8580d29d6034a7180983060260c,
  0x200002c00000b580d2a96034aa580d2a56034a91801830e0060c1801830e0060c1805298e014a61805298e014a6,
  0x58052b5e014ad58052b5e014ad6164b89c592e2014030d0500c318052b0e014ac200002c00000b18052b0e014ac,
  0x70d4b88c380c330d2d40c34b50580d2ad6034ab58052a16014a8580529d6014a758052b9e014ae58052b9e014ae,
  0x58052c1e014b058052c1e014b0580d2b96034ae780d2b9e034ae58052bd6014af381002ce0400b70d4b88c380c3,
  0x930371e320db38003684200d900800b8e000d829203184100d7384035845000228c03184080d73820358438002,
  0x18e803d60e0df3120378c480dd18e803d60e0df30c0378c300dd08d0371e320db38103684280d900a00b8e040d8,
  0x60394e3a0267810391e040e338103884280e120e8100e040e07800391e000e338003884200e120e8100e000e0,
  0xa03b54280ec78c83ad03a0ea3920259c480b430000304080e900003a0c0000b017839c83e0a400e80d48180e6,
  0x78c83ad03a0ea38c0259c300b430100304100e900103a0c0400b017839c83e0a400e80d481c0e60070394e3a026,
  0x18f133100a4cb18f1328e3e00f18e13240384c8380131d6360df18e1318e004c500e812863a00700803b54200ec,
  0x40e9365e004d8005935c03a4d67129354c4a4d4380134ce004d23801344e004d0080819c03a4cf3801338e004cd,
  0x380139ce004e63801394e004e4380138ce004e23801384e004e0780137de004de7801375e004dc780136de004da,
  0x78013cc64c0db38013c8e004f138013c0e004ef38813b8e320da38013b4e004ec78013ade004ea78013a5e004e8,
  0x3801400e004ff38c8a78e324fe78013f5e004fc78013ede004fa78013e5e004f878693dde004f678013d5e004f4,
  0x380142ce0050a3020c8ce00509180809c6020257801421e005077801419e0050500e941003a5033801408e00501,
  0x780144de005127801445e00510780143de0050e7801435e0050c00e8291e244893151130c5444b18e8024e02026,
  0x20e14796380bc78080a483e51d7801471602028780146de0051a7801465e0051840e945de005167801455e32514,
  0x1801f28e007c900c001403a7c878007cde005257801491e001d2417948d05e5227179484c5e52000e828983851f,
  0x21e7ce007d23801f4403a0313801f40e007cf7801f39e007cd71293cc0460db3801f300300c800c0368e007cb,
  0x7801f81e007df7801f79e007dd7801f71e007db7801f69e007d97801f61e007d77801f59e007d53801f50e007d3,
  0x3801f94e027e4782839de0a4597808f65e023d800e802861869138080d4e007e33801f886020363801f84602034,
  0x7801fc5e007f07801fbde007ee7801fb5e007ec7801fade007ea3829fa4e007e838c9eace007e73801f9883a03a,
  0x40e9fe1c0248f00e801c0360df18e8128e304c73801fdc6007f630e0730c380cd7801fd5e007f47801fcde007f2,
  0x7929ffc4167fe00c039103a7fd2021ff00300ce0021fece007fa00e9a04e007f900c00240300e020f803de0a4cb,
  0x7802020e0603918702f181c51e406201dc3809a7802019e008057802011e008037802009e0080140e9aade00800,
  0x78c9c05e0080f780203903a758797a03483409400c02c925e80c20d0249e0080b78020280300b060e80a1e00809,
  0x3801a9ce008f001412342504c738123bc03a00f00e12342384c738023bc03a00f780204400875d4021c19e00810,
  0x23e00008f738023d8e008f578123d1e048f338123c8e048f13811a9ce048f078023d1e008f338023c8e008f1,
  0x38123f0e048fb382a3e8e048f978023f9e008fd38023f0e008fb382a3e8e008f900123e00048f738123d8e048f5,
  0x3958f6425044c18e80d0e00906380241483a0257802411e009033802408e009013802400e328ff78123f9e048fd,
  0x18e80d0e04906381241483a0257812411e049033812408e049013812400e328ff7802429e009097802421e00907,
  0x314123400e0df381272c83a00f30e123400e0df380272c83a00f7812429e049097812421e049073958f6423844c,
  0x3802748e009d17812741e049cf3812738e049cd3811aa0e049cc7802741e009cf3802738e009cd3801aa0e009cc,
  0x382a758e049d57802769e009d93802760e009d7382a758e009d50812750e049d33812748e049d10802750e009d3,
  0x18e80d860068a38c0ce483a027780277de009de3802774e009dc380276ce329c57812769e049d93812760e049d7,
  0x3920ce483a027781277de049de3812774e049dc381276ce329c5780278de009e27802785e009e03958f60e5044b,
  0x3802a18e309fc18e00d8e00a8500e955ce009fa781278de049e27812785e049e03958f60e3844b18e80d860468a,
  0x102017ce00a8f3002a3800805e18201740380863802a342380087802a3003aa8b7802a29e00a893802a20e00a87,
  0xe955ce189fa7802a55e00a9478018fde00a937802a49e00a917802a4005ea3741629a5414a2d783299ca5c05e,
  0x3062a3802005e3862a342300087862a31e18a8a00eaa2de18a893862a20e18a8718c00d8e18a853862a18e389fc,
  0x78618fde18a937862a49e18a907862a4405ea3741729a542ca2d789299ca5805e108017ce18a8f1880174030086,
  0x3882a29e00a9b7802a69e00a993802a60e00a9738c8050e20a8838027f4e209fb3060a50e00a967862a55e18a94,
  0x5882925e00a9c3822a29e18a9b7862a69e18a993862a60e18a9738627f4e089fb38c8050e08a883000a50e18a96,
  0x3882955e00aa27802a85e20a017802a8103aa5978ca7fde00a9f7862a79e18a9d5822925e18a9c7802a79e00a9d,
  0x7882a8ca58062702018ce0caa47822a8d2580623822955e18aa27862a85e08a017862a81e329ff40ea965e18a9f,
  0x29229a0a10a2d39229a845405e1000194038b570022a3ce0005e1800190e00b561880218420008582018ce24aa4,
  0x7801801e00b6000ead7de00b5e7802d75e00b5c3802828e00b5b3802d68e00ad700e95c8e00b593802d60e00ad6,
  0x3802db0e00b6b1801840e00b6a3802da4e00b6838c0a4ce00b677802d99e00b657802d91e00b637802d89e00b61,
  0x40e2db883eb7000e2d9c038b6a00e2da0038b6b0020a4c83861000e2da4038b6c00fadc1e00b6f7802db9e00b6d,
  0xe2d60038b5a00e95c8038a0a40e2dc5038b727802ca9038b737802dcde00b7240e2ca9e00b7140e2db5038b6f,
  0xe2d58600b570060218e30a8f20e019083806540e2d71038b5e40e2d7503ab5f00e2b58038ad700e2d64038b5b,
  0x40e2d81038b6140e1801038b6240e2d8d038b6540e2d91038b662140179044a2d49729a925ca68086002003805e,
  0x20e2a91e0006240e0189600b7a1802a914000627802de5e00b787802ddc25eb767801061e00b757802dd1e00a0d,
  0x7803329e00cc90178230c5e08c40e2835038b7540e2dd1038418017add9038b7840e2ddd038b7968e0189838b7a,
  0x7803351e00cd31973348054cd16003341e00cd0780333de00cce01501c84540723093334e2cccc600332de00ccb,
  0x7809785e00cdc780336de0a235780aad5e00cda7803365e0a9f07803361e00cd77803359e00cd578c84d903a53d,
  0x7803395e040691800181e00ce4780338c0280685873388e1cce140a338161ccdf40e965902859640a337961ccdd,
  0x78033c1e00cef78033b9e00ced3861b60c3838a78033b1e00ceb78033a9e00ce978033a1e00ce71800185e00ce6,
  0x78033e9e329f178033e5e00cf878033dde00cf63900e9cc0c2af78033d5e00cf478033cc25e42078033c9e00cf1,
  0x712340ce48d027123404e48d0038d82f5e360b940a33fdc48cfe40eaad9e00cfd78033f1e329f240eaadde00cfb,
  0x7903371e40cda790336de40cd978288d5e0a9f031000b5e00d077803418c4002c3110111e00d057803410c44043,
  0x7903395e40ce379101a40540687903361e40cd678c84d9e40cd4790335de40cd540e94f5e40cd37809785e02ab5,
  0x7903324c5e08c5973389054ce040e9659054cde397338565ccdf415165965ccdd19001846400607903399e40ce4,
  0x1873349840cd0790333c02807200a3345e40cd079033384280723123335840ccb790332805e08c3943331e40ccb,
  0x3800e9de40cf579033e1e40cf630c0abde40cf440eaad903aab779033f5e40cfb79033f1e40cfa78ca7c9e329f1,
  0x3893408e24d0078d82e5c24cfe30000b4c04044790341de40d057903419e40d0430000b0c0404379033e5e40cf7,
  0x79033bde40ced3961b61e40cec79033a9e40ce83050e29e40ceb79033a5e40ce7709340dc24d0138d82f5054cff,
  0x3803a9ce00ea63803a94e00ea430e04c8e00ea300e94d8e00ea279033cde40cf279033c1e40cee0979081e40cf1,
  0x7803abcc5c06b30e3ab8e00ead10216940085913803ab000a08c3803aacc0a08c3120849e00eaa7803aa5e00ea8,
  0x3803ad8c2016938023fc6200517803ad5e00eb47801715e00eb37803ac80165b47803ac5e00eb061732c5a5ccd0,
  0x18280240086813803af40200133803af0e180667803aede00eba7803ae5c4c21920e94c4e00eb838827a0e00eb7,
  0x7803b15e00ec47803b0de00ec27803b040103eb7803b01e00ebf1871ff9c5c7fd18730b1c5cc8a1080050e00ebe,
  0x18c8068e009f87160865e00ecb7803b29e00ec930601dcc181693080dc8e00ec83803b1ce00ec630603ecc18167,
  0x7803b55e00ed461110dde00ed37803b49e00ed17803b41e00ecf3802ae8e00abb3803b38e00ecd0000e90e00ecc,
  0x7803b79e3239e00f94cde00edd7803b70e5816e78c88a5e00edb7803b68e182277803b65e00ed87803b5de00ed6,
  0x70e3405e38cfe40233fcc38d0039700b5e00ee57803b90a5c02c7803b8de00ee27803b85e00ee040e9b49e00edf,
  0x38040e4e0103801532c4454cd078040dd45406b3801694020eae0023ab4e0059138c87c8e01036382823020a08c,
  0x7804111e010437801711e010427804105e0104078040fde0103e38040f4e0103c38040ece0103a00e8b0c020131,
  0x7804141e0104f38e0dc46186b03804138e0104d3804130e0104b3804128e010497804121e010477804119e01045,
  0x7804169e01059780416083ec6a380415ce010563804154e0105420c1b800083a3380414ce010523140861e01051,
  0x3804190e010633804188e0106138281e4c0a0fb7804181e0105f78011ade0105e7804175e0105c2031115e0105b,
  0x30e017063804138041ace0106a380133ce0106920e019c23804078041a1e010677804199e0106500c2aa400a168,
  0x78041d1c5e12e78041cde0107278041c5e0107078041bde0106e78041b5e0106c584838c0344d711532244544d6,
  0x39082f5020d030083408c420b95940111e0107b78041e925004378041e5e0107878041dde0107601785b5e01075,
  0x38143a8a5005e00e2d08c30a8f38043a8a3805e7804209e01081780420025e41078041fde0107e78041f5e0107c,
  0x78143bde050ee38143b4e050ec38118e8e050eb78043bde010ee38043b4e010ec38018e8e010eb0142d08c48a8f,
  0x78043e1e010f738043d8e010f5382b77ce010f438143cce050f238143c4e050f038043cce010f238043c4e010f0,
  0x38043fc40006578043f9e010fd38043f0e010fb38043e8e010f978143e1e050f738143d8e050f5382b77ce050f4,
  0x78143f9e050fd38143f0e050fb38143e8e050f97804411e011037804409e01101781299dc48a6a300017ce01100,
  0x38047cce011f238047c4e011f07814411e051037814409e05101780299dc30a6a301017ce0510038143fc404065,
  0x18c8380c20af938047f48324d338047f0a08af278047ede011fa78047e5e011f838047dce011f638047d4e011f4,
  0x7804819e012057804811e012037804809e0aafd7804805e012007801355e004d47801ffd24a0e438047fce011fe,
  0x38048246181ef61232b9e01208692332cc4806b20e964403100b10c1690e0120738e3ab443059100c01c8430072,
  0x780484103a5bf780483de0120e00eb2b863accb7804835e0120c186071ce0120b00e81c803a5a4380482800a1c7,
  0x6923225a48c8a1060050c1804130c2bc0e012173804858e01215106004cc180407804851e012137804849e01211,
  0x780487de0121e7804875e0121c3800804e00202380486ce0121a3804864e012183828764e001d8592838c624c2c,
  0x78e33754305963890185e0122978048a0620069780489de012267804895e01224780488de012227804885e01220,
  0x5860789e0123178048c125e1e278048bde0122e78048b5e0122c3800815e0122b78048a9e001e040f9659030cde,
  0xd135c2544d630e0170e0127d38049f0c3806718c8024e0127b3829a48030066417c7b9e0123478048cde01232,
  0x7804a15e012847804a0de0128200c16ace012813804a0003058b00c16a4e0127f38049f882258d00d1ff82547fd,
  0x8c019c01927c00649ec63200900649f423005c7804a31e0128b7829b69e0128a7804a25e012887804a1de01286,
  0x208963401927e38e162c01928000649fce385a90064a04e385ab7931359e4c7fd58f135d63c7fe38e0198e0a692,
  0x3804a3441900b4064a28e0a6da4064a2d01928c4064a190192884064a1d0192894064a090192834064a11019285,
  0xe964401928e2801644a0007239301ad84cccb7804a3dc4ccae10601c841859100601c8e20ead3804a3803a591,
  0x4064a450192927804a49e0129128516f9e0129001532b901928f115332d45406b280402c01928d0023ab4e00072,
  0x6803380008ce14023389808cdf40601a1e012947804a4de3c060588337ce20ce17883389418ce04064a4102c5be,
  0x7804b9de012e600c16b90192954064a58e3259978c9665e012967804a54e385ae20d01810192934064a51e00068,
  0x7804bcde012f27804bc5e012f07801855e012ef7804bb9e012ed7804bb1e012eb7804ba9e012e97804ba0e309ff,
  0x7824bc5e092f07821855e092ef7824bb9e092ed7824bb1e092ea7824bade092e97824ba1e092e738627fde092e6,
  0x38102540440e87824bd062c00c601025de012f67004bd4a04096681025402c0e87804bd0c2c00c7824bcde092f2,
  0x7864bb9e192ed7864bb1e192eb7864ba0e389ff7864ba9e192e97864b9de192e6301025de092f67024bd5e04096,
  0x7884bb1e212ea7884ba1e212e77884bade212e938027fde212e67864bcde192f27861855e192ef7864bc5e192f0,
  0x68702540140e87064bd4a1c0967864bd0c1400c7884bcde212f27884bc5e212f07881855e212ef7884bb9e212ed,
  0x78c4ba9e312e778c4ba5e312e6307025de212f67084bd5e1c09638702540400e87884bd061400c607025de192f6,
  0x78e4ba5e392e678c4bcde312f278c1855e312ef78c4bc5e312f078c4bb9e312ed78c4bb1e312e878c4bace209ff,
  0x78e4bcde392f278e1855e392ef78e4bc5e392f078e4bb9e392ed78e4bb1e392e878e4ba9e392e778e4bace089ff,
  0x38d02540280e870e4bd5e3409678e4bd061000c60d025de312f668d02540100e870c4bd4a3409678c4bd0c1000c,
  0x7824be9e092f97824be1e092f77804bf5e012fc79128a1e012fb7804be9e012f97804be1e012f730d025de392f6,
  0x7884be1e212f77864bf5e192fc7864be9e192f979028a1e192fb7864be1e192f77824bf5e092fc78b28a1e092fb,
  0x78c4bf5e312fc78c4be9e312f978a28a1e312fb78c4be1e312f77884bf5e212fc78528a1e212fb7884be9e212f9,
  0x7804eb1e013ab7804ea9e013a90162795e013a878e4bf5e392fc78e4be9e392f978428a1e392fb78e4be1e392f7,
  0x7804ec9e013b17804ec1e013af7814eb9e053ad7814eb1e053ab7814ea9e053a90102795e053a87804eb9e013ad,
  0x7814ec1e053af7804ef5e013bc7804eede013ba7804ee5e013b8400a7d9e013b77804ed9e013b57804ed1e013b3,
  0x7814ef5e053bb7814ef1e053ba7814ee50029f67814ee1e053b77814ed9e053b57814ed1e053b37814ec9e053b1,
  0x7808289e053c07814efd6020997814ef960209800f80a4c3851c7808289e013c07804efd6020997804ef9602098,
  0x7804f31e013cb7804f29e013c97804f21e013c77804f19e013c57804f11e013c37804f09e013c100f80a4c5051c,
  0x7814f2de053c97814f21e053c77814f19e053c57814f11e053c37814f09e053c17804f41e013cf7804f39e013cd,
  0xf80986184892070395e013d37804f496013d130e0f5cc383da7814f41e053ce7814f3de053cd7814f31e053ca,
  0x7804f6de013da7804f65e013d80161ad5e013d720f8024e483237818291e013d67804f54e060a55804f50c060a3,
  0x7804f9de266e57804f99e013e57804f91e013e37804f89e013e101608a5e013e07804f7de013de7804f75e013dc,
  0x3140f5cc503da7804fcde013f27804fc5e013f07804fbde013ee7804fb5e013ec7804fade013ea7804fa5e013e8,
  0x20f8025e060a438c0c8de053d67814f556053d43818294c060a300f809861c4892060395e053d37814f496053d1,
  0x7814f8de053e101008a5e053df7814f81e053de7814f75e053dc7814f6de053da7814f65e053d80101ad5e053d7,
  0x7814fbde053ed7814fb9e053ec7814fade053e97814fa9e053e87814f9de053e67899b95e053e57814f91e053e2,
  0x7805159e014557805151e014537805149e01451780195de01450780513de0144e7814fcde053f17814fc9e053f0,
  0x60002d5e0145f7005178a000b468002cc02c0e9780517442400b7805171e0145b7805169e014597805161e01457,
  0x780519de014667805195e01464780518de0146230002d5c01461005517de000b438002cde0146039503a4e2400b,
  0x7865149e19451786513de1944e78051c5e0147078051bde0146e78051b5e0146c78051ade0146a78051a5e01468,
  0x786517440c00b7865171e1945b7865161e194577865169e194597865159e194557865151e19453786195de19450,
  0x30602d5c1946100b517de180b438602cde1946039303a4e0c00b60602d5e1945f68602cc0140e97065178a180b4,
  0x78651bde1946e78651b5e1946c78651ade1946a78651a5e194687865195e19464786519de19466786518de19462,
  0x78051f1e0147b78051e9e0147978051e1e014776172fb9e0147678051d5e0147478051cde0147278651c5e19470,
  0x78651e9e1947978651e1e1947778651d5e194746162fb9e1947678651cde194727805201e0147f78051f9e0147d,
  0x7805221e014877805219e014857805211e014837805209e014817865201e1947f78651f9e1947d78651f1e1947b,
  0x7805239e0148d7805231e0148b7805229e014897865221e194877865219e194857865211e194837865209e19481,
  0x7865239e1948d7865229e194897805261e014977805259e014957805251e014937805249e014917805241e0148f,
  0x21603108580c37865261e194977865259e194957865251e194937865249e194917865241e1948f7865231e1948b,
  0x1820031e4c0967865268e1949900803a1e512f641603110580c33020030a4c0967805268e0149900203a1e492f6,
  0x18052c4e014b16034b312152cb6834b2885c0c620c0314a300c538c0358c300d62822790e089e418e0004438001,
  0x58052e56014b858052dd6014b658052d5e014b558052d1e014b418052cce014b318052c8e014b210e157463855d,
  0x58052fd6014be3883780a20de018052f4e014bd382349ca08d2718052f0e014bc58052ede014bb58052e9e014ba,
  0x5805319e014c65805315e014c51805310e014c4180530ce014c310e19486386521805308e014c258053056014c0,
  0x180533ce014cf1805338e014ce1805334e014cd5805331e014cc580532de014cb58053296014c958053216014c7,
  0x28c034c8300d300003a08000e81805348e014d2300003040000c5805345e014d15805341e014d01801838e0060e,
  0x58053616014d75805359e014d65805355e014d55805351e014d4580534de014d370c5135e3144d3120259c48096,
  0x70c0255e3009538c02ccc300b360c025cc3145e70d4bd48300b55805371e014dc580536de014db58053696014d9,
  0x53880000021800004e014e118e42100000005805381e014e0580537de014df5805379e014de5805375e014dd,
  0x38053a0e034e7380539ce014e600e1578e034e53805394e014e45904b2c80d29a7904b34a440d7100000cc014e3,
  0x3823498e014f178053c1e014ef78053b9e014ed78053b1e014eb78053a9e014e9780d3b1e034eb780d3a9e034e9,
  0x380994ce034fa380d3e4e034f878053dde034f678053d9e014f538053d0e18f64380d3cce014f238053cce034f2,
  0x7805421e015077805419e015057805411e01503780d409e03501780d401e034ff380d3f8e034fd380d3f0e034fb,
  0x780d419e03504780d415e0350338053f8e0065338053f4e014fa38053f0e014f938053ece014f87805429e01509,
  0x7805439e0150d3920259e592f6097517cc480b430000308380e838054300080e900003a0e0150b28c03a440000b,
  0x780d429e03509780d421e035077805409e015017805401e014ff780544de015127805445e01510780543de0350e,
  0x780545de01516780d44de03511780d449e035103810031e015157805450e0400b28c0258e3145f78d4bd9a300b4,
  0x7805461e03517]

/-- packed form of `ceL4` -/
private noncomputable def ceT4 : ℕ := jn 364 ceL4

/-- a pair of orbits, a permutation and signs for each class -/
private def clL4 : Blocks := [
  0x80080400200100004380000e000220000080006180008600001800082000008001800002000010000000000,
  0x890800242028808082020088080020201060802182000608020c20003080a08200820808082000208060020,
  0x18010020040211080044202100800402010f08003c2020e0804382000e0804342000d080c302010c08083020,
  0x10d1000344030c1004304020c10003040009100820400081004184008610001840083100a0840082100c3821,
  0x86180018601805200004118018020060100180844400111008404001010043c4000f100c384010e10003840,
  0x282280208a020228002061010200220800082004188000620063102200104400800101802206000818041860,
  0xe58002421291104600e0080380400e0083300010a2008204008c0180300400c0211280044a008328000ca0,
  0x8e4882310208c084400c218f104c5c2110031463841382084000c528538803d60180308608a200850003021,
  0x386084618211021040084138c1084194038e108000c21862106186310050061c42302318e1842086108814e2,
  0x20b1046044208110842441009104844a1106700019c028529420cc5205294601a0080680001a000410461c21,
  0x610701041c0010700c39c0083294a14c530c70004d2520c700031c0208700221c0008700219c028410821042,
  0x409780225e0009780828a2091284044a148378020de040378000de0183314214a5103314601e0080780001e0,
  0x980002200282284220a2008288e08e518239420a00380294208c5300294404c6181318044a4186729225e0,
  0x492734608a1082284a08e5082394a0a2008080800a20180294408c528478863565182514e19c628228c22600,
  0x3000844002118278860da210d59441d660825142014618c714208a308030c22620009880a222000e80802220,
  0x18308420c2110308400c21182084208213020844082100208460421081084404213800846002128008420021,
  0x388084a2021308084620210880844202108708401c2128608421821206084018212850842142120508401421,
  0xf084a382110e0842382100e084a2c2108b08482c2100b084a282120a0842282100a0846242108908442421,
  0x10010445c21017084c542111508485421015084a442121108424421011084a40210900840402110f08423c21,
  0x10310400c41382104e316918210420841302104a3169181105241c8101104e004100e4a0a0041080104c0041,
  0x186704221c4386704c184128610421841206104a144108510481441005104a1041084104810412806a0205e8,
  0x20c1042304100c104a2c4108b1048284108a1040284118910422441308104820411881042204110810402041,
  0x1010443c4108f10403c4138e104c384110e1042384100e1046344110d104a11e85836a0c304108818822082,
  0x280394e08e631310444c4121310404c41312104244422121040484121110424441011104a404121010424041,
  0x2184600610801844006131710485c4111710405c41316104858411161040584131510485441015104c5041,
  0x10c1842306100c1842286100a184620610881844206110618421861006184210610041846086108218440861,
  0x420460881082204408810022044008111618405861112184048610901840406110e1842386100e18463061,
  0x102044388100e2046308110c2042308100c2042288100a20462081088204420811062042188100620421081,
  0x8328440ca1003284808a1181284204a1001284e00a1180284a00a1200284458810162044488101220424081,
  0x8a284028a1189284224a1109408024a11085a0820a1188284220a10085a0020a101780405e2118671860ca1,
  0x102304008c1181304404c1380304600c1300304400c1290284840a1090284040a128b28422ca120b284828a1,
  0x86304818c1006304a14c1085304814c1005304a10c1084304810c100430440cc1317884a08c1082304808c1,
  0x18d304434c108d304034c128b30422cc120b30402cc1189304424c110730421cc1007304c18c1106304a18c1,
  0x302384808e1102384008e1581384604e1481384204e1501384404e1380384600e1280384200e1300384400e1,
  0x684384a10e1484385810e1204385010e1183294214c5181314210c638c720619c910338400ce1003288814c2,
  0x48738421ce1089290224c401148c43d03286384218e101149043d04285394a10e6684399014e1205384014e1,
  0x68b38522ce160b38502ce128b38422ce120b38402ce1589385224e1509384624e1089384424e108928c224c3,
  0x2004040010150f38523ce140f38443ce108f38403ce118072c009cc18d384434e138072c809cc08d384034e1,
  0x8340440d01003404e090128240460901082404c0901202404a08e31014040050118028c208c330040440101,
  0x18740441d01087404e1901186404c1901286404219012854042150120540401501284404229c220440460d01,
  0x28b40422d0120b4048290108a404029013174842250110940402501308404821012825a02210110840402101,
  0x28e404c096518e4044390108e404809656147244350108d4040350130c4046310110c4048310108c40403101,
  0x112405e19c70124048450100d38c034e4290404841010904040410118f40443d0108f40403d0138e404c3901,
  0x509388c590121640445901016404004a2204308c510121440445101014404c4d0111340484d01013405619c7,
  0x3484600a40823106092108248423162202484409210024848410210148483902088108c0121100485624e2,
  0x106484a192108648481921006484a150738541c81521005484a08e408448481121004484a110508541840d21,
  0x20a4842292100a4846252108948442521388484a2121308484621210884844212110748421d21007484c1921,
  0x10d4842352100d484e312130c4846312110c484a312120c48423121086408a2d2108b48482d2100b484a2921,
  0x29148421d02091484a41212104842412101048443d2110d38c434e428e4848392110e4842392100e48463521,
  0x21648445921016485024e20891088512118671c0512131348444d2121348404d2131248444921212484810e2,
  0x885044214110650421941006504041490045044394900e524409410025046014108050440141004308c5921,
  0x14524234c2112504049410905040414110e504400c31003106314110c5042314100c5042294100a50462141,
  0x382584a0961182584209613025848096108158440561001584a0161080584c01611005848016100058445149,
  0x38658461961306584a1961086584a156108558481561005584a11610845848116118358420d6110358400d61,
  0x8c5840316158f38844d223164082256100338c00ce420e48c839240885840310300c41061d6110758421d61,
  0x10f58423d6138e584c396128e5846396110e584239612175a405d6908d5840356130c5846316110c58483161,
  0x895a40256921358404d613125844496121258404961005314004c5204318c49251134988490501341863d61,
  0x549440d05204498005060914a4c512800b4a04250831558445561215584055613145848516111458405161,
  0x11341844925313498e09812826046098130260480981216408c4d221806044310310c4104018100e48c03924,
  0x18251da29c2081314a10c6180514209462825882096208b4a0625080114a44512828460421181204604c4905,
  0xb824201a11164a0c4d08200684001a1211604245810116046096738259c20d6618159420ce408338c21525,
  0x409684625a1089684425a100968520da1306718819c6403685605a1181685205a140168484d65380684601a1,
  0x82704c09c1202704c4962112588e01c1180704a01c1080704c01c1100704801c100070485965016595425a1,
  0x8704c19c1286704219c1206705a11c1284705211c1084705811c1204705011c1004704e09c1282704609c1,
  0x10c70400d0520c704231c100c705829c1085109229c108a705029c1285108c21c1208704621c1088704421c1,
  0x210705241c1410704241c1010704e39c130e704c4a261128186350510e704239c100e7048152530c704631c1,
  0x1094a5451c1114705051c1014705c49c1312705449c1112705849c1212705049c1012705a41c1610704a41c1,
  0x28078461d66091788801e1212599c59c1616704e058728161d459c1416704459c1016705c51c131470403d28,
  0x3784034c2282784609e1082784809e1581784605e1481784205e111342005928401784005e1380784601e1,
  0x13595015e1205784015e1684784a11e108c715811e120478560de148378460de108378540de140378440de1,
  0x509785025e1189784225e120b8a4025e121459805166308784821e1188784221e1108784021e1485784215e1,
  0x116595a2de148b78582de128b78482de1114598c516660a784829e148a784229e140a784029e1589785225e1,
  0x40a718441ee080804420a2491785045e1409688245e1011785a41e1610784a41e1210785241e1410784c5965,
  0x18680441a0108680401a01085804016010848040298278069ce09e718382c00e0118280420a0118e824041ee,
  0x25942320100c80422e0100b804a118c00a80462601089804426011088040220118780441e0108780401e01,
  0x11380404e0100359404a010918040460109080404201088788021e200c50843a0118d8044360108d80403601,
  0x18e8a440a21002885a21ee090714a21ee30630820203280884418c210088445e015816aca2deb28278c45201,
  0x28588421621205884016212848842122108a6080122138069c609e71838ac20e2b382884a0a2118288420a21,
  0x208884a09061088840222118788441e2108788401e2138688461a2130688441a2128688421a2120688401a21,
  0x20c8844096528b88422e2120b88402e2128a88482a2120463002a2118988422621109884e2221288884c2221,
  0x290884842210908840422128e88483a2110e8846362110d8842362100d884401663005986322110c884a3221,
  0x8368c209e30887284522131388444e2121388404e2110159844a2121288440d652918848462109188404621,
  0x61088104238210860842082108c0842380108600422801082004221788445e211816ac22deb2857ac601eb,
  0xb1088284208a1080284231210884842012108c204208c108620421081080204208710801c4228610881842,
  0x15108a444221110804442090108040423141084504208f1080504218e1084384208e1080384228b10882c42,
  0x106188218620061882106200418860862082188600620801884006231710845c42017108c544211510885442,
  0x1618845062014188240620101886386210e1880386210c1882306200c1882286200a1886206210818802062,
  0x8a2080288218820842082008208418820062082108200420860882082208408821802082008210020845862,
  0x81288e00a200c48ca00a2080288800a211620805882114208050820902080408218e2084388200e20823082,
  0xb288224a2109288024a230c4a1a11c8284720814a2284288210a218328820ca2382288a08a2082288604a2,
  0x18330820cc2103308e08c228230803124082308c08c208c4a4604c2380308200c2291288a2ca20134a082ca2,
  0x280388200e230038863cc228b30822cc220b30802cc2189308424c2009308a14c2085308014c2284308210c2,
  0x50338840ce22114908452300f41003d03302388408e2005820012092058a081229501388404e2380388600e2,
  0x485394818e2085395a14e2605389409c7284389009c700271d810e2404388010e2009290024a3009310024c3,
  0x40d388234e200d388a2ce208b38882ce200b38941ce210738921ce208738901ce2007388c18e2484398a18e2,
  0x302714011c510340800d02282408209023024088090200071440502001408a0102080408c0102200409234e2,
  0x188408c323020c4944321018740841d023864086190230640841902286408a1502085409811c500481881226,
  0x8238c2350238c408200a328230ca310228b40882d0200b408829023018b44060d189408859c800940882102,
  0x40a720029c821340804d02291408845020114082410201040863d0208f40803d0218e4082390200e40863502,
  0x205894405223804886012228048880a2a3004884012231740885d0211740805d023154084550221540805502,
  0x20548801522102718009c62044880112218348820d22103488e092228248860922082488c092210248801605,
  0x189488425220094888212218848842122008488219c23008bc4020f3064884192230c8c481922404718011c6,
  0x18f48821105285418219621064108392218e488200a42823102352228c488a2d2208b48882d2200b48822922,
  0x31748885d2211748805d222164884592201648805522291488215070914886150729048884122090488208e4,
  0x8a50802942188508421420085084194220228c808a408450801142182508209421025086014208050840142,
  0x403390a01620805888310320c41045942016508459480165202414208a520639421885202214810c50823142,
  0x1885882216200858861d6210758821d6200281080a2420288ca196210358800d623025888096208158900ce3,
  0x10d5882356238c588c316210c588a316201241484d06013498010c6003294814c5189588c55681155a082162,
  0x2125880496229158884562011588841620905880416218f58823d6200f5888396218e5882396200e58863562,
  0x805146094631758863d6811758843d683165888596220b4a0a4529009420851280044984050621358804d62,
  0x31341884d2611241404925308608821821886084218208251d20ce448338c2112630c410c310310e48cc0982,
  0x180688a01a2080688401a2213420001a22114a4a2d28089421a41c2090608041820035984056530259c82982,
  0x30c714431c520c714031c558368920da208368842947581688605a2481688205a2501689005a2085614e01a2,
  0x6709a11c2284709211c2084709811c2382708609c2082708c09c2380708601c2280708201c2300708801c2,
  0x60a7080214748a709029c200a708c21c2208708621c2088708421c20087082412530670843525286708819c2,
  0x410708241c2010708c39c220e708639c210e708239c200e708e31c230c708431c228c708831c208c708031c2,
  0x20459d851c2514708451c2414708051c271270843d28512709849c2212709049c2012709841c2210709241c2,
  0x1788e01e2180788a01e2080788c01e220078821186716709859c2316709459c2416708459c2016709c51c2,
  0x8378804d0840378885928003788e09e2282788209e200a51d605e2181789205e2081789405e2101789005e2,
  0x108789a15e2485788a15e2085789815e2284618815e2204619a11e20847886294700451d60de248378860de2,
  0x40b788a2de208b78882de200b789829e220a789625e2489789425e2409788625e2089788425e2009788621e2,
  0x8280840a0218180820602380398602023004144114708a51ca45e2011788219c62867188158548b788a1585,
  0x109808026021888084220208061421a020068082160230341c2120200480860e0208380840e0200380860a02,
  0x1080840e0b68069c23e0278279c43a02410714041c508c8080320208b80802e0208a80802a0218980822602,
  0x288860622081888e0222080888809061008882218a11780845a025016ac4520200872920da309180804602,
  0x8588840d07005888a12220848888122200488860e2208388840e22003888e0a2228288820a2230288840a22,
  0x8a88802a221898882262210988802622200614a22222088886222210888860986106888a1a22206888a1622,
  0x1038aca01a758279c4214808252083a2210e888229c628c8888322228b88822e2220b88802e2228a88882a22,
  0x21688845a222057ad22deb2148884522211388884e2221178ca462221188824622011888a422221088804222,
  0x220c6008308020c4008301018c2206300818c2186300618c2086300218c6006308018c4006331788805e22,
  0x21028d005ad20828c220a300828c20ca300328c000a301020c4308300c20c2208300820c2188300620c20883,
  0x10638c218e300638c808e300238c600e308038c400e300d30c218c300630c20cc300330c808c300230c600c3,
  0x840c6190310640c2190308340c00d0328240c2090320240c2010310040c0010348938d024e308938c024e3,
  0x248ca090408048c4012321040c0410330e40c8390310e40c0390310d40c0350308940c0250320840c22103,
  0x30c48c4312320c48c2252300948ca212320848c2212300848c2192300648c20d0800348c2010408248c80923,
  0x10c50c0314308850c0214310650c2194300650c2094300250c6014308050c4014321048c0412310d48c03523,
  0x30c58c4316320c58c0316318658c4196308658c20d6300358ca096308258c8096308058c4016300058cc04e7,
  0x18841c2192728260c20983405394810e628649c2210710f58c03d6330e58c8396310e58c0396310d58c03563,
  0x10070c001c348968d025a308968c025a3106728601a308068ca2d6700068c045831075a02014808860c61964,
  0x30c70c431c320c70c031c320870c221c300870c419c308670c019c328270c209c320270c009c318070c201c3,
  0x8378d00de300378c809e318078c201e320b59c001e361070c8156741070c041c330e70c4252710e70c039c3,
  0x380c20a0310080d045e301178d841e321078d225e340978c225e300978ca21e320878c221e300878d20de3,
  0x10088c0460301080c43a0310d80c0360300c80c2260300980ca190800880c61a0310680c21a0300680c20e03,
  0x2068a02262300988ca222320888c2190800888c61a2310688c21a2300688c20e2300388ca0a2308288c00a23,
  0x8621001884082210008841002108462301188c8422301088c83a2310e88c4362300d88cc322310c88c83223,
  0x631020cc4003310808c4002310840a46007b4820a4088290020a408329000ca40002900408408821002084,
  0x34108090410041000104489391024e4089390024e4086390018e4202390008e4100390034c4106310218c4,
  0x2104100410430e4108390410e4100390410d41003504089410025042084102210400841061904086410a1129,
  0x8949002524288490821240884900212410649021924006490a1528003490a09240824908092400249040124,
  0x8851002144106510219440065102094400251060144100510841240104904352400d490c312410c49083124,
  0x30c5904316420c5900316408659020d64003590a09640825908096408059040164000590404e710c51003144,
  0x649ca098408261080984005395810e620649c0210710f59003d6430e5908396410e5900396410d59003564,
  0x80710401c4000710645ee409690225a4009690019ca180690201a408b59c001a40116106356918252442107,
  0x30e710c252710e710039c430c710431c420c710031c4208710219c4006710a09c4082710809c4002710601c4,
  0x208790221e400879120de408379100de4003790809e4180790201e400b59c001e461071001567410710041c4,
  0x10681021a0400681020e0400381020a04100811045e4610790841e4410791225e4409790225e4009790a21e4,
  0x3890a0a2408289000a241008900460401081043a0410d81003604006820032040898100260400881061a04,
  0x10d8900362430c8904322420c89022624009890a2224208890a212800889061a2410689021a2400689020e24,
  0x302394408e5200394000e5084314810c5004314800c5002294604a5101294800a52118900462421089004224,
  0x10d4142350528c894432051808140022500441403a2810e8202118c1014148596b200415234e508d394814e5,
  0x21049404125012898c312510c494e0a260828188158b3165ac0112500149460125200495241e5403695041e5,
  0x83594a096508259400565300594801650905140414510c5142314500c5142114500451440945000514a4125,
  0x3695605a5181695405a5401694e01a518069442d27100694001a518451c8458820b624045883175a485568,
  0x684715211c5084715011c5382714609c5082714409c5002714e01c5180714a01c5080714c01c520071520da5,
  0x1794e01e5300794801e5716715459c518941c059c5712715449c5112715849c5212715049c5012715841c5,
  0x183795051c620b49d00de500b49c00de5107418a09e5182794209e5202794009e5181795405e5101795005e5,
  0x61079461d06210794241e5010795215e5083698215e5403699a11e5284795811e5204795011e558379520de5,
  0x18d8144360508d8140360500c81421605084814801c618281440a05181814429c71018140060508081421d06,
  0x28289460a251028946062518a71c40625001894e0225180894a022510089520daa013814431cb38941c04205,
  0x12894a42252108940422510d8942362500d894e322530c8940322528589421625005894a122508489481225,
  0x180398c00e6100398a14c6205318014c6102318008c6380318c00c6100318209ea2117a844e25213894c4a25,
  0x165ac00d06382418c090630e8a0e3a282004180010648739821ce6404398c08e6202398408e6002399604e6,
  0x34986092608249880926102498009263004984012638641861906286418219062054180150608562c0118c,
  0x28a4988292608a4980292610749801d263064984192608289800a262064980192628562c815261165ac40d26,
  0x8159800566280598201662005980016600a5184194608651801946084518011461025180094618051840146,
  0x30261880986091620a2d890155a045d69386598619660085202394918359840d66382598a096630259880966,
  0x302718809c6380718201c6300718001c6181699005a6080698c250720941c001a608451ca458808b624e0986,
  0x312719449c6112719849c6212719049c6012719a11c6484718211c6604718811c6382718a09c6182718209c6,
  0x3799605e6181799205e60817984250700941d005e6001798e01e6180798a01e620079881169014719c49c6,
  0x48a798229e640a798029e6485798215e6405798815e6005799a11e6284799811e620479820de640379840de6,
  0x10781821e0600781861a06086818216060058182120600a71c20e0610381800e061828182020660a798829e6,
  0x8a71c20e2610389800e2628289860a2620289840a26080828402262827a844e0600c72c04a0600a819029c7,
  0x10789821e26007898e1a2618689841a2628689821a26006898a162608589881626005898a122608489801226,
  0x68039ca00e770039cc00e750039c20daa31389844e26213898231cb11289884a2628a89882a2600a899229c7,
  0x50339d80ce740339c40ce720339c00ce770239d408e710239d008e700239ce04e718139ca04e708139de00e7,
  0x30241c8090730041c4010720041c0010778939ce24e728939cc24e720939c024e728739d414e710539dc0ce7,
  0x28641c2190730541c8150710541c0150738441ca110718441c211070835ac00d6b38241ca090718241c20907,
  0x30a41c8290728941c2250730841c8210738741c61d0730741c41d0728741c21d0738641c6190730641c41907,
  0x10349c80d2718249c2092730249c8092710249c0092730049c4012738b41ca2d0718b41c22d0730b41c82d07,
  0x10849c0212730749c41d2730649c419271035ac4152700549cc118720461c62d6710b59ce2d6730b59cc0d27,
  0x28b49c62d2708b49ce292728a49c6292708a49ce252718949ca252738849ca212730849c841ca18849c22127,
  0x28259c2096720259ca056708159ca016708059c6214708851c4214710651c4094700251c6014708051c40147,
  0x8559cc156710559ce116728459c6116708459cc116738359c60d6728359c20d6730359c40d6720359c00d67,
  0x1095a423d6800f5a0e1d6718759cc1d6710759ce196718659cc196710659c2414900a520e156728559c61567,
  0x58069d201a760069c801a740069cc098720261c451290144a48512918a59c4296728959c2256720959c02567,
  0x8071dc01c750071c401c760071d001c700071d605a738169c605a748169ca05a708169d005a720169c005a7,
  0x38271da09c728271d609c718271d209c708271dc09c730271d809c720271de01c758071c601c768071d201c7,
  0x48671c219c760671d019c700671de11c738471ca11c758471c611c708471dc11c760471cc11c720471de09c7,
  0x70871cc21c760871c821c758871c621c748871c221c750871c421c740871c021c770671d419c710671da19c7,
  0x179de01e738079d601e768079ca01e748079d801e720079d001e770a71d829c730a71c829c758a71d429c7,
  0x60479cc11e720479da09e728279d209e708279dc09e730279d809e720279d605e718179d205e708179d005e7,
  0x58579d215e728579c615e708579d815e750579d015e720579c415e700579de11e768479ce11e728479dc11e7,
  0x18081c2020710081dc29e760a79cc29e720a79d629e748a79c629e708a79d429e740a79c429e700a79da15e7,
  0x8781c01e0710681c21a0700681c6160710581d605a83807a020e0700381c60a0708281c6060708181c40607,
  0x30189c4062708782c4360c08089cc022710089c62e0710b81d225ab2887ac2260700981c4220700881c41e07,
  0x857a060da94857a060e2728389c40e2720389ce0a2728289c60a2708289c40a2700289c20e0808182420627,
  0x8789c81e2700789cc1a2710689ca1a2708689c81a2700689ca162718589c8162710589c605a81807a020da9,
  0x1836b1229eb18989ca262710989c8262738889ca222730889c8222710889c0222738789cc1e2710789ca1e27,
  0x2420605080814204050838042060108280420c010828b89c62e2720b89c42e271896ac621eb0896ac221eb,
  0x18c420a310808c420c310810c42021d0800742081908006420a15080854208150810342000d0830242040908,
  0x91420045080904200410818f42043d0808f42003d0818e4204390808e4200390818d4202350810d420e3108,
  0x1034a0e09282824a0609280824a0c09281024a0405280014a0201283004a0401282004a00012829142084508,
  0x1074a021d283864a0619283064a0419282864a0215282054a0015282844a0211282044a0011281834a020d28,
  0xd4a04312828c4a08312808c4a00312828a4a08292808a4a0029282084a0621280884a0421280084a061d28,
  0x914a0045282904a0841280904a00412818f4a023d2838e4a0c392828e4a08392818e4a04392810d4a023528,
  0x106520219480845200114818252040948100520001483134a044d282134a0449282124a0049282914a084528,
  0x1805a0a01680805a0c0168112520049480905200414818e5204394808e5200394810c5202314800c52061948,
  0x2055a0211682045a0011680835a040d680035a0209683025a0809681025a0009681815a0205681015a0e0168,
  0x3885a0a21683085a0821681885a0221680875a001d683065a0419682865a0219682065a0019682855a021568,
  0x10e5a02396800e5a06356810d5a02356838c5a0c316818c5a04316828c5a0231681895a0225681095a002568,
  0x165a0c51682145a0451680145a0c4d681135a084d680135a0c49681125a0849680125a0c396820e5a063968,
  0x202620221690085a4e0188180620a0188080620c0188200620c5d682175a045d680175a0c59682165a045968,
  0x1875a4a2d8808b62082d8800b620c4d691135a4e19693065a46196928562021588205620811880165a4c0988,
  0x4896a1025a81896a0225a81836a020da84036a000da85016a1005a83806a0601a81006a0001a808452441d69,
  0x6721211c8084721811c8404720609c8082720c09c8202720409c8380720601c8280720201c8300720801c8,
  0xc721a29c860a721229c808a720e21c8308720621c8088720e19c8186720c19c8106720a19c8086720819c8,
  0x12721841c8210720241c8010720c39c820e720639c810e720239c800e720c31c810c720a31c820c720231c8,
  0x316720459c8016721c51c8614721451c8114721051c8014721c49c8312721449c8112721849c8212721049c8,
  0x4037a000de81827a0209e82027a0009e85817a0605e85017a0405e84017a0005e83007a0801e8716721859c8,
  0x1887a0221e86857a0a15e86057a0815e84847a0211e86047a0811e84047a0011e85837a120de81837a020de8,
  0xb7a1a29e828a7a1829e820a7a1229e85897a1225e85097a1025e81897a0225e81097a0025e82887a0821e8,
  0x180820202086917a1845e84917a1045e82917a0845e82107a1241e84107a0241e80107a122de840b7a022de8,
  0x10c82022e0800b82022a0818882061e0810782021e080868202160800482040e081028202060810182000608,
  0x1158200560801482004e08112820246080118200420818f82043e0808f82003e0800e8204360808d82003608,
  0x1038a021a0b2828a0c0a281028a0206281018a0006283808a0602282808a0202281008a00022868a7ac45a08,
  0xa8a0a22281888a0422281878a041e280878a061a281068a0a1a282858a0216280058a0a12282048a001228,
  0xf8a0a3a2820e8a043a2810d8a02362800d8a04322828c8a08322828b8a022e2820b8a002e2828a8a022a28,
  0x2148a0452281138a084e281128a084a282918a0846280918a0046282908a0842280108a063e2810f8a023e28,
  0x2044a4011291824a4209293024a4409290024a4405293004a4401292168a045a283158a0456282158a005628,
  0x894a4e21292884a4c21291884a4221291084a421d290074a4a19290864a4819290064a4815290054a421129,
  0x2904a4241290104a4a392910e4a42392900e4a4a2d2908b4a482d2900b4a4a292920a4a42292900a4a462529,
  0xc5242294900a52462149088524421491065242194900652401149082524409490025246014908052440149,
  0x825a4c09692025a4205691015a4005692805a4201693005a4401692005a4001691125246314910c52423149,
  0x2085a421d692865a4219692855a421569214724a11690845a460d690835a440d690035a4e09692825a460969,
  0x38e5a4c396928e5a46396910e5a42396910d5a42356900d5a4c316918c5a44316920c5a42316900c5a4c2169,
  0x1155a4855690155a4c51692145a4451690145a484d690135a4c49691125a4849690125a463d6910f5a423d69,
  0x9062482189005624a118908462481189382624a0989182624c098920262440189000624c59692165a4c5569,
  0x4036a5605a91816a5205a9182731005a910e72ce01a91806a4a01a90806a4801a90006a48458909162404589,
  0x182724209c9302724809c9380724601c9280724201c9300724401c9000725425a94096a4625a90896a4025a9,
  0x308724821c9188724221c9306724a19c9086724819c9684724a11c9484724211c9604724811c9382724a09c9,
  0x10724e39c930e724639c910e724239c900e724c31c918c724431c920c724231c900c725829c948a724229c9,
  0x114725051c9014725c49c9312725449c9112725849c9212725049c9012725a41c9610725241c9410724241c9,
  0x17a4e01e91807a4a01e90807a4801e90007a5c59c9616725459c9416724459c9016725c51c9314725451c9,
  0x6047a4811e95837a520de91837a420de95037a500de91037a400de92027a5605e91817a5205e90817a5005e9,
  0x897a4425e90097a4821e91887a4221e91087a4021e96857a5215e92857a4215e96057a5015e92057a4015e9,
  0x18e72ca2de908b7a482de9102731829e920a7a5229e908a7a5029e900a7a5625e94897a5425e94097a4625e9,
  0x382460a0908282440609080825245e94117a5a41e96107a4a41e92107a5241e94107a5a2de948b7a582de9,
  0x89824426091088240220910782421e0900782441a0908682401a090858240160908482460e0908382440e09,
  0x1382404a09091824046090908240420910e8246360910d8242360900d8242320900c82422e0900a82462609,
  0x1038a400e293828a4a0a291828a420a291028a400a291018a44022911782445a09016824a29eb11482444e09,
  0x78a4c1a291068a4a1a290868a481a290068a4a16290858a4816290058a4a12290848a4012291838a420e29,
  0x8b8a402e2928a8a482a2900a8a4626290898a4426293888a4a22293088a4822291088a4022291078a421e29,
  0x2908a4842290908a40422928e8a483a2910e8a46362910d8a42362900d8a46322910c8a4a322920c8a4a2e29,
  0x3168a485a291168a405a292148a4452293138a444e292138a404e291128a484a292918a4846290918a404629,
  0x2025a82016a1005a80016a0885280214a0865280194a0825280094a1805282014a100528c5e292178a445e29,
  0xf5a8c396a20e5a84396a00e5a84356a00d5a88316a00c5a86196a1065a82196a0835a800d6a2825a82096a,
  0x2007b5025aa0896a8025aa4036a8601aa0806a8001aa0116280418a2086280218a2826282098a20262843d6a,
  0x30e728439ca00e728c31ca10c728831ca00c728821ca086728a09ca082728809ca002728601ca080728401ca,
  0x97a8a21ea2087a8221ea0087a920dea0837a900dea0037a8809ea1807a8201ea0007a9841ca410728041ca,
  0x10682821a0a00682820e0a00382820a0a100829045ea0117a9841ea2107a9041ea086739225ea4097a8225ea,
  0x838a800e2a2828a820a2a0028a84022a0118280420a10e8284360a00d8280320a0898280260a00882861a0a,
  0x10e8a84362a00d8a8c322a10c8a88322a00c8a82262a0098a8a222a2088a80222a1868a841a2a0868a801a2a,
  0x2865ac2196b2065ac0196b1815ac2056b1015ace016b2805ac2016b3005ac8462a0118a88422a0108a883a2a,
  0x135ac6356b08d5ac4356b1895ac2256b1095ac0256b3885aca216b3085ac8216b1885ac2216b0875ac01d6b,
  0x20262c4098b00262c8556b0155ac63d6b10f5ac23d6b00f5ac6396b10e5ac2396b00e5acc4d6b1135ac84d6b,
  0x21062c2418b01062ca298b20a62c2298b38862ca218b30862c8218b18862c2118b00462c6098b08262cc098b,
  0x836ad40dab4036ac40dab0036ad005ab3806ac601ab3006ac401ab2006ac001ab29162c8458b09162c0458b,
  0x672d211cb08472d811cb40472c609cb08272cc09cb20272c409cb28072c201cb30072c801cb4096ac60dab,
  0x20a72d229cb08a72ce21cb28872cc21cb20872c621cb08872ce19cb18672cc19cb10672ca19cb08672c819cb,
  0x11272d049cb01272d841cb21072c241cb01072cc39cb20e72c239cb00e72ce31cb30c72da29cb28a72d829cb,
  0x61672cc59cb21672c459cb01672dc51cb31472d851cb21472d451cb11472d051cb01472dc49cb31272d449cb,
  0x1827ac209eb3027ac809eb1027ac009eb5817ac605eb5017ac405eb4017ac005eb3807acc01eb2007adc59cb,
  0x857ad815eb4847ac211eb6047ac811eb4047ac011eb5837ad20deb1837ac20deb5037ad00deb1037ac00deb,
  0x40b7ac82deb00b7ad829eb20a7ad625eb4897ad425eb4097ac625eb0897ac425eb0097ac821eb6857ad215eb,
  0x10182c0060b18082c2020b10082c0020b6917ad845eb4917ad045eb2917ac845eb4907ad041eb0907ac041eb,
  0xe82c4320b08b82c02e0b08a82c4260b00982c6220b10782c2160b00582c0120b08382c40a0b18182c2060b,
  0x11782c05e0b11682c4560b01582c0520b11282c2460b01182c2420b01082c63e0b10f82c23e0b00f82c23a0b,
  0x3828aca0a2b3028ac40a2b1818ac2062b1018ac0062b3808ac6022b2808ac2022b3008ac4022b2008ac0022b,
  0x8a8ac02a2b1098ac0262b2888ac6222b1088ac41e2b1068aca162b0858ac8162b0058aca122b2048ac0122b,
  0x18f8ac43e2b08f8ac03e2b28e8ac83a2b18e8ac43a2b10c8aca322b20c8aca2e2b08b8ac82e2b00b8aca2a2b,
  0x3158ac4562b2158ac0562b2148ac4522b1128ac84a2b2918ac8462b0918ac0462b2908ac8422b0908ac0422b,
  0x82730c09cc180730201cc30073120dac4036b0205ac4016b0201ac0006b085e2b1178ac05e2b2168ac45a2b,
  0x612730849cc012731041cc090730e31cc30c730631cc28c730831cc08c730a11cc084731811cc382730a09cc,
  0x837b100dec0037b0a09ec2027b0205ec1017b1005ec0017b0201ec2007b0859cc416730459cc016731c49cc,
  0x383020a0c0028306020c4907b0241ec6857b1215ec2857b1815ec2057b1211ec4047b160dec4837b060dec,
  0x2028b040a2c1808b0a022c1008b045a0c0138300420c08d8302320c0858302120c00483060e0c08383040e0c,
  0x8d8b0a322c08c8b0a162c0858b00162c2848b02122c2048b00122c1838b020e2c1038b000e2c2828b060a2c,
  0x1816b5405ad1016b4005ad7806b4e01ad7006b5801ad4006b485a2c1168b044e2c2138b0a422c2108b00422c,
  0x780734e01cd580734601cd680734a01cd480734201cd700735401cd100735801cd400734001cd7816b4e05ad,
  0x7b5c49cd512734449cd612735049cd092734049cd784735611cd484734611cd084735411cd104734011cd,
  0x1047b4011ed5817b4e05ed1817b4c05ed2017b5e01ed3807b5a19ce1807b5c01ed3007b5401ed1007b5001ed,
  0x818340060d1808342020d000835e11ed6847b4e11ed2847b5611ed4847b4611ed0847b5811ed2047b5011ed,
  0x1018b48062d0018b4e022d1808b4a022d0808b4c022d2008b40022d11283424a0d0128346120d1048346060d,
  0x700739801ce3928b4c4a2d1128b4a4a2d2128b424a2d0128b4a122d1848b44122d3818b46062d2818b42062d,
  0x406738019ce782738e09ce582738609ce482738209ce702739809ce780739601ce180739a01ce480738201ce,
  0x788739a21ce708738a31ce608738231ce588738621ce488738221ce508738421ce408738021ce786739219ce,
  0x490739441ce190738241ce110738041ce78e739a39ce58e738639ce50e738439ce48e738239ce40e738039ce,
  0x1807b9a01ee2807b9201ee0807b9c01ee3007b9401ee1007b9801ee2007b9001ee0007b9e41ce690739641ce,
  0x7827b8e09ee6827b8a09ee5827b8609ee4827b8209ee7027b9809ee2027b9009ee0027b9e01ee3807b9601ee,
  0x5087b9021ee7837b960dee6837b920dee3837b860dee2837b820dee7037b980dee4037b8c0dee2037b800dee,
  0x7097b9425ee6097b9025ee3897b8625ee2897b8225ee3097b8425ee2097b8025ee6087b8821ee5887b9221ee,
  0x5117b9045ee3917b8c45ee1117b8045ee6107b8841ee5907b9441ee4107b8641ee7897b9625ee6897b9225ee,
  0x883821a0e00683860e0e08383840e0e18283820a0e10283800a0e1808382020e100839e45ee7117b9845ee,
  0x10f83803e0e18e83843a0e00e8382360e00d8382320e00c8386260e0898384260e0098386220e0888384220e,
  0x28b8e022e1808b8a022e0808b8c022e1008b80022e1918382460e1118380460e1908384420e01083863e0e,
  0x2868b881a2e3838b860e2e2838b820e2e3038b840e2e0038b8e0a2e2828b860a2e0828b8c0a2e2028b840a2e,
  0x1898b8a262e0898b8c262e1098b88262e0098b8e222e2888b8c222e2088b86222e0888b84222e0088b841a2e,
  0x20f8b803e2e38e8b8c3a2e28e8b883a2e18e8b843a2e00e8b84362e28d8b88362e10c8b8a322e20c8b8e262e,
  0x1918b82462e1118b80462e3908b8a422e3108b88422e1908b84422e0108b8e3e2e18f8b8c3e2e10f8b823e2e,
  0x7017bcc05ef1017bd805ef2017bc005ef7807bce01ef7007bcc01ef6007bc801ef3918b8a462e3118b88462e,
  0x6047bc811ef2037bc00def7827bce09ef5827bc609ef4827bc209ef6027bc809ef4027bc009ef3817bc605ef,
  0x107bd615ef1857bc215ef7837bd60def6837bd20def3837bc60def2837bc20def7047bcc11ef6037bd00def,
  0x10283c6060f08183c4060f00183c6020f08083c0020f7907bce41ef2907bd641ef4907bc641ef0907bd041ef,
  0x10d83c2360f00d83c4320f08c83c0320f18583c2160f10583c0160f18483c2120f10483c0120f08383c60a0f,
  0x2008bc0022f11683c64e0f11383c24e0f01383c64a0f11283c24a0f01283c6420f09083c4420f01083c6360f,
  0x2828bc60a2f1028bce062f1818bca062f0818bcc062f1018bc8062f0018bce022f1808bca022f0808bc4022f,
  0x1858bc2162f3058bc8162f1058bc0162f3848bca122f1848bc2122f3048bc8122f1048bc0122f1838bc40e2f,
  0x18d8bcc362f10d8bca362f08d8bc8362f00d8bce322f30c8bc4322f28c8bc8322f08c8bc0322f3858bca162f,
  0x3128bc64a2f1128bca4a2f2128bc24a2f0128bce422f2908bcc422f2108bc6422f0908bc4422f0108bce362f,
  0x848400121008284060210100840a5a2f2168bce4e2f3138bc64e2f1138bca4e2f2138bc24e2f0138bce4a2f,
  0x1158400461001084043a1000b84022a1000a84044a100128400321018784021e1000784041a1000684021610,
  0x878c001e301068c001a300858c0016302848c0212302048c0012300838c000e302828c020a300028c005e10,
  0x10c8c08323000c8c022e3000b8c0a2a3020a8c022a3000a8c0226300098c0a22302088c0022301878c041e30,
  0x178c085a300168c044e300138c0c4a301128c084a300128c0846300118c0842300108c043a3010d8c003630,
  0x858c4816310058c4a12310848c4812310048c4e0a311828c420a311028c400a311808c4a02311008c485e30,
  0x128c4e323118c8c4a323108c8c44323120c8c4032311878c421e310078c4e1a312868c441a310068c4a1631,
  0x2908c4242310108c4a3a3110e8c4a2e3108b8c482e3100b8c4a2a3120a8c422a3100a8c4c4a311128c484a31,
  0xc5e311178c405e311158c4856312918c4846310918c404631]

/-- packed form of `clL4` -/
private noncomputable def clT4 : ℕ := jn 352 clL4

/-- the entries of a row, from blocks of 11 entries -/
private noncomputable def u4 (k : ℕ) (l : List ℕ) : List ℕ := unp 30 k (jn 330 l)

/-- pairs of orbits: indices, first cell, number of cells -/
private def prs4 : OrbitPairs := [
  (0, 0, 0, 26), (0, 1, 26, 72), (1, 1, 98, 120), (0, 2, 218, 72), (1, 2, 290, 120),
  (2, 2, 410, 120), (0, 3, 530, 26), (1, 3, 556, 36), (2, 3, 592, 36), (3, 3, 628, 26),
  (0, 4, 654, 26), (1, 4, 680, 36), (2, 4, 716, 36), (3, 4, 752, 26), (4, 4, 778, 26),
  (0, 5, 804, 72), (1, 5, 876, 120), (2, 5, 996, 120), (3, 5, 1116, 72), (4, 5, 1188, 72),
  (5, 5, 1260, 120), (0, 6, 1380, 72), (1, 6, 1452, 120), (2, 6, 1572, 120), (3, 6, 1692, 72),
  (4, 6, 1764, 72), (5, 6, 1836, 120), (6, 6, 1956, 120), (0, 7, 2076, 96), (1, 7, 2172, 192),
  (2, 7, 2364, 192), (3, 7, 2556, 96), (4, 7, 2652, 96), (5, 7, 2748, 192), (6, 7, 2940, 192),
  (7, 7, 3132, 384), (0, 8, 3516, 72), (1, 8, 3588, 120), (2, 8, 3708, 120), (3, 8, 3828, 72),
  (4, 8, 3900, 72), (5, 8, 3972, 120), (6, 8, 4092, 120), (7, 8, 4212, 192), (8, 8, 4404, 120),
  (0, 9, 4524, 72), (1, 9, 4596, 120), (2, 9, 4716, 120), (3, 9, 4836, 72), (4, 9, 4908, 72),
  (5, 9, 4980, 120), (6, 9, 5100, 120), (7, 9, 5220, 192), (8, 9, 5412, 120), (9, 9, 5532, 120),
  (0, 10, 5652, 26), (1, 10, 5678, 36), (2, 10, 5714, 36), (3, 10, 5750, 26), (4, 10, 5776, 26),
  (5, 10, 5802, 36), (6, 10, 5838, 36), (7, 10, 5874, 48), (8, 10, 5922, 36), (9, 10, 5958, 36),
  (10, 10, 5994, 26), (0, 11, 6020, 72), (1, 11, 6092, 120), (2, 11, 6212, 120),
  (3, 11, 6332, 72), (4, 11, 6404, 72), (5, 11, 6476, 120), (6, 11, 6596, 120),
  (7, 11, 6716, 192), (8, 11, 6908, 120), (9, 11, 7028, 120), (10, 11, 7148, 72),
  (11, 11, 7220, 120), (0, 12, 7340, 72), (1, 12, 7412, 120), (2, 12, 7532, 120),
  (3, 12, 7652, 72), (4, 12, 7724, 72), (5, 12, 7796, 120), (6, 12, 7916, 120),
  (7, 12, 8036, 192), (8, 12, 8228, 120), (9, 12, 8348, 120), (10, 12, 8468, 72),
  (11, 12, 8540, 120), (12, 12, 8660, 120), (0, 13, 8780, 96), (1, 13, 8876, 192),
  (2, 13, 9068, 192), (3, 13, 9260, 96), (4, 13, 9356, 96), (5, 13, 9452, 192),
  (6, 13, 9644, 192), (7, 13, 9836, 384), (8, 13, 10220, 192), (9, 13, 10412, 192),
  (10, 13, 10604, 96), (11, 13, 10700, 192), (12, 13, 10892, 192), (13, 13, 11084, 384),
  (0, 14, 11468, 96), (1, 14, 11564, 192), (2, 14, 11756, 192), (3, 14, 11948, 96),
  (4, 14, 12044, 96), (5, 14, 12140, 192), (6, 14, 12332, 192), (7, 14, 12524, 384),
  (8, 14, 12908, 192), (9, 14, 13100, 192), (10, 14, 13292, 96), (11, 14, 13388, 192),
  (12, 14, 13580, 192), (13, 14, 13772, 384), (14, 14, 14156, 384), (0, 15, 14540, 96),
  (1, 15, 14636, 192), (2, 15, 14828, 192), (3, 15, 15020, 96), (4, 15, 15116, 96),
  (5, 15, 15212, 192), (6, 15, 15404, 192), (7, 15, 15596, 384), (8, 15, 15980, 192),
  (9, 15, 16172, 192), (10, 15, 16364, 96), (11, 15, 16460, 192), (12, 15, 16652, 192),
  (13, 15, 16844, 384), (14, 15, 17228, 384), (15, 15, 17612, 384), (0, 16, 17996, 72),
  (1, 16, 18068, 120), (2, 16, 18188, 120), (3, 16, 18308, 72), (4, 16, 18380, 72),
  (5, 16, 18452, 120), (6, 16, 18572, 120), (7, 16, 18692, 192), (8, 16, 18884, 120),
  (9, 16, 19004, 120), (10, 16, 19124, 72), (11, 16, 19196, 120), (12, 16, 19316, 120),
  (13, 16, 19436, 192), (14, 16, 19628, 192), (15, 16, 19820, 192), (16, 16, 20012, 120),
  (0, 17, 20132, 72), (1, 17, 20204, 120), (2, 17, 20324, 120), (3, 17, 20444, 72),
  (4, 17, 20516, 72), (5, 17, 20588, 120), (6, 17, 20708, 120), (7, 17, 20828, 192),
  (8, 17, 21020, 120), (9, 17, 21140, 120), (10, 17, 21260, 72), (11, 17, 21332, 120),
  (12, 17, 21452, 120), (13, 17, 21572, 192), (14, 17, 21764, 192), (15, 17, 21956, 192),
  (16, 17, 22148, 120), (17, 17, 22268, 120)]

/-- block 0 of the certificate -/
private noncomputable def bl4_0 : Blk := ⟨0,
    [(0, 0), (0, 6), (0, 1), (0, 16), (0, 7), (0, 22), (0, 17), (0, 23)], 128, 256,
    [[⟨0, 0, u4 1 [0x2a2a7ddb]⟩, ⟨2, 0, u4 2 [0x80bdaafe51908a9]⟩], [⟨0, 0, u4 3
    [0x20f623977ed59b4dfd014db]⟩, ⟨2, 0, u4 4 [0x836dffa5ff43abd808876ce032f3d3]⟩, ⟨3, 0, u4 5
    [0x20cdb0b47e0e018a020606b7f75f78e011e889]⟩], [⟨0, 0, u4 6
    [0x86cb7e2602cbf89806638ba0c30d2d7e36f801fdf730d]⟩, ⟨2, 0, u4 7
    [0x2140d4997eb428c5fc9b62f7f40d48a0160a8c815e8b25f79c4c1]⟩, ⟨3, 0, u4 8
    [0x865a1c220017d2b7bca478e00385a27f871d19faae81b8020af7a04bb4db]⟩], [⟨0, 0, u4 9
    [0x203ea110808b23ea01a1b0e803d76aa008c39d80161b1a022a29080424585fd2be56]⟩, ⟨2, 0, u4 10
    [0x81029f81fc98c5f805dfeda00f179e806a563200983e680133d61febf4e77f8d5c99fe4f1b3]⟩], [⟨0, 0, u4
    11 [0x205d5576806dbb85fd8b3da7fe914be02dbc3880446d45fb6d87d7fd34ea601963af7fe0e68a019939d]⟩,
    ⟨2, 0, u4 12
    [0x1ffd97ba802dbf4e011666c7fe07a5dfd1eeef80476f16009c8cb805dba65ff06d787fd7c2c602dc474,
    0x2049b688]⟩], [⟨0, 0, u4 13
    [0x209e9b5d7f4f9ace012866d7c843af1f0d338283e5fd9e017335883233e72025e6467d486b21fb9da67,
    0x849489421a8b380]⟩, ⟨2, 0, u4 14
    [0x1fe8634b80a5a2e1fec2c2780aa136a032bedf7f6348b1ff657757f511af9ff753e680753915fe60e3f,
    0x201f1f827ee5f54df98a6e3]⟩], [⟨0, 0, u4 15
    [0x1ff9b61f80c473d1fadad32800fae45fdbdbed800e23420018ac47f7c874e03c8cb27ea109c5f8fd86b,
    0x80e7f64e00f52aa80327f61fe3f0f5]⟩, ⟨2, 0, u4 16
    [0x1fd5fbda811b5939f1cd7cd82dd8c69ff7cd767f46a0f5fa7bd667d759316058c8317cb80bddfb76bcf,
    0x20379cf68125fee6025cb3080c8fc75fe912c4]⟩], [⟨0, 0, u4 17
    [0x1fb8456280f2fb2df63211c7fb7e469f1eeeea7fdd63060adb2fa7ff71d5a030c4c87d17a9e5e22d570,
    0x812d4ecdff8502f8066265a00230d880f0cfee038deab]⟩, ⟨2, 0, u4 18
    [0x20b00c25805b3b1201985d7829bd2c1eb3ce3482d6e97a075738b802afdaa0d5d06a7dbf8dfa0712f36,
    0x202e6f6e80274ae9faa9faf7f374905fe16e847fd26011fb64748]⟩, ⟨3, 0, u4 19
    [0x1f50bed581d61f49fcbacc57e3562161761c8b7e1afc7df9e7c9680463c5a011c5207f7e8a99ffd6251,
    0x80f55159fe9d0b27edd422a08b259081af3a1e039bd16825d8eae076e02e]⟩], [⟨0, 0, u4 20
    [0x202b6e278428a01604b96e681f7ca95fabaf0c810074e5f760a4b8067907df2f7d957e5a7481fee1302,
    0x20af69cb808e1a35fcd2bf27e658b8605c59c980e8e08602f285382ebcebe10fd117]⟩, ⟨2, 0, u4 21
    [0x1ff10f877f3b2bd5fa86ed07fe2ed5a0738cc27fbdaad5f4f316081545511ee594c2819ceb91f5ed4c0,
    0x807753d9fb6838481128dd202ece358073d522005e6fd7f813f41fe1b5ab80a805da02179ce]⟩, ⟨3, 0, u4 22
    [0x206396207ff9be9a009135e7e9afdc9f5b69ee80a28365fcc5da17d7cb812061d3bb7f115251fab5955,
    0x202b3820801f17b1f997697802f394a017fb75813edb91fb4d0ef7e99ce11fc3838b802f95ee079b3c0]⟩], [⟨0,
    0, u4 23
    [0x1fa7235f81334ed2025036b82013769fa66f7f7fb63f6a01f3e7780da2b3e00c14a17ed04815edb4a34,
    0x2010a4037f8ab6d9fd55a5d7f330f16002ce1e8021fd1a0052aee80b43b8e02459078114db42022c14e,
    0x200cac88]⟩, ⟨2, 0, u4 24
    [0x1fc4fa2a81bc1a75f9b0b1d7faac6360638ed980a04dc5fd6ba927fde35da00c42787e9ded3a0252fcc,
    0x1fcb253d80792016079acda80ff96c1fd2aaac7ee341ea05aa1f7812bd25a020aee580e1b8b5fca85be,
    0x80243451feed635]⟩, ⟨3, 0, u4 25
    [0x1fe8379580315d29ff192897fa63685fd13d70820f7d8609dfce27ef81f95ff67a92801bb851fcf960c,
    0x201369c77fb720d1fb1e3077f0831ba021ff0b80eeb90dfb3a8ff7f959f71ff9f8cb7eee350df723b07,
    0x200499c87ffad8ae007f96e]⟩], [⟨0, 0, u4 26
    [0x1fe94fda804beb39ff0d17b801140ae00875d77feb44aa010d74d7feff581fd5412d7fca0eb5fc2d5aa,
    0x1ff303787ff5521a000151380599c3a00d8fdc7fbd7ea200b17208031486600358bb807b815a00e3954,
    0x800a116dffb74147ffefbae006f78f]⟩, ⟨2, 0, u4 27
    [0x2015ed228007d7ea030690f800ad11dff5b4c28030c1d1fe895a78048d04e003793780555c96018e06a,
    0x200e2ce3801519a9fffc8218033daadfffb1c1805cc9e5ff4225e7f7e3ba5feb80748020be3e02ac868,
    0x20037ec68001064e002fb3d7ff9c0a5ff96c2b]⟩], [⟨0, 0, u4 28
    [0x203b70107fd537c20039281822b5c1a02f9e707f1d3245fd9cd667fea8fce084d34f804c054dfa12442,
    0x2009a0b280aec8c1fd4bf18817fcb6e000b0f17edcde6e014fb297f2ade91fc9ca0a7eea9f2dfcf2b24,
    0x8014f331ffd89de80006809ffb2c3c8006c4c1ff3fb08]⟩, ⟨2, 0, u4 29
    [0x1ffb01dd819d563a0131d0a7fd9702e03073887fdb2bde08298477dd466160570cb57f51d08202ac4a8,
    0x1ffccbdf8078bed207fcbb780974681fe4afaf7f00a56a00f36a87fb3034dfedf8a27fc072aa037ea01,
    0x20024ba280132619ffe1ba97ffdd48dfff24ad7ffac565ff64cfa]⟩, ⟨3, 0, u4 30
    [0x1fdf27a980154a61fb232788363f5e204308337d2f64d9fad7fe181101a2e036a2997f9a5201fe55cd6,
    0x20414bf57fd546f9fa946a17ef3b5ba0072a8281e0d61dff626987ff3c245ffefc3e8013146a02ea278,
    0x8006d5a2000be328013b91200031fb7ff1d126001cdf67fd8d0ae00c92ef]⟩], [⟨0, 0, u4 31
    [0x1fe0fc6c81d538b9fe912817e451b65fe96f08816a4b7606a5bdf808bb6b2010192e7fbcc40205d220f,
    0x1fdd098b7f69ecaa0045d817f95b9ee00cd90280282281ff5f887810d653e02225f87ee63325f572d29,
    0x20015da67ffb24f5fff10ce7ff4f2120008409801515d5ff9f6ee8000a51e0119c86]⟩, ⟨2, 0, u4 32
    [0x1ff41bdd816ee6e9fabead87ed56b69fb1f351808b17be03b11cf7ff8aaea05300e47e605ffe005648d,
    0x1fdcc02c7fa87869ffd3ad17fc09f7e00e469e80288aee00e329f810ad78e01a7d3a7fef2881fb664af,
    0x80080cd60008e2b800105b9fff3c7c7fe8080e007825e8006f25a00649ce800d0e51ff5033b]⟩], [⟨0, 0, u4 33
    [0x1fcc16687f46a8fa007765b7f36e13600d2931805873ee00dda797fa8b979fc55a307fff8ce60094ded,
    0x1fc73d4f7f5cb106000c07e8119f6de03fd1fa8095b4f5ffc8d3080a7029dffb2fc780cc9095fd5d15d,
    0x2004e0a4800443aa000c0617ff9646dffd22387fc7a662011ecd4803a5149ff836bf7fe4beb6006af1b]⟩], [⟨0,
    0, u4 34
    [0x202a8aca81cdbf92006290f7f4154d9fafab8b7e461cc9fde238f80205c19ff50dfc808a6bbe00dea47,
    0x202983798033c409fff198a7ffdb119fd04a837fa9fa8dff7df6f7f2fe549fe466537ea4805a01a1b1b,
    0x1ffed1817fffced9fffb7cb80020966000290b800c0c1dffdaa457ff41fb600661ce80084995ff014e8,
    0x2000f503]⟩, ⟨2, 0, u4 35
    [0x200da09c803281f5ff4428d8000544600b7e7e80d796fa0006391801f088a002a08c7f9a840600ad97b,
    0x1ff95ae28035999a0004fb47fde3d96015f4bd80156d5a00cffc7804527620087657806f69220066fef,
    0x1ffda2dd7ffdf8a5ffff5798002236e001a58480172385ff9f4257ff0c7a5ffd019d800144a200be9d9,
    0x8001cb69fff1bb5]⟩], [⟨0, 0, u4 36
    [0x1ffb17d0811120ce02d2d4a8130609e053bed181f668e5fec142d804dab9df8b226380f69445fc248b8,
    0x201ca5b27fd5861a009dddb7f3304cdff605f67fd2cd29fff4b1b7fdc6116015f4357f7186a1fdfb9ef,
    0x1ffffce77ffd269200093a78000c26a0009f8c8002c1c9ffedcf17ff4578a005f5f77ff8fe2a00285a9,
    0x2000c5cf7fff1e420000eee]⟩, ⟨2, 0, u4 37
    [0x202692037f66e7a602b57757facd179feb6f7e7fa8a4a1fe7f6bb805f61fe0081d90803cb53601e9b83,
    0x1ff66fdb805e65edff635e7802e8329feee9e77feec9d1ff2d7387f7689bdfeb7323809bbdda05ae4f1,
    0x1ffffc6e8001dbb9fff219280003285fffcf848006b9d9ffb1b427ff766edffe353b801c7425ffd2723,
    0x80036b95fff992e7ffe6c45fffdc7e]⟩], [⟨0, 0, u4 38
    [0x2062e02c808dd04205353147feb34a5fe33950803606ba0457b9a8004da11fbc991a8069c3ba017c0b0,
    0x1fef3bad7ffedd5203c06e78062140e0060ece7f84992dff89d027fd42865ff5ad4180becd16033282c,
    0x200004028000c522000066b7fff358a00008fa7ffbd18200187df80069081fffc1c87ffca1a5ffea303,
    0x20006fea7ffee5f2000674880009806000703c]⟩, ⟨2, 0, u4 39
    [0x1f902a527f93df59fea1d557f3d600602c3d767fe0fbf601de99c8093775df9cd3ac80935629fe503f3,
    0x201d05097fef7bb1f9da06980396c8600d976680798c4e010349d7fc4e2b9ff35a33800c91ce02e9b19,
    0x200000047fffb352000616b8003b385fff139e7ffc41360036b4e7ffc1dfa002e7597ff626b5ffd59e0,
    0x800731bdfff71ea7fff5a260000ecd800196f9ffede32]⟩, ⟨3, 0, u4 40
    [0x2001538a8089bfc60038cee7fd265bdfda3d207fd2054dfdc02de803bda9a0976ec97f72cc61ff05111,
    0x1fe6a7eb7fee8b2202667d68047efda00aef8480450ce9ff01dd4800cffe5ff9f3147f7459c5fb3d744,
    0x1ffffa0a80011af1ffff45a7ffbc59600052c47ffbe2760002377800e1829ffa9ec1800125160051c71,
    0x200080b97ffa37e6000b9b88000834dfff693c800082da000cc84]⟩], [⟨0, 0, u4 41
    [0x1feeb588806565da0036a7780313135fea599c7fb87209fe7bf857f7164e6008f2ef7fa5ab1a028354e,
    0x2004d4d680620a7e00f2d1480a6a16dffafffa7e8beb520154d437f8689d5ff0b9ca802eb86a05025c8,
    0x1fff87938002f6ddffef0867fff15520000dd080049f05ffe43347ff666fe00454dc800ec3bdff07cda,
    0x8001a51a00018888000dd3dfffc5ef80003fa5fff889e80003705fff8f3b]⟩, ⟨2, 0, u4 42
    [0x2018ccbd809476b5fdc0d8a80ab9089fe69120804265ce03644ac8012f531fe4d4837fc1f461fe90cd4,
    0x1ffd0cd37fc44bc1ff5bab87f6b3605ffd104280f28509ff6f7e480920b2e01455da7f8f2cb9fabc903,
    0x1fff8ff67ffcb3ea0009c288001e01a00045c4800419b9ffc75e180002a79ffb39ba7ffd93a6010b765,
    0x200071a87fff536e00002877fff35120001e9e7ffeeaf20005d2a7fffad2e000671d]⟩, ⟨3, 0, u4 43
    [0x201f46078033f2c1ff8b3f27f7eaf7201a3ec78014d3e5fc62c49806b441e02fb6a37ff088edfd8139e,
    0x2010c408800da2e1ffaf5307fabbe05ff5cc4280562a09ffba91a7fe67a71fff3a3f801c365e0247710,
    0x1fff900c7ffe87020001ae0800093d600051d7800431b9ffeacd37ff41e26003a65c80010955ffd21dd,
    0x800165c5ffff2fa80005c85fffe8427fffef7a00019767fff9f39ffffa907fffddba00009f1]⟩]]⟩

/-- block 1 of the certificate -/
private noncomputable def bl4_1 : Blk := ⟨0,
    [(0, 0), (0, 6), (0, 1), (1, 16), (0, 7), (1, 22), (1, 17), (1, 23)], 0, 256,
    [[⟨0, 0, u4 1 [0x27a24f4c]⟩, ⟨2, 0, u4 2 [0xb06f221a115fa5d]⟩], [⟨0, 0, u4 3
    [0x2178d7828024cc85f41f821]⟩, ⟨2, 0, u4 4 [0x83fd73b60a3df287f58bb45fbad051]⟩, ⟨3, 0, u4 5
    [0x2146efdb7ff98d55fd343367f368705fe856ae]⟩], [⟨0, 0, u4 6
    [0x892ac281fc06e9f80a0ac4a046d4468206dc4dfdb4e2e]⟩, ⟨2, 0, u4 7
    [0x21f2912b7fb055d60b28e907f39f8a20741a9981945fb5faa0fb3]⟩, ⟨3, 0, u4 8
    [0x87cc1bd6058c0688145d78dff157e98140d96600c275a83b9decdf4dee76]⟩], [⟨0, 0, u4 9
    [0x204826ab8006dff202937837fbde3f6014bae3800c51ddfe44aa4802163e5fd20d1f]⟩, ⟨2, 0, u4 10
    [0x811afcddfd8f7a67f5c9fbdfe117fa7fdd9c39fe355757f4aa14200d735f7e498f59ff172d2]⟩], [⟨0, 0, u4
    11 [0x20517ca37fa9cdfa00ae41980a208ca03c6a317fdd811603dfce2800445ddff73986800a505dfd64c5a]⟩,
    ⟨2, 0, u4 12
    [0x200933fb80815051fe4f13b7f33fdbdfcf4ee18036c0c9fc649ed8021507a00d53fc7eea196200d9165,
    0x208fed11]⟩], [⟨0, 0, u4 13
    [0x21201f457e8c45fe0c6575c82729b19ebd26887e955229f9e54cb81064ecdff9b6a67d7610c9efcf6d9,
    0x84693ad206bf6bf]⟩, ⟨2, 0, u4 14
    [0x1fbc953d8219d841f11571384bdf175fab6d7079f99755f74eef3844f829df90c5d981538915e685a06,
    0x22023a00794f6a0df2d8d8f]⟩], [⟨0, 0, u4 15
    [0x20459a807e13d51dfda377b7999aa21ffa9b6f81abbcae0b8bf1b7da2b2d9f89a0ff84f63ca5f92e496,
    0x85d3d8420085d0f80741e3605837c9]⟩, ⟨2, 0, u4 16
    [0x1fe4d2cc81335fc601275c67ebd993dfee25a08118d0be04efb0e7fdd2b2dfe1eacd7de170ea054bd32,
    0x20c733db7e9d47adfea1f737d7e879600746ec]⟩], [⟨2, 0, u4 17
    [0x203e63557d329ae9fd4274c7fe86e61feeb846818cb862047b4ec7f5829da0752429783cb9d603eeddc,
    0x837a9305ffcd4eb800b1a820408ed97f735271f867fe8]⟩], [⟨0, 0, u4 18
    [0x1f4bdbb37fb32385fdae6037f17ac29fc8ed0b819e759dfaf8ffd818ad289f274aef7c1b7819fba3d4c,
    0x20cd06ff80375ecdf8434847f10114e145604c80c5964e09a6b56]⟩, ⟨2, 0, u4 19
    [0x1fddf4e181874c91effe7f981017481ec72bbb803a599e16b78e37d7322b1f7ea9a080a09141f98e04a,
    0x8179110df44505f830e4ae6009ca2d7ee8d90a01c94fb7de3cb55fc4d6ad]⟩, ⟨3, 0, u4 20
    [0x201e8ae880312ef60bd51a480129829fdf870f81417589f4287df8538b9edf4ce54e7ee2a31dfc6aa8b,
    0x20317c857fc03d16024bb377b7a855a032325981551829fd96681810016160782a2f]⟩], [⟨0, 0, u4 21
    [0x201a52d97f056be208966627fa4bae203b01d47df23159fb264027f0af8b9f6e6ed57ee9be91f975011,
    0x8150eec200517188047627e0dc2e8c7fc9840dfc3458e80042391f64c4fd7f394836025ccc4]⟩, ⟨2, 0, u4 22
    [0x1fa64fc380b418e1faa2e0c7f79d455ff4677182ac7d2a0287c46803948f1fabebd081159cd9fadba4b,
    0x200f832e7ebbc481f95cb357f534cd2040902e7f49856a057e7868088cccdfc9bc037d988561fb310b4]⟩, ⟨3, 0,
    u4 23 [0x1f6b8c547f9e31cdfe84575826462d604f53b87f1ed071fde56c37ff4134e04c14a07cf28895fa37c08,
    0x1fffd31e7e3b5dee0005c227eccd121fa9dc7c7eaf8065fa1548680385052029724382b2edd9fd2526c,
    0x200487a1]⟩], [⟨0, 0, u4 24
    [0x1fc5db447f7cdac1ff32bc28099418e00ef1138028b559fe835cb7f7743d204c9d627fc79bc601efa68,
    0x20015a888064c3c5ffadf928011e8ba0264dc37fd7934a01f97958010a02200397557fa67691ff94a5b,
    0x80070ea5ffe20b7]⟩, ⟨2, 0, u4 25
    [0x202256ca7f7e5fd202ab56f7f96e895fda2ba0800c5ac1fe9c97380ade1da002236b7fc2c50200aa164,
    0x2003722c7f5809e1ff708bd800a47e5ff2698d7f6ed695fae357d800b34ce008226980d268ba00856af,
    0x2001b2997fffb5e60031b25]⟩], [⟨0, 0, u4 26
    [0x1f8249267ec8c02e05f271b7e052d19f7cc6d180edfb09fcb32707f04ca2e0732f1180c79665f4dcf1d,
    0x20013b177efceb19ffd128c7fdf358dff8927d806d9c59fc5c82a816e6651ff16cc77f78e641feff2d9,
    0x800e6d85ffef57580056d12004fb3f]⟩, ⟨2, 0, u4 27
    [0x1f9641e37e15379601939397e12f46e01390f28166c255f7260bd81a2068a0d910f382167b12035d614,
    0x200178e27e69c311febc41d7edb4fd5fc4ac058106f36a0030c2a7f7b559a0496f4f8160f441ffd4285,
    0x20019ca48001d8de0008aeb7fffc55a0030105]⟩, ⟨3, 0, u4 28
    [0x1f9c4a417ffc32d5fa1e75b814e9555fce648b80f7cb3dffddb627f2f9c55f74368b8221fe35f6357c1,
    0x200d64a17dd5839df8d55e67d35d5ba035e9b07e077211fc2d8837f817a25f95dc7f835b07bdfd75e27,
    0x80099eb1ffdf5b07ffe5d3dffeb7a67ffd990dfff7304]⟩], [⟨0, 0, u4 29
    [0x20a11a4b7f46aa1a03257a37d646ee5f7f7f9f7fd7c83e0106453832a651204e3a667f492b5dfe75356,
    0x1fff91747faaa98200b6bdf7f4679e600df9877ef74752057f111815ef196010fc7c81010fa9ff2ad27,
    0x200102247fff6521ffedd8a7fffe91dfffb4827ffedefa0008367]⟩, ⟨2, 0, u4 30
    [0x20f0b5597fc285fdfe9430980823255fb734f0818323a9fd10196804a3af9f580ed87e31b441fdd3a7d,
    0x200f050e7e3c8299fb31f5a7eb0f155fa7642f7eb1fbce0bf1dd180351479f4cda137e06845dfc69842,
    0x8009d56dfffc54980002346000618f7fed881e002475d7ffa4dae003bc40]⟩], [⟨0, 0, u4 31
    [0x1f9fc0617f352f8a015656b8129ac1209491e07f255dbdf393ad87ff639cdffc2e7c823a90bdf73532c,
    0x2008076580dc93b9f8c714c7f0f2f09f52a44c7e13d242035ead77e7127e20a4f6b97dc00049fa3c062,
    0x20051fb7800ab2b1ffdada88002b26dfffddb87feb900200188d3800844f5ff2f9cd]⟩], [⟨0, 0, u4 32
    [0x1fe128cf7fc6393e02a80567f8aa37e024da3f7dbeba3601f2d9f7f2e848a01c429180662c51fdbb6bf,
    0x20051e72803db9f5fcd369e7f881db5fd66eed7f1e9e6a062ddbd7fb6c63a047334c80abeff1ff0dcf3,
    0x80033d4a00180aa80048e7dffed3ae80004bb9fff99e27ff82b65ffff7c58005fcf5ff9374b]⟩, ⟨2, 0, u4 33
    [0x1faa298e7f3bce45ff619068087d0adfe071747e12175e038a3857e9b95aa0414f90804657fe02d63bd,
    0x200735dd7fc2adb5fb9bf617f68f54dfb7366f7ff77b6a091e7ab7f512899f88253d801fea0a01abe02,
    0x2000c22f8001c14e0018bd980053da9fff7ac27ffe881a00057c47ff4de8e00051a38006e9d5ffb1950]⟩], [⟨0,
    0, u4 34
    [0x2007590480b519b9fb388167efd6e19ff318e77f8bc805fd395007f768fc1ffe0dca80b3de5e025a0c0,
    0x1ff8393580d8f6be043e77e80379481fe25fbf7e7feca5ffbeba57fee2f7e00051fb81812a79fe02438,
    0x1fffdf5f7ffc8b5dfff33bc7ffcaff9fff8935800030d5fff8e308000169e000abee8001b0adffe6910,
    0x2001733e]⟩, ⟨2, 0, u4 35
    [0x1fc66346812d0c0a04652c580833c6604a7850809045b20421536813aff8a014ca35805f685a02c42dc,
    0x2004a7117f0e85d1ffc1c6f7f95a4ee00d3f807df004760529c387cde948dfb50a0a804bded1fac92e1,
    0x200077097ffeb271fffed04800077b5fff495680001169fffba457fff9ace00218237ffd8a2e0028744,
    0x800414820016255]⟩], [⟨0, 0, u4 36
    [0x1fe0be1d80a5893a021fed081a8d541ffad2547fd567ddfc4eb748070bb7dfef27d780932f5600318c7,
    0x1ffb27f380e9c2b600d0a41803a3285fb2c2ca800358a20363a8980a2bbadf9fd89380b296fe06606d8,
    0x1fff978680018e560003b9b7ffdd7f2000220a80014df1fff809e80000839ffea85980034429ffafb7e,
    0x200078687ffe41b5ffeaf52]⟩, ⟨2, 0, u4 37
    [0x1fa9917b809a5ab601aea0b7fbd8269fe39003806525edfd404fe7ff4300200da5827ee6a47dfeaeac5,
    0x1fff8fdc801bbb1dff220b27fb8f215f8b6a2c7f44c186029b91781ec5691f9faa6f80d02205fa40ba2,
    0x1ffff3928003cbda000a8177fff847200039bf80034925ffef9e77fff445dfff5dea80036975ffbb3c6,
    0x80035512000963b800050b9ffe8767]⟩, ⟨3, 0, u4 38
    [0x1fe7b0f97ed76ef600b37817e47ceaa011bef0817281e5fa6776e808370f5ff5c5457f6372fe01d76bd,
    0x20017ab07f7e24edfdfbaba7ee83fbdfc774177f844ac604c6e8081ca56be0322cbb7fdd2acdfdd5a02,
    0x200070d6800446a60010b3e7fffa7ea0004a738001d765fffc2a97fff2429ffe8f0580005b2dffc51e7,
    0x2000fb0b7ffdeb3a00009438003f69a00024ec]⟩], [⟨0, 0, u4 39
    [0x202233f37fee68ca018135d7fa0262a0256317801d81b1f9c052980125605ffa2448814e07aa0048db4,
    0x1ff9efc080dd59460255bc6805b2eb5fdaa7887f16e862028f7ce7fb07399ffadbe280b286a9fb5ba4c,
    0x20001dcf7fffa4e600022d27ffbc11e00015b27ffbe97600088418001c045fffd7067ffef0adffc93b1,
    0x8002367e00072f77fffc665fffa6bd8003beba0011adc]⟩, ⟨2, 0, u4 40
    [0x1fc5725180ea0379fb19d7d7edf9bfa0321ccf7f6bf1a1ff6644f80de9339fef684d7f7da3a9feb755f,
    0x1ff9eb8b802da0d202d9a6c7fdd47a205dbb907f589c3a00c7f497f636cb5fef4d0880be2561ff9aa23,
    0x200027c07fff9f75ffe7fe17ffb90a20008dcc7ffc2c6a00080b38007c26dffebb917ffb4936000eb5c,
    0x200040ee80015401fffc5a57ffee875fff6bb88002965e001521a]⟩, ⟨3, 0, u4 41
    [0x1fe722768054ce4a00bc0dd80859111facb0f67faa5151fe72b46806974c5ff3b3d47f91316204b715e,
    0x1ffe818280513f5e011715f8039b409ff9a6e27fd2c0ee0144bb480a1ded9ffe3ffb7fdc1d55fe2d41e,
    0x1ffffa808000d75dfff73d87ffdc4aa000409a8000c901fff7fa980033fb5fffa6c38003c91dfff34ea,
    0x8000b2e5fffbc418000ee1dffff8dd800009060004f5380003ea9fff9467]⟩]]⟩

/-- block 2 of the certificate -/
private noncomputable def bl4_2 : Blk := ⟨0,
    [(0, 0), (1, 6), (1, 1), (1, 16), (0, 7), (0, 22), (0, 17), (1, 23)], 0, 256,
    [[⟨2, 0, u4 1 [0x2a3308b7]⟩], [⟨0, 0, u4 2 [0x844c0835fdaf944]⟩, ⟨2, 0, u4 3
    [0x219aa54d80e52c69fe7a391]⟩, ⟨3, 0, u4 4 [0x84b6ac9e04546997fa09f5df4c3d6d]⟩], [⟨0, 0, u4 5
    [0x21e4dfb280e29ab2059154a803844de0b947d5]⟩, ⟨2, 0, u4 6
    [0x877c7df5f6bcc997de336edffee9dc7d08740df763a76]⟩, ⟨3, 0, u4 7
    [0x21aafb80801e9d29f2c36f27fc28f59feb46af7ea2e099e8ac89a]⟩], [⟨2, 0, u4 8
    [0x8186ded9fbb5104801ac259fef20077f67c74dff6a40d7f65e281fcc18f2]⟩], [⟨2, 0, u4 9
    [0x20709f848162b60e0045b0680801c19fbda5e97f23fb99fda126d7ff15a9dfbe79f4]⟩], [⟨2, 0, u4 10
    [0x8b36174a0563b707fc87fdde971d19838bb035e8e740b828a6459f78bca489178e19f9b84af]⟩], [⟨0, 0, u4
    11 [0x216ba87a7e44522df0d1fa2806f09a9f16c4c77e1c8af600c6f0e7ddef1f60944f437e4ce7b204f97c5]⟩],
    [⟨2, 0, u4 12
    [0x2044c20a7eee0099fbdbcc57e01d2ee0985c628024d98614487ca80dc4fa9f759eaa80897905e2e56f8,
    0x211ea08c]⟩], [⟨0, 0, u4 13
    [0x1fbeb2967f40eabe0d1824f7e8af9e1f8ec1e37e841f7e0dd4e84806cfce1f400e1480419989fc1a2a3,
    0x8329713df93b35c]⟩, ⟨2, 0, u4 14
    [0x208703067ee10259fb132ad80a4307207ddd598399b5ba010302d84296cf5fa6b21382d1f0b5f9465c2,
    0x21447c337f4add7209f9ea9]⟩, ⟨3, 0, u4 15
    [0x1ff41f3d80b9c0be011f7187fb73fddfd3f53f7fb82cfdf364a017dd13b0e11c47417d7aca95fc39ae5,
    0x82c8770e01badff7f31fa220870b27]⟩], [⟨0, 0, u4 16
    [0x206676ca80134ed1fdbd9968005a46a015af7280575dbe098bd8e7ea7d07602fd813815862ea02cde5a,
    0x2075431b7fa1a8fe1366f03817205edfdd2857]⟩, ⟨2, 0, u4 17
    [0x1f5afffb7ebf4789fa8902381f2f72605a5a1d8114847e0493fa07f7ae09a038b9108059af0dfa4852b,
    0x80b9e7d9fe087647dac409a05b64b27eac3a7dfbe9511]⟩, ⟨3, 0, u4 18
    [0x205cbffb7fc57bb5fa3423f7e6d3d99fa70af0804832d20951fea7e7c887e0308c1a7dc86d6df854ee2,
    0x20045b3d7e640cfa07c180f8336a359fbe883780ad8eb1fd141b8]⟩], [⟨2, 0, u4 19
    [0x203f99bd7f7506c604f69de7ea2ff7e028b4af7fde9b9e00d624080465e1a02991b4804e674dff242c8,
    0x801b388600127117f29148600cfe5c80481d81ff1dfb77fc2ba7200dd3c8]⟩], [⟨0, 0, u4 20
    [0x1f4534967f5a2b29fc644b980feabba0698f7880bb3526075fe697f892ffdfe0fcff7de0b875fc2e206,
    0x2002e7be7ff2982a003e56a7f8bee820896f8e812eaa6205baafa7f8a6faa039a4d1]⟩, ⟨2, 0, u4 21
    [0x201dc4c88125325202da2d17f5ca7fa03364b77f8b69ae01b9f807d5f030e06c90298055d99602aca33,
    0x800734a9fffe4a6800987de001d8397f69b88a0672afa8027e941ff5ed6980c34e8a0069bd5]⟩, ⟨3, 0, u4 22
    [0x20a392297f6780d1f9f780981559051fd6f3767e5c19a5fc5888380270329f12c6a67f9b6b1a05f9b4a,
    0x2002cec37ffb47720020d62800bc5b600279347f71c7d60b192db7e585561ff4914b80efdf5602a5b4d]⟩], [⟨2,
    0, u4 23
    [0x205abcc57cf2f5e5fc4da3b807728e6088340f8220a181ffa1a43826341e607cdd727e5605ba037ad9a,
    0x1ffc03d77ff0435dff66a9d7fc7194e001b8c380add709f3438627ed2fb2deff0de3810ea3e1f8a684c,
    0x200671b5]⟩], [], [⟨2, 0, u4 24
    [0x1fb188857d3df8c6004f3b87e8d0de9fbad4b27f5941b1fdbb12a7f2d24f20248f337f8c0f1e074be77,
    0x2002ce10800ddbde007b5848029f705ffb5c047f710cce0464dc382723545ffd78e87da55e51ff0651e,
    0x800cbfadff92975]⟩], [⟨2, 0, u4 25
    [0x1fae349f7ebfd751ffa75fc7fdb72c9fb57dd47eb86c8a05bb71d812fdde60373d477de59b3600229f2,
    0x200304a1801f11d200ad6d580733989ffa46677f6ece0e02c08727d766485ff825467dc334da0c06ac5,
    0x20031dc980086b91ff64d76]⟩], [⟨0, 0, u4 26
    [0x200e599c7dcae9b200d9588814c268df8d4c48810ef0e1ff9390b82d66085febaee980168fc5f9eb4df,
    0x200e858c80437702027dc5d81235fadfd1945880d4650a054eda87f7f6e7600b40137ede75f1f9a4f2d,
    0x8028e1ea0077ce280445fb5fd1c0dd]⟩, ⟨2, 0, u4 27
    [0x1f9bf9fb7f83e0ce08d63287f43b0d9fd2615b7d5048fa01e1e4180656d91fef2912805a3cfa045ef38,
    0x1fff429a7ffee091fff5cd17fef668dfff770b80e981b9ff09b147f1512d208035c080f31cc9f91b812,
    0x20016b747ffe2565ffeeb847ffc9d0a00176f8]⟩, ⟨3, 0, u4 28
    [0x1fe852aa7dd9c0c200bf4387ed2c8b1f63b2757dfa6b7dfd381ae80d45dd9fe038327eec8bda02bdb55,
    0x1ffaf4e67fdf98adff351887fa3c41a009a59f80994975f99157e8005abbe01bfa7681fc2cfdfcf9908,
    0x8006ec35fffc58d7ffadc69ffd4aae7ff03bae00cd532]⟩], [⟨0, 0, u4 29
    [0x1fe5e2187f4249cdfc7f08080e615d6027210d7f870a6dffe98db7fd4913e03ec9237fd024d5f8b9f48,
    0x20034467800b3612008f85b80286bb9ff3f8d480f5ab2a0075da67fd66825fd91bac80922dee061cf57,
    0x2001b7b27fff5421fff79468009834e0025d6d800ebc6dff54e47]⟩, ⟨2, 0, u4 30
    [0x1fe178d17f0f9f3600969a37ee060a1fd59ce17fbcd27e029947d8073f191fd7f717804da21a0098670,
    0x200269a480056852006d74f802fc729ff67069809a5359ff51e417fa9c3ea02a21ef810b2ab608391f5,
    0x80023c2e0017f2780017409fffa9bc80079c120018b74800c36d5ff743cf]⟩, ⟨3, 0, u4 31
    [0x1fec86c580ca4c3e00145f87f544ed201f675f7f1cf8d201468ea80024bc200cc1bb7d6adea5ff5ac6c,
    0x20010a9a8007c8c6000df9f80248dd5ffaf6e280451229fe39d5c7e163c31fa4127b7fcb9f3dfc825aa,
    0x2000bc717ffee459fff34a37ffe5a1e000295f7ffff826001d1af80045989ffcd776]⟩]]⟩

/-- block 3 of the certificate -/
private noncomputable def bl4_3 : Blk := ⟨0,
    [(0, 0), (1, 6), (1, 9), (0, 15), (0, 3), (0, 16), (1, 13), (1, 22), (1, 10), (1, 17),
    (1, 18), (0, 20), (0, 23), (0, 4), (0, 12), (0, 19), (1, 2), (1, 5), (1, 14), (1, 21), (1, 1),
    (0, 8), (0, 11), (0, 7)], 0, 768,
    [[], [⟨0, 0, u4 1 [0x20f79544]⟩], [⟨0, 0, u4 2 [0x839a370602cf279]⟩], [], [], [], [], [⟨0, 0,
    u4 3 [0x227408e280647039fa2e1cf]⟩], [⟨0, 0, u4 4 [0x849f3359f26549a7fdc7a09f8f90f1]⟩], [⟨0, 0,
    u4 5 [0x200826487d4e71b1fc1face814647720af59b8]⟩], [], [⟨0, 0, u4 6
    [0x801bb70602981697ecce632004402d7e824b85f456f36]⟩], [], [], [], [], [⟨0, 0, u4 7
    [0x2004b0f07ff1b88dfd0aff97e2d4bce073584c7d63cbc1fe79f95]⟩], [⟨0, 0, u4 8
    [0x8012583dff9e93d803b393607e74637f7abee201dbbab7f872fce02e7492]⟩]]⟩

/-- block 4 of the certificate -/
private noncomputable def bl4_4 : Blk := ⟨15,
    [(0, 0), (0, 6), (0, 1), (0, 16), (0, 7), (0, 22), (0, 17), (0, 23)], 128, 256,
    [[], [], [], [], [], [], [], [⟨0, 15, u4 1 [0x2233d983]⟩, ⟨2, 15, u4 2 [0x8b708111ffe17c4]⟩,
    ⟨3, 15, u4 3 [0x213d9bf474a22905f1dd3b1]⟩], [], [], [], [], [], [⟨0, 15, u4 4
    [0x868a3a29f0c65307fb63a6df5b30de]⟩], [⟨0, 15, u4 5
    [0x2157e1ee7dc3908e05a26e680769a35fa6c69b]⟩, ⟨2, 15, u4 6
    [0x80733569fcf02fa8049b4f1fe5c1307fee9075ffe858b]⟩], [⟨0, 15, u4 7
    [0x201b08687ff9d4aa007eda680250c1a0f9043a800ba4ce109a19d]⟩, ⟨2, 15, u4 8
    [0x801671c1fe5d74a8001f7b5fedd47d802621ae0247a197fff9c4202cf5a7]⟩], [], []]⟩

/-- block 5 of the certificate -/
private noncomputable def bl4_5 : Blk := ⟨15,
    [(0, 0), (0, 6), (0, 1), (1, 16), (0, 7), (1, 22), (1, 17), (1, 23)], 0, 256,
    [[], [], [], [], [], [], [], [⟨2, 15, u4 1 [0x22c044b5]⟩], [], [], [], [], [], [⟨0, 15, u4 2
    [0x8db307a5f26bdd1]⟩], [⟨0, 15, u4 3 [0x217abf238168e811fb3f2e6]⟩, ⟨2, 15, u4 4
    [0x828b297206badbf8015dbfa09695c0]⟩], [⟨0, 15, u4 5
    [0x21130f8c7eb3bca202eac807ddebe3a04a3197]⟩, ⟨2, 15, u4 6
    [0x853c42c5f9cb96980ee4e75fb2db75838eedb9eae048b]⟩], [], []]⟩

/-- block 6 of the certificate -/
private noncomputable def bl4_6 : Blk := ⟨15,
    [(0, 0), (1, 6), (1, 1), (1, 16), (0, 7), (0, 22), (0, 17), (1, 23)], 0, 256,
    [[], [], [], [], [], [], [], [⟨2, 15, u4 1 [0x23993c65]⟩], [], [], [], [], [], [], [⟨2, 15, u4
    2 [0x84961c72073a77c]⟩], [⟨2, 15, u4 3 [0x2180f2cb825a6809f34bcf0]⟩], [], []]⟩

/-- block 7 of the certificate -/
private noncomputable def bl4_7 : Blk := ⟨15,
    [(0, 0), (1, 6), (1, 9), (0, 15), (0, 3), (0, 16), (1, 13), (1, 22), (1, 10), (1, 17),
    (1, 18), (0, 20), (0, 23), (0, 4), (0, 12), (0, 19), (1, 2), (1, 5), (1, 14), (1, 21), (1, 1),
    (0, 8), (0, 11), (0, 7)], 0, 768,
    [[], [], [], [], [], [], [], [⟨0, 15, u4 1 [0x237be8be]⟩], [], [], [], [], [], [], [], [], [],
    []]⟩

/-- block 8 of the certificate -/
private noncomputable def bl4_8 : Blk := ⟨8,
    [(0, 0), (1, 6)], 0, 64,
    [[⟨4, 2, u4 1 [0x32604a28]⟩, ⟨18, 1, u4 2 [0xc8c6a1b1d219717]⟩], [⟨1, 4, u4 3
    [0x21e73d407f523231fdf09a5]⟩, ⟨3, 4, u4 4 [0x875d715a07d031f7f720eadfea1346]⟩, ⟨4, 2, u4 5
    [0x21e4fa587f29a379f61e3cd7f7a2389fb1faff]⟩, ⟨5, 2, u4 6
    [0x87556fd607dffbe7f662a01fb34de27ff43cc9f6d83c2]⟩, ⟨13, 4, u4 7
    [0x21a42a3d8047b6060273c5583987dc5f4fa48f8043a6f600fc8eb]⟩, ⟨16, 2, u4 8
    [0x875e05adfddd33a82d44fadff3e1c0804a26ce059179880ffcda60243279]⟩, ⟨18, 1, u4 9
    [0x22297f2d80711b26040fe2680a23205f842c4e81220b59feee17d7f58abedff09b74]⟩, ⟨19, 1, u4 10
    [0x870a75ba08b19a3811235aa00ee26d80d70205fd07a0b80ec71f1ffb208a80145a82005722d]⟩, ⟨22, 1, u4 11
    [0x21b48da9815d5801f6d8e2e8013e97dffaaf727ff3bf120165aae7f79413201af28d80168bb200bb1e8]⟩], [⟨1,
    4, u4 12
    [0x20087cf97f3d220df869c937f115015ff58d3a832a6dee08917ba810978f602138788554178a02f2ed2,
    0x22d898b7]⟩, ⟨3, 4, u4 13
    [0x1ff7326a7d80b4b602c770f7d88ec75fccdffb80694e3a087accc818118c60b58a038302346606c321d,
    0x8cb271ce0d16c40]⟩, ⟨4, 2, u4 14
    [0x1fca4af57f9de35e00002127da05b9dfe8ed937b3f6972078bcde7ddb612a05f59977dc57bb5eb70114,
    0x23544af77f7331e203f6be8]⟩, ⟨5, 2, u4 15
    [0x200f0d207fbab8ba0217aaa7c8fb8f9fc0c75080ffcdb209f1d09804fa9c9f9b48a67de623a5fb0109a,
    0x8ac866aa09f3f037f964ac5fe5f7a3]⟩, ⟨13, 4, u4 16
    [0x1f8eab157fd5daea0328c6d7e0d89b1fc8c6e17e9917ae02653c38068e78a090a89a7f1ea92601f0e44,
    0x22bff44b7f7e5ed5fe6c90884596bf1f51ba96]⟩, ⟨16, 2, u4 17
    [0x1fe9504581112816026a1d182b230b609edac8829319320c77f2b809aeb2df9785fd7ff11a8a1035d5c,
    0x8b30015601bef4c810b9181ef4444f80253575ffd3cd5]⟩, ⟨18, 1, u4 18
    [0x1fdc017a7c736e360228c71810a2175f8127297eda02e9fc438ed7e0f3d39fe5be0e7e6c4e3ded820ee,
    0x2228f5957fe78bf204ab4847e386829f00870c810c0c5df001222]⟩, ⟨19, 1, u4 19
    [0x1faead7580c0b6bdfaac84c7dd41ae603e254b7dffd491fe62a337fae88ee00c29d27fa1710dff79954,
    0x88ae26420ba880c7ea90cbe0b9710a7b38d5f1f5940c381a27e61f850874]⟩, ⟨22, 1, u4 20
    [0x20c676d88120093a039f02f7d08b0ae02f91007d9bf006005a00582ef93d1fd8766d810c750a0c027f5,
    0x2227ada081c4e071fce58fd7d6ce08dfe4bf247e504f7e0183283821ca2b205bacaa]⟩], [⟨4, 2, u4 21
    [0x1ffa38147fcd1f39fe6aca37f96f69dfcd57ec7e29d7edfc277aa7e50ae19ffd6c397fa9d7f9f7fa30f,
    0x83495f01fae3dda7f65756a037908380ead3da00dcd1180de28e1fd4a310805645fe01dffdb]⟩, ⟨18, 1, u4 22
    [0x200ca5408040bb29fd673738068ad12001d9487fa8f5edfe1b9ca7fc174fdffd08157e039985ff2a7e4,
    0x20edeb2b7fb02b3e02d3cbc80556031fde67127fd07755fee1b5a7fdd90b5ff7530b7eaf6f71fd2b240]⟩], [⟨4,
    2, u4 23
    [0x1ff019e57f698df1fcd34af8128ad45fd72d6880aae435fd140a97f7bbeba04194b77f44c5f9fad3670,
    0x202c2ab780ab67d9fd5090b7f873be202f60dc7ff4738e015bafc7fce78d1fe52e51803a01c9ffc8116,
    0x20de070a]⟩, ⟨18, 1, u4 24
    [0x2034111580268df1fe3dedb7f8b65ce01395bf7f5c1ca1fe7985a80161335fd05e587e1318f5fdc6ba1,
    0x20208c11804a83f9fe12a967f72da9dfdb1d4080206c81fb652d77fd090f1ff850e37fcf506604134b5,
    0x8344c959fbcfef0]⟩], [⟨3, 4, u4 25
    [0x20c3253782d3ec79f7ec7c882064af1f89c7527d9cf685f836c3d7d92b5b207d529f7f564f99e1d5b33,
    0x1fc64a977c04c02a06e3e6a861bb12e09bc471771c5b060cea53e787ce0ea0a12d97845a041dfd6f61a,
    0x245a41ef85be3a82132dec3]⟩, ⟨4, 2, u4 26
    [0x1f8a79ec7a6975a5fa6320182758d0200c6980846383d5ec3475a7fba13d1f75c3948c2e0c4e002611d,
    0x1fbc53358284b4e6095193c7ca518fe09252777fa2ce0e0a477ee812b4135f8acad180726cd5f3e032a,
    0x909ad9ca04551f37d3a2d6df9f2f4d]⟩, ⟨5, 2, u4 27
    [0x201192987f4304cdf8d5f4d83a77bce044e7a77ec9f37dfcbebab805760f9fd3673d857a470e022f103,
    0x1fa2f2d07f6256b1f42fd7284439dfdf75720b8321f82a0c154f0819419ee0dd0a7386d14499f83dd16,
    0x2393725e7c759b2e0b0400680cf722e04e08a1]⟩, ⟨16, 2, u4 28
    [0x21174f0483562b51fff3a9079ff63c9fe986a47fa987d9fe004ed8147f04e024529b7a4549d1f98ad3f,
    0x1ffb45917dbf87b6145f5bb7e0ed202098a3c57f310fc60cfc19783ff860e0a3894e83559a5e05c2517,
    0x91269d29f55dc907d6411b20da5eb9832f339208875e9]⟩], [⟨1, 4, u4 29
    [0x1fa793e18052af31ec5f7a48173affdf981a5d7f085ec203e6d547e131581f7cbfaa7ceb95e208e1ff9,
    0x1f8cb2c37e27efa202db1708086ebe5fcc263a7fbc4469fce7458822ec135febbfeb8189eb5604acb6c,
    0x22b21f467c7e6045f54cb3081008e15fd7af7b80649fe9ffe4856]⟩, ⟨3, 4, u4 30
    [0x21773ddc83aed10604812cf7eeefea5fbaf9df7f3f8d1a046567c7b67b636010fe91812a5c4e034012b,
    0x1fd501c97ff06cb9fe0bc2f7ec19471f2d2beb80b123ba081f7ce7faae222017acd27fa934ca009d7fb,
    0x866c6a160ffd1467fedb951f31767f7e5a84d5ffba62a80c345c2004da1e]⟩, ⟨4, 2, u4 31
    [0x1ff5eeea802240ee053054a7bc293de013ef3f7f8b5781f1702cb801a8cf5fd00209802cdc39e9cd300,
    0x1ff99b227f1b963612ef7607fb1117dff0d67a8120b381fe912767f5ed521fec141680b5f68e077c12c,
    0x2210ed217f429d11f4e3b3e803a85a602c90797ec28591f3328087f0a2eba07fe65e]⟩, ⟨5, 2, u4 32
    [0x200775d47fdb4331ff289408100f0b5ffa2a96800ba62203044938005ce0600b94807fc5d72205cbc98,
    0x1ffd6512801a72e9faa7044802140320057d6e7fc8f015ffc9b6b801c2da200830a5800df2d1fe3e8cb,
    0x811f194df6c73c48027faaa02ae0387fef75f5ffe23fb806d82c602e3de6806c8e9dfdba9e1]⟩, ⟨13, 4, u4 33
    [0x20571af5880c00d20bd7cee7eea89d5f553b367f37d2ca031229b7f352de2040ef1083ea994dfd1f091,
    0x2034db808150df4dfe458197d3baec1fa1814d7eb06559fe51bb17f93ce01fe31aa380ee3c65f6b7b39,
    0x21ae31cd80f3dbf1fdb0a94803bd1b9efe23b7828c0d7e039d4f27d1206420128153814757ddfecd07f]⟩], [⟨0,
    8, u4 34
    [0x20c348be807767a1ee854977b99adadf9d60ac7c33b83ddb983a17eaead45fd76ee7828ecaf1f8b5b41,
    0x1fa0643c7a855dc61ab32a37787a535fc141ad7fa7a0da0c8616c789746620669a878558d7ea0b75343,
    0x20f2b87e813cd52a18d47307d917a85e2fc787842670b1fbc48d67f71e181ec93b857df25cf20aaad00,
    0x25e22e3f]⟩, ⟨1, 4, u4 35
    [0x1fac8aa47b4613c9f9777b08226767dfc68af281bb9a05f2a4f467fa57d3dec179117c0d00a604c02f0,
    0x20812ed280e4dea9ee6ef70842071d6090832e8323bc01fe3645e7be4afe60d989fa89ddcfcdff2e6d3,
    0x2191c75e805825e20f01dd8841a6539ce21cbe7eeaf8d5e6919aa836cbbc1df4f3177ede1e6de7cc197,
    0x8e9aef663a27772]⟩, ⟨2, 8, u4 36
    [0x205da32c7f1d272dfd61cfb7e35bfd1fafab3c7dd3e2bde66d61d7c972eb607a22ca81eac9c62a30fb3,
    0x2008e02d80faf4cdeb670e37efa88b5f91dd1c7bef8efa06bdeeb7ef22469fb0e2e3873e7f2e0418e28,
    0x1fa9a56e80e382d613b05fe807f8249edf02387fc9d4160bfd8447b5b0fa1edc725480f63d36120e45f,
    0x2504fb157c541d0e0dd3aa3]⟩, ⟨3, 4, u4 37
    [0x200320267f4472fdf8052a4803c57160be1f4881996cd5fa4fd1a7e14f9cdf4ec2bd8969dfa9ff7780e,
    0x2151f71f7f7c68f20865fbd78b37b1e044415279c2e5021975ea67ff99e79f9e5d6b7e1541d9f3d2551,
    0x216028de8092074df82473a8183cf55ef07ce37aaaf19a04cc3fd7c93efc5f0fe9398142b191f5d0638,
    0x8ae8c33e1f39b898445475e016d5cd]⟩, ⟨5, 2, u4 38
    [0x20cab31c7fe9afd1f5956be7c9db3ae09e599d7e4ec359f1c995580eccfcdfab8c1b7efa7fd9d2a3fb6,
    0x1f839b92782b2dfe050113882fa6f55e5a65497d1af399f6fbeb97fd93325fab415c82110cda012b43a,
    0x202d0cbb817b14ee0edde6b81aa8321e67b7797dd978ba0ce64bd7d6d9291f5a9a7d7d5fa895fcfde0a,
    0x239f09398a22276619dad1b820183b20154051]⟩, ⟨13, 4, u4 39
    [0x2067aa0f8308150a0a8bcf87ee9a40dfa19b577bbc55d9ff0b97081cec7e9fdf3d288ab9149df62b13a,
    0x20bbf3927da3aa29f0cae8b7f4edd1ddbfadf582417b41ecec6a27aa76ab20944fdd7de192fde62c327,
    0x1f349d8f804a589208ecaa87ff15ea20fae4ab86063de1fd13aec82c56c5a06bd16a8255f85a12c0bec,
    0x89f2732deb1dd747d9b90f1dc2c055795fce05fa96682]⟩], [⟨1, 4, u4 40
    [0x200c270b7e42bc160786491821e0fde05d5a077e93a51df98adc28249219a17b9b837f9701e9ecb65ac,
    0x201bda937dcb8f8dfe2c5607f55322e033e7427dc6df19ff86ebb7d83e13a0da5005808768b207d5915,
    0x20307a577fec24d1ff213b6816e7b4e05f3af881348b4207ae5bb7fe6c111fac06b880df7735f9ef3c6,
    0x21857a1e7fff05d20572de17f14794a08262e47f53f4d1fc1fde3]⟩, ⟨3, 4, u4 41
    [0x1ff0ab478262f955fb78954805d3c61f2e911c7fd1a371f0638ac812317860ea0aca80dcdd15eadd4cf,
    0x1ffca1ec7f789b9a016cbb380b350a5fb5340d7d9086bdfe2323a806f287e01dc1ce807dafa205b5cb9,
    0x1febfff47ea069b1ffb01d381429e7205a84c280da4d9201a6f3d80f2476a022e11f80420bca0332f45,
    0x856e500202f61697f847915f2cd17b80fe523e02b35be7dcd09160fc20b8]⟩, ⟨4, 2, u4 42
    [0x1f90519d82099ff9dde569a7fdea2b5faaab1a7ed2fe96080b04e7f2ad951f86fabf8026c98e04a8b61,
    0x1ffd14507dd75371fc0b8a97d60c88601031f67f3de7e206471af7ebe5aa9f62711d7f9a67320d2b89c,
    0x1fb6158a7df095ae0a0748282c43d5df74add383473899fd325a17e325519f99f2c97ee2e021fe96798,
    0x21d3ab95803135220d804d481e392adfa75e097f9644a9f7364987f80bf9dfc452f8]⟩, ⟨5, 2, u4 43
    [0x20a0f7cf7ad9853df84ab178041227209b3d40819008c9fd815157ff9fabdfef40d68035928a01a4a52,
    0x202df260808e024a04f4f4b80acdd2605c681e7e9cc2e1fb02bc77ea1e6cdfdb9f64818f94ca0ed3519,
    0x211433b07e62c7960239b26819b557dfa58e2a826d12a9ffc3ff17bd76a7df84635d7ef048e1f74d48f,
    0x854c66320644d4183efa2b9fed23337fdb46e1f47c1dc87f331a5fb48ade8056e9a1fa858af]⟩, ⟨13, 4, u4 44
    [0x20b79e118121692dff2415581bb58ca02293a97e258ed9ff688557beb79be009cadf80448ca601e9a42,
    0x1fc6e9d180ef241a05c84be8075ef95fc5f630829d9b26021698c8074d69dfafdba4801d5c960394ee7,
    0x1ffa9c45804105c9fbd94587f935331ffec61b7e9c7412015bce880da93be05b010e809b7f0a0788a6a,
    0x2168a852806f47b202cf3ce814525e5f84365782fd05f5fe3cc1681763a560f679467f1e59ca04a048e]⟩, ⟨16,
    2, u4 45
    [0x1ea4cb3080de9152033c9828263c79dfe0de9c81f72b3dfc6bce78311590dff69ee7810d39adfd38b63,
    0x2024b257825f816607b313983d7eaa6039ba227f2bb755ff7e6aa7ffb1b56069a6ec8027ba86087caf9,
    0x2050594880e92b75fbe412a834bfe41f8f14b3813b9addfcbc63b7fd20461fc5e577805f1145f8fc9b3,
    0x210726f77ffdfe11fdbcbe381508e1dfca68558589299601405538200c499fb579a28364084205f03b2,
    0x214c56ab]⟩, ⟨18, 1, u4 46
    [0x20446c1081103e2a0e291d8820524ddfd0bd4081524dd1e1fee6080cc562dfcb999985533505f8077ca,
    0x20a46bd57ee39e2201094098462360a082e8dd822b7489fcd7b45809e77b1fd8770d7daffa2a041109f,
    0x2090b6648069c911fd2c8927ee0aa260d32644800a791e03d724980efca2a06741a87f8f7559f7e09dc,
    0x2006b28a82d8d08dfa5ea637fc704560484bed81dc15d1f313a6c7db1c1f5fe744337f6d1ee1ff7b0f8,
    0x83f5e5b9f90e789]⟩, ⟨19, 1, u4 47
    [0x207409b58268de35fa60468831d9f9e030e98a7e85cc21feb98d37e572d4200f0b6f7f7d2f360217bd9,
    0x2053e2e87df00c2208ddd3981e87201fa8bffa82f15be9fb75bb482eb370df7685a2826a5b61fdeb58d,
    0x1f60a0618084eefdf54a5ba8092cab5fb39b7a7fd4632e04411fb8160748e0c53159811997f9fbd1db6,
    0x20013c927db38e41f9e8b7281c6c3aa03a354681b39921f9e039c80d432c60f5be277dfd78d2011a9da,
    0x21a26e8c7c9819060f27039]⟩, ⟨22, 1, u4 48
    [0x20ce08d07f757af9f1501797aca3049f895c6880b935a2091a2b27fadc539fcc630b7a18a71e0112fdc,
    0x1fb98b197f0e453204b13317ed05fb5ede56948279a97a0cbf75580bd4cadfcafc7d820b2d0e017983b,
    0x2040f77d7f9f6d41ff0d0eb7b92a411f6d08fb7fba66820002fe08000d95e04719168110472205d7406,
    0x206e869782ba8a3df7b2f088214a6fe05d4aca812e8a8a0037ca37ffc76a5ff632317fee391a0fb0a4e,
    0x867ffd8a13696147e0f4a35fb44317]⟩], [⟨1, 4, u4 49
    [0x20052f2c7f98503e022d21a7f884b19fff655680f4b5ae06d6a4f7f8312ce055248a7e29856e04ecb5a,
    0x205a01f1817affde038e82f8338f2e9faf7b7a7fd75f71fce15f67f6572f1ffe11157fcf21e60561047,
    0x1f95543781014591fb3e9c07ca38c8a0b6e8267e9d237dfcc17d280eb39a9fdc427d82db564e01859eb,
    0x1fc2989d7f3c7795eb6e7fd80a5ba3a000df2c8055fed5fefdc0580c819de006a1a47f2cc689f9e73d5,
    0x20e58f71805b5f99fd191967ef0a2e1faaf74d]⟩, ⟨3, 4, u4 50
    [0x2073b9d182deca920554e1c80cbdb2dfc922717faafa31fb871f27fe54b4dfcd55c18000eca1fcd8d78,
    0x1fbc863b82564996062a54380f397c2011137d7fffeac5f6733c18011eec9ff4dc547eeee63e046d8bd,
    0x1fb7f1667fcc9ec5f70106b80ee3ada044acd6816208120122eb27f1b44da03120127f24d875fdb2721,
    0x204e47997e0a1195fcf3e777f31654202e3273821d9cee045261080074eb9f77d63d8150c271fd0cf59,
    0x82f89231f5d606f81805e72014b2d67fc678e20a78dd0]⟩, ⟨4, 2, u4 51
    [0x200841ab8033213607647217e5f27e600bb9677f32c8f9fa394867eca2325fe51c0982839d79f558a9b,
    0x1fcb167e84bf1d9a08c81767df9d345f4653047fdf6326022ad817fb94ebe0353f3380a8e50608d4159,
    0x1f7be20580255bde03bea447ce9abddfa2861a811061fe014173e7f9c2089f59479d7f3ffb65f6832a2,
    0x204795357e669832033f1297ec51109ff86c2e7f890d760131cbf806c16c9fc684c380708299ffcf5ac,
    0x2139edc07f6969bdfda05157e96b8e1ffcb76d7db33b09fd9b5c4]⟩, ⟨5, 2, u4 52
    [0x2011c505819a4a11fde0d288208ef75fc57c8f809c278a017b61b7f4947d9ffa0eef816a1dd1f7ad153,
    0x1fcab9548157e389fced27d7e76f79df056cb57f54825200d836a8061450dff716ce81158786019086f,
    0x1fab45027f89d411f866dc07f36160a032e79780782e35ff1f2767f19642603bbac77f4dd495facb74c,
    0x2011bfe8813879d6019210982344809fafde647fa7f515ff28bac7e81b18e02eca1980e07c2dfcbe2e7,
    0x832a6a8a024d2d27f08be2e01eba2482a0bb2e07feb5d7fa15c29fb460dd]⟩, ⟨13, 4, u4 53
    [0x205f38c7834e96b6048af808168a39e06224cd7e4c9e3df44841b7f1dd7b1fbcdd7f813c4d8df8e8ebc,
    0x1f4a581c802bb0f1f7ccea77ffbe48a00b8ba780146aa1ff8e45f80a341bdff8a8f57e9407a60481210,
    0x20eeb7c67fcbb34dfe6a5c781b37bf9fb5bfa88306fa3e06f70c17ef654a201de0ea7d3b860dfb71362,
    0x1fb432d68257ada9fa835dd7f683995f7a4d947e63cffe0248ab382d06539fcbac3f803f015dfdb97d4,
    0x20daf7d47f67946e03a26e481856401f1bcadc80d2fda606b3197811908f200ced1a]⟩, ⟨16, 2, u4 54
    [0x205ee22880332ab9fb6478282b11a4a010f6c08169b1b6037f4c57fc6512e032752d7e8ab6f5ffc2d15,
    0x1ff192ce7c4d4f0dfa394f37f4235660011f0a8034182e03add4c7ff2e6b9fdbb3ab7fb50e91fd52c47,
    0x2059f5617ff1cf81f5cd2f381ef233a08b8aaa802571e5fcf31288075ae2e0cb930f80847fbe03bb0de,
    0x2084d08a800c37f5ffb290e804fd63a00b802f7efcc5f5f98e8d57ecf3fa60245d447fb29e65ff81397,
    0x832b32d1fe5059a7e98eda5f8649857faba2b6052b2f87f6abdae0c6711a7df7b48e07baa6d]⟩, ⟨18, 1, u4 55
    [0x2009379a7fae73fe028dbf9801c0b4a01f74bb7f3b8fca012773c7f802aa1fa8fe387caa8bd606e5455,
    0x206f359e7f6acc55fc193127fc4eac9fc2c79b7eeb6c01fe0954f7ecf2d39ff229cc81602caa019a723,
    0x2015760580f63ae5fdb850f81515c8607b905e7eb8fec201759cc80e6d795fe6fd4980141f7200478c3,
    0x1f8fe3ef7ff186cdfd37b9e806aa5120ed5ecc823564ea030a3138067a76200f3caf7f8bfea1fc68586,
    0x206534bb7e4d0cde00591f980808d2e044ef7c7f9012c20ce97b47e64e741fda8a0a8017c4660498904]⟩, ⟨19,
    1, u4 56
    [0x200db4d780a487f9fcaa51180937a7e025d1c581691011fdf6879811d4861fedf1927d95faa204c76e4,
    0x209321bc80cc3f6a06406548095fad200fee397fc6bba6012ebff7fcdf6a600a87ee7f29a132027f4c4,
    0x1fdef2be7f59a5c202324107f25522a003cf067fb83ebdff9d10e80f00d59ffc8f607e8c5a420363e6a,
    0x201943f38082e705feaf73a8232712607782b080710f15f463fa981281eae007bef47f7f91460239c1d,
    0x2015a4897f281ab5f56ba997ef8e1360033d937f52b33602ad4c07e52e1c1f78680381856265fe05b08,
    0x203ab66e]⟩, ⟨22, 1, u4 57
    [0x202af56e800c8a19ff44ac481cc9152022fe7680b06c79fcd7b358187f6f205af8a17f33eb22042a8c8,
    0x1ffb32dd8072b866007ac4181e189d2044da7f80913b8dfbf2e08813ee6560288dd3800d94b6002a0da,
    0x1fd6f34a80664ea1fc961737ed0c55df76683480279a0e066f56a80776fe9ff744e0805dafa1ff96456,
    0x208a38c97eb3dd05ff3155d80c96871f713e8a81b5a8b5fafbf487f9434f60872c4680401b75ff10d76,
    0x1fc02f5e7f75a92606727487f899431fac6a917e88afd5ff841797ec6ad7dfc9737b80cf567dff670bd,
    0x80b7ac92039dca9]⟩], [⟨4, 2, u4 58
    [0x2001b6817fd09cba00552a680e1a37e002147d818eb05605c5070805e1f920020e0f800499c1fb77292,
    0x200e2f077f027a79fbfac407f76f71dff547e87f810d8a00355b07fbf69a6021702880280689fe36fd0,
    0x1fe1caaf7fe5f129fbdf44b7fa47cda0216bf2805e5d560076d8a7ff52189ff62c61810c9ee9fd14b5d,
    0x201971a28058cc7dff2f4f980744e25ff82a797faed47dfe5d47c7f0ba4920104b107fc7c2bdfe300ab,
    0x1fdeabd5802ff429ff94a96801a3089ff615a47fdaecca0151c097fe7c98201ec5917ffb3ab601bdecc,
    0x20281dfc80161375ffc8dc9]⟩, ⟨18, 1, u4 59
    [0x1ff2b70c807bc1de01bc758801f27edfdaeec48038e241ff8a0997f55091e02891c47fba920e01aa643,
    0x1fc36bad8064fba601a1a4b7f942d3dfe993267f65e91a03500e77f6b2d56000c6ff7ffb5fedfc8b510,
    0x2003c0c27fbcf4de03308b780000955fcd1caa7fb92279fee0c417fe8c315ffac60d80199f9e02b20b8,
    0x1ffc2ee17fd32bc5ff682f6808671220356e357f718cea0229ad18020f419fed21627fdd284600b102e,
    0x202140ab8006dea20093a947fa7dbedfe113a37f741125fd03d61803ae621fd5f3357ffd2fe20036abf,
    0x8096fea20105f278019f29e03c748a]⟩], [⟨1, 4, u4 60
    [0x2073931a80864ec20266a737ef71a360081e748020436600ec8be7f583959e666906802b7ea602770f5,
    0x206100ed80e4248dfec16a480ea82c600c992c7f6bf6f1fcffc807e70654608141458042ceea0430c34,
    0x1fc14ff8807fba15fd3c9737f9a28f9ff8506680e4284e0183abd8090c37200388ec815afa120223132,
    0x1fe1502a7fe29449f5c294b80b6cb720332d417ee2ff85fdb26177f1431e20029e95807bd399fe58f56,
    0x201ec5557fdb5449fefa24580e065ca00bcc8e7fd00f1e09108a27f6839edff5ac627fce8f2204e545a,
    0x202351bf8056717dff4b6f87fa092ae0064d19]⟩, ⟨3, 4, u4 61
    [0x202361ba818da9d202153327f45447e0e229e58023463604824cc814411e9f74c3bf806f974a037b59b,
    0x208c3ae87f53e5f5ff4e8c57fc26d5a0290a7a7df85995fd169457f9fccc202b93748120142a040814b,
    0x201075d380716991fee6bf07ee4ebd20015de6808ab40a019ce3a7e9ab641fd3f3b1816a3f9e00a58b1,
    0x203022a280067b4dfa5dfe0810e6a26064339b800e3d5600faf967daf2f820504e6980e71241feebe9a,
    0x2030f2128063f25dfa7702b7feb77ae008eaeb7f77a44a02e818b7f4f4509fe6905c807963c603ce58e,
    0x808fccb601554147ff2655e007e34180c2d372056e657]⟩, ⟨4, 2, u4 62
    [0x1fb833f87d7bb56207e1e978070714dfe2876f7fcbef59fe1e1d380c72ce603195727f17ef4201b3395,
    0x2046a79c7facbcd5ff2b9117e444931fb9d7707f87434e031c9488197359dfe7b7b880575021f774dd7,
    0x2085214d7f8cd2de01255ec80b5078600481f27efbf8d1fb162c98109c0ca07827d37e576f260040df9,
    0x1ff7b6628016f57e0485aac803b72a5f95dcae806dcfb602197d58005d4ca02e7b507fb3c0e607a30dd,
    0x1fe121c57ffec8c6034d6157ed7bc01ff9644e81e6c889efa48748110522e02390608152159204d8fd1,
    0x200822088088dabe025ff32808cacfe02ded5a8052ff9200bbcbc]⟩, ⟨5, 2, u4 63
    [0x1fbab2f58101d2fdf53b181814ff27e03470087f436482026060e80b32e92052a4a47f1d6541ff12475,
    0x2038f8307f7dace5fb93c1e7fbdbd15fd395008034a8b2036176f7f5d849a010cae37ebadb2a00ed084,
    0x1febac257fdbd989fc705718166d969fef5a7f7f32aa92057b1508123d20e0636e627db77ea5fe590e6,
    0x1ffb358b7fcf6505f9792097cf78671fb0d9d77f615bf201532b9818e0901ff2a77f801e57be01c4850,
    0x1fd50d3d8032b79a0cba3dd7fda27e5ff04a7482762241f3aa34480d7f3b2025b45280496e92009035d,
    0x800ee7ea0053ad8800b783a019c7fd806bd4be00adb2c7fa393adfcd63d3]⟩, ⟨13, 4, u4 64
    [0x200c7fbc7fd04e2e030ce0c7fc54b19fd399cf8043b9b6003d9cd84422fa209ad6ce801786c20119781,
    0x202eb3557eb1c3d9fc5b7817f6b8bd1ffe0e5380ac924202b38047f36a01e003f0768033ffb200c02e5,
    0x1fe9ac077fb6a136007c8e080d2b385fece4bd80d55121fac1fa47f3028f9fe50bcb7fed2e45fdf0458,
    0x1ff9891a7fc478fdff05a338089e435fe80d157ec5771dfcd46348037d51e00ee6537f6d87a602b5fd3,
    0x2008f6097fa23b6a02161bf801b04b5fed89d47eeb7035fe7ccca7f7ef23e00cda5f80a37865ff46e78,
    0x2009c3d07ff60ac9ff514b87feb9bb601475ee7f71aa1a014afe68059d1b205f7d17]⟩, ⟨16, 2, u4 65
    [0x2115fd178011d841f6164377ff47121ff1999d800d558e010782980cd5689ff3e0d97fea2b19fd3b96e,
    0x2003b3ef80370f3a00c7a7080959df603917607ea22bc5f75b5d87fb70b65fd917de7fb26052026c154,
    0x1fee36dc7fb1aca1fb461697e34fc0603b37a081572e4603e82a180f34ab200ee5d27ec60439feb50e9,
    0x1f9a2e997ec0f16a015053c7f7a961a006f5468097ef9202280d17fb5b575fb606b481a84ee9fbc7ffd,
    0x1ff89211811fe365fee2cc3801b2cfdff870e481aa8bfdfca2405813a8cd5fccaf7b7fbd4c01ffee396,
    0x800c5d49ffaf7ba80036e3e0041f2d7fda9771fe145cd7ff61df1fdc1d337fb96f89fb998e1]⟩, ⟨18, 1, u4 66
    [0x201c6bc37fa50599fcb43f57ca2e38602f36407bfdee3e06ee0c88065fca1f6786957f7fa6d9ede95c1,
    0x1fec1c6a7e113f4a05b7159803c20ba0e65d77804925c5fdadfce7f8c2202018cb95801490ae0162ca0,
    0x204e86e07fc50dea080271481929569fc26b6480249922046869a800902f9f80806e813c68d609f010d,
    0x1fbaa351806fd1b1fcd437e7fced811fa9750f7fb22fc1f7f4e9a7f2636e60b272e47e9e91460523c2d,
    0x1fce37817fd28e85fec212e7f8038d1ed5932881011cb2039126c81c5805a02056dc80f3ec2e033fbdd,
    0x2003c5347fff472200319a87ff97bcdffe8f657ffd150dfff4a5a7fb202f203e4e7f7fcd3159ffb8a6a]⟩, ⟨19,
    1, u4 67
    [0x201980967f9cc4f1fe8cfad7f60f21a0276d5981cb188e0451e558062947dfe1269c7fcf580dfa0dcba,
    0x1fe6f0657f984d45f4354b68100127e002a3d17f6c249dfedf183802f6ae60341aa67f80800dfbbcbcd,
    0x20563e8d800a4f89f4717e180ba7fcdff9441e804a073200f60e980e4f1fa01bf78480f1e185fe0a34a,
    0x204ae97480611c1a03444a97e8930b5fc876017fa035d1feb0b357ef086be01e21c18030908202b2fe6,
    0x201f07e781821a59fef74957d88beb9f5b8e8180cfc062049a0ac7f0d4195fd5d6937fa1b4c60290223,
    0x1ffe90fe7fff8305ffbd3ff80025241ffea5ae7fc0a319fe5c78380ba24f20216e81802b855600f1b3d,
    0x20056534]⟩, ⟨22, 1, u4 68
    [0x1fce0bf7809a82fa037f75b854d8535fd4825b826aee6203effcc8045b7960568e4e810227ba02280b7,
    0x1ff841848122f2de052f36e7df68685f8aecbe7fba9a560143166804235aa00d83667f8963a9ff5b3ff,
    0x1fd85ce57fc6e885fd32b647f8f5ef9fcc861e7fc97b51ff898477fb99a3a033641f7f30e1e5f812794,
    0x1fd596478047f8b6019de1c808f36d5fa7021f7f148f2a06b495d80d8f809f9ec6bc812023c9facfb9a,
    0x2037bf827f3b3b21fea4390820cb6420215eb27f30416601e4a747fb9c3b1fafd74b813d4525fd08702,
    0x20003cc680072a2dff947847ffeb9f60002b637fb9fa25fe80b338107ea45fe31db87f3912a60150004,
    0x80148d7a00309ab]⟩], [⟨1, 4, u4 69
    [0x1fbad95b81889721f6a5ac181abb27a014cb7d80997f1a0bafbc87f66504200e98b182c9579dfd6ab1c,
    0x203d85a6816e9a9a06c00017fa38559fda3feb7f08f68e08b466180de8149fb93bd77d01e665fe6427f,
    0x1f8aaf777d1facf2073dc6480162292004e3c6802c1759f7568fc7e61db160407eeb7d47bb360491d69,
    0x2017db9880fdd52a0d3883381da773204a1cf67d4dc669fc64b7b80e698b9fefa16f806bf8ce0167fc5,
    0x201f3a077ffde48a020177a7f4750d1fce50d381668895fadbd148123dcb9fb2fdac800ad101fe0aa9f,
    0x1ffba0528000dd06007f3c28003f1ddffb21277fe3590a0162b777fa39eee0024387809607f201e284d,
    0x2002b2757fef9abe00122e7]⟩, ⟨3, 4, u4 70
    [0x2005fe327feb30b60000660803aacd5ffc6509800a5ea2009561480015e1a002535c7ffd821a0176339,
    0x1fff48d380026bb5fe61b4d800bd0ae00305847ffe5435ffafa1e8000b052003ca788012f041ff604a4,
    0x20044b748024ee61fd6309e8002a30600ce0c67ffb1cfa00005fe801d1e4600c4201802819f5ff471af,
    0x1fff696380027e99ffb998c7ffbdb8dffec5df80244bd2003ecb87fe68f8e001a3df800979d1ffdf9ff,
    0x1ffbf1db7ff66d4a00b63d07ffd8019fff205c7ffe9916004989c7fdd2cda0019aac7fe31279ffcec9c,
    0x200831af800a1351ffda1a98001690e00782bd808dfcd9ff143f77fd50a8600077fa7f666eee00f3f85,
    0x80102511ffefb93801f10edffbaf37]⟩, ⟨4, 2, u4 71
    [0x207276187ff1624e0e4f9848295eec9fc4b69e811808e601cdd7a7ed02f51f6c67527fc03271fbe446e,
    0x1fe0f9457ef46309edc176d805d0d91fe25c537f45cfbe0315b0b811d1a5a108969b80e26ede06a8f53,
    0x203e888b7fab6cf9f950bcc80649a1a0625252816f97a60b445b881b43fce075da0a812e511e0245772,
    0x2030656581720c19fe4ee2f835e518e09380dd808f0eae057f4187f19226a07757987ec8cee60294e59,
    0x1f5e2b7982842bb1fe92f0a81812ba1f60281380e8370601703e38189217a06fc53f816b8419f88f53a,
    0x1ffeaad57ff45bca00425b38000d275fffbf08804a752a04ac1a4800096ee02bb5ca805ad5d1ff269c1,
    0x2004095f7ffb8726000db757ff197a1fffc0c1]⟩, ⟨5, 2, u4 72
    [0x1fd6365f81e06a39fb7c3f58011089a0df161780bf4a39f9b9d6184258419ff663628129b785f8adf94,
    0x1f7711b77f738bfa06ec5127d5a109dfd321737ec8119dfed437782f14ef61403b7b826dfe0a03cc2ff,
    0x200bec1c802635c9fe5b9ab81d4c41a02786df80ec7b8e0867544811384c60392aa4801600620de53e5,
    0x204cfdc17deff5ce0456e0b8161b016012f4337f03d0f1f8df5447fde6b620368f347e63425e0a1866c,
    0x1f23ce4b85a36322040fc3b820f1e69f7cd9517ec610820a0921c7ca4853dfc7dc287f4a5dbe00e7124,
    0x200131887ffeedcdff55b06800c0882015902f80ffe4ee0413b0e80b58dd1fd2e5347ff9a365f6a10f3,
    0x8014f25600134d28002f01dffebd2580032dadff9d5f4]⟩, ⟨16, 2, u4 73
    [0x2092c9677e42a7c1f3e392980c72e1a08fe78f7ec881ae028c926866c6afe065bd1d81c72d06056c429,
    0x1fafdc2480f924a2026ab25815c4b1df1dd26580658f5e0855f5f80f90976055f6207eefc641ff37471,
    0x2023a31d7fd874e2014231f7f9fce2a014a9af7f7f4521f9c62aa7f2b8f29ffc3d027e31031e0c3ec17,
    0x20113b23822b8546079b300804c8d85fb36c2180c2e111ff2fc4b7f8ae106089a45381215ba1ffa0a03,
    0x1fc85e39822450bdfe5676a822062fdfbbd2e17f1c55b200bc49b7fff9909ee4f7c281693a59f5776f8,
    0x1ffbd4cb7ffefbb9ffdf729800e46a20064bd17fde07aa02446f1807a6bf1fa945dd7f3de57df8b6cc7,
    0x2003f87c80046e0600153257ffb0ba6000b21f7ff862edffcfebe]⟩], [⟨3, 4, u4 74
    [0x1ffdeb6f7fe55719f758179812d37e1f0a666780e8cf61fc8aafe7a0ef3e6076493e7ac9c6060411e34,
    0x1fae0b2c7c746c0e0b03c3b814a2dbdfcb76d482b84c8e011f70f83f8c815ff4321d80a269b20a16587,
    0x1f6241c67dbc19b5f8250457d6cea09f18c82f86886ace1044b0f7e0edc31f5cc3007fce355202701a5,
    0x1facf7b581e0063a16374477f406efa007f5de78f41a76163d3127c356c55fcf0a917ccae9920819dc1,
    0x219911fa8185a661fed2b9980521959fb235f28113f79e01f5a41803f122206ac43080bcfb61fa16357,
    0x1ffbceca80232abe01d10077ffc6081fe009ed7f76e155fb6f69f7c1c32ddf7804417f363a31fa99d22,
    0x80304936008f4e980236c1200040c480260e5a00a396780020f29ff820d1]⟩], [⟨0, 8, u4 75
    [0x1fe182e080f2a219fff29dd809a87ce022123f7fde855dfc6d5677fd0a459fccfeff7f4670760082529,
    0x1fe6942c7fd48731fe3c14581744baa05682ae8046346dfb66e9e7fec7e81ffeea6a803805c1f6165f7,
    0x1f92136c7fea2bb2004ba647fd7e3a6032e5478260c37dfddfdcd7f7d3679fee8d2f80248db1ff78729,
    0x20105afd7fd59205fe891a67ff38eee015dd2d80e2b206001731880d2d61602d7a8f80cef11e007504f,
    0x1fa28416802a402a03fe8947fb61eee0548448802413e201a617880ffadbdff38a4d80283c8df8e4148,
    0x20006af07ffa7d39ff528e9800a591600aec727fda72e1ffb8847817f761a02551257fc0017dff04ca7,
    0x2002d1af7ffa4dadfff1c467ff624b9fff72417ff760d5ffe69b7800070ea003ecba]⟩, ⟨2, 8, u4 76
    [0x205ed5da80a1abe1ff7d3d380d36096015c91b80f0b64e023f1f780b21819ff12a9580fa3925fc927fc,
    0x1fed1bbe80f8ea2dfcef2747fcdfbde0c5d9ef8026e63e0663bb680598385ff555fb7df55445ffa21db,
    0x1fd9f08a808b086a06071917dd4d2c2004e7447f26ba59fab12737ceee9360307a7e7eac55a5fbea686,
    0x1fd2f44e7fcb9e6dfe7b7a97fb4b53a007776680e159a9fe6ad54802797c602844367f03fd0a06c6854,
    0x1f1e0f0a7e8a7f51fc69c308050a159ff99a7d7fc32afe027885e7f3bff81f5d99de7e05117206b5929,
    0x2001f8e07ff32d39fe8b565800d9f8601d5e1b804615820295ffd82c2770e02cbe6d7fa4ba4dfb31d01,
    0x800cb9a1ffe9e437ff0adcdffb4df17ff4192e0007b097fedc491ffa5d6180027f12002bda3]⟩, ⟨4, 2, u4 77
    [0x1ff6295b7ff307fe04045867f438289ff754087fc456b2002d73c7edd2705fa2521d81ad68120bc8805,
    0x200166ee80716109f9bd3de7e4c36d200f4e477f4b93a200409247d03c83df65632680186dcdfb6324d,
    0x1f9820a480681daa01e72307e143e4e019c7e7814a18b205806017fc33185ff042867f12ad15fe7b2b8,
    0x202bf5ba7ebf054df77b5e27fc091d5fc2e3c480cc5bba00371d58065e915fecd9d481bbf6cdfde56a9,
    0x1fb88e0b7e98a10dfe3605f7e140339f8d41047f4f3a76008083480ff2e56063b2a47f65ded2005d436,
    0x20033cb0800179e9ffb96d27ffb53f9ffba8137f1c1315fa57fa1812a5bd20d0989c804ce0ae06bd16c,
    0x200505a57ffca1de00033a17ffb60a9fff696d7ff66a89ffe2f9d7ff82e61ffde25e800377a600935c5]⟩, ⟨12,
    8, u4 78
    [0x201176d080f1ed31fcac6187fd3155a00abddb8135f9b603cf5d980c2c90202f5782812bc531fda8487,
    0x2007a227811fff29f9325557f65a93604107cd8061f365f86e4ac80365dee0163f0b81523926002be4e,
    0x1fdea4c880ca697e06259717fb021f9f98e2fd7f109809f42f9a87fd7b9fa0459a417e907cbdfc5ccbc,
    0x1fee4e818235ac6dfaae47a7f388bda00a965d80f1fc1202ddc667f39b1a6054be457e5ba6ae0245d54,
    0x1f7ad3df7f710d0200167b17eb52849ffc3a2f7ec4a3ba074584880702499f5724f47ffb9f8a05dc166,
    0x1fffc3ae7ff27475ff46086800ae716010d391805c96c60312a63813e51220079af17fd22dc5fc47411,
    0x1fff5cf98002b09200153cf7ff670c5ffd3f797ff9ae9e0021b927ff1fcedffcf9337ffb57c9fff92bc,
    0x2003161f]⟩, ⟨18, 1, u4 79
    [0x200f8e277fd8195dfbc8de18113ee3e04531808051ed79fd66b1381b652e6002e5388093a87dff8129b,
    0x1fee845e801735e601f9f0a7e561ee5f3094ec7fd9a3da00145d08029a4b600aae197ffd2c8e0182ec6,
    0x202a48da7ffa2619fb53c52809d95b60000f6980ae027dfe3ac397f1fefc1fbb096c7f4d64b20028a32,
    0x1f8dfc1382241b09ff93eea7efd432e05dbf3f7edb867a044f7bb7e6dee2602aaeb07e60bd6603fd9c6,
    0x200d41727ff66f85fd0c48f7f24dae9f8c029a7ff3cb660580442800118a1ff0d9f88002b5b609e5676,
    0x1ffcebe97ff76e5a00753417ffe13420028ab98106f78606693167edff9d1fc79a21800dad45fa74b24,
    0x1ffef7c27fffded9ffdfcbe80062d5e00125198015577600438308001b10600076327ffc0601ff6d875,
    0x8007743e0035da1]⟩], [⟨2, 8, u4 80
    [0x1fe357967e15f319f9d3f057f2b8c5e045171b7f66baaa0412b478156efd1fc4e87d7fc3f32a02ff5e7,
    0x201cde6081ddc5ddfc49fbf7e035509f9994f47fce1219ff0773f7d5cf1fdf54c5727e57ffddf3c90c5,
    0x20e9aef1813fa92dfe8fc2d8221d1d9f711415829e563a018a7717d5d60a205689cf8087d97600ebff3,
    0x2032cca07ebc9ed9fd4bb3b80c88f9dffa2da6836d25f5f961e4e81c92886032f15c7de6258202e80f4,
    0x20000bbe800270f9fdf19f680f7a286054ea7581522bb2078b8587f774b39fb4890d7fdc3a99fbad0ec,
    0x1ffffc6f80043d6dfff76f97fff153dffc671e7fb1d7c5fe01dd77f18db59faef94f7fc99ccdfc81d0e,
    0x1ffeb596800463a60010eae7ff74a51ffe7f0a7fef7ea1ffd512480036fea000f01b800661720037201,
    0x20039af77ffd1de5ffeb9a6]⟩, ⟨3, 4, u4 81
    [0x1fc495ce7f3e813a0264c4680bd62d9f9163e57e9bc9d2007b47d7d5d854202936de81351fd2037e96e,
    0x2030ec8682b6ee71f0b7f957f2972a6095a6008020008600a57db80c5279600f56bb7f9ccaf5fcba8ec,
    0x20022b0c7f7614cdf5adba37ffe9cc20013cd77f53b449ffe630a8129c5b9fdd9f1a813c2745fc7f394,
    0x1fb510b48016170e00fdce67eb10bb601339ce805f2ef1f3a0d867f089d9208ef86c7fadb11201a0f2c,
    0x202407bc807a946201c50268022cab1ffa72d58084e38dfce2f3980f3ff4e01a9d717f8e3f5a0080c4f,
    0x2000185680022a860079c7c7ffe5b81ffba17b803c59ee0141a087eff7019fcf8c947fff9515fdac1c9,
    0x1fffabfb7ffe2831fff5c048003f8fa0021ef08007664dfffcfab8002cc6e000bd587ff8fc19ffc75ad,
    0x80096e21fffbb11800156d6000b4ee]⟩, ⟨4, 2, u4 82
    [0x1ff847ad7ce72305ff0d42e7f374675fed32858027f015fe76e827ffbfdf9fcf83d08115913a0065029,
    0x1f7bc437803ecfe6006281280a8e9520034f5a802537b5fd59e047f22483e01389f57f76fab208f4712,
    0x204ff62b81324ef9fded6da8021ccddff5fb7b8025e2f5fe6518d7e2a017a025720d8071a85a02ee30d,
    0x1feaf9357dc26c0df5b89588176f34607db1ed819b7cc607e6ccb7f8ce98a0087b9f8023163dffbb331,
    0x1fbd1c83821bb95201670868178c18601fda967ec8776202f5d5880e12fe20116ba07ec5a0a1f984864,
    0x200061e47ff20125ffed0107ff20bf20048b8280e8975a02f4d14805579f5ffb93028149d0a60540f89,
    0x1ffedcf780033171fffd49b7ff44845ffe7f1f7ffd5811fffa6217ff7cc71ffe2efb7ffd4ca9ffea90b,
    0x200261eb8002fb7600103487ffbf39e000255a]⟩, ⟨5, 2, u4 83
    [0x1f83609380077595ffaf94e7f8b8c8e012362d7f1eaf2203518ac7f4f0f61fe89e80809e720a00124a1,
    0x200a87ba7fb35d8a0049aad7f8c3e65fef04217f562891fae558c800e0959fd5b85c8001d35200eaddb,
    0x1fbe77df7f592ce1fd9bb017f2af351fcbf1af80908da5f85bff87ef34cae01b26087f7c18be03d7711,
    0x2034c2297f58c0a5fdf69bf808e020e029b5cb7fa3194a0260dd281d26a1df88999d7e2d806e01102ad,
    0x1ffff12280e8dc69ffd0b4180c8ab29ff8c51f806826a5fb31c57803efdd1fdff7e180235a62027cdc1,
    0x1fff20897ff67fb60137f307ff6991dff24c418074006e05133957e7854c600b60f48034fdd202473c7,
    0x1fff8f2980003b6dfff9ef980025c72001c56a8009536a001c02080049676000d52f7ff63939ff96fa1,
    0x80092549fff61438000a44a000745b8001b4de00137d8]⟩, ⟨16, 2, u4 84
    [0x201bc628812651e2077be5b7f789495ff1fc737edc5f9a002a0457fe95d65ffda0f77eca2459fef9b22,
    0x207d0dda7edc87e1fde0fcc7f4114a9fed7dec802d93de083fc378000251dfe141787f1a1895ffb6906,
    0x1fadfeb97f0f1079fe477847e8c3aadfd67dd47f437092010ab6780208691fd56a267fdba36200396c7,
    0x2008eb25827ff6fe06651237fff3365f88891b810ccde202a912a80b20075fe08c417ed2044dfd5f8db,
    0x205986737f10579604319fd7e7c3c25fedf5ff817956ddfac2bbd7fb9b575fc4086a819803f20583221,
    0x1fff2af7800fff6e008380b8001c1ddffd038780606649ff52a207e59fade00dd75e806d4c61fbc68cb,
    0x2000c1f77ffe2e59fff2aa4800e130e00226bb8010999e000ef9c800a7ad200332b97ffa7639ffa996b,
    0x2002cfa58001560dfff8baf7ffda6a1fff71298005ba96000b9a1]⟩], [⟨4, 2, u4 85
    [0x200c080f7f5111ba0271a017fcfaec9ff3a5647fe32a05fe501eb80e180adfba4bc480b3813a04dd923,
    0x1ff351367f91310e008f22180c3ea45fc1be787ffed20a018054280370c0a02c23ca7fc72f8a03bbf6f,
    0x1ff86e277f8bf21202d23537fc7f66df7a3fc7804bcd2201cdc818079da95fb5fe8881cb04ca014eb3f,
    0x200f2f967fa16fcdfe016f67e3194da02d285d7f65da25f548a5e800008fdfbe717e7f2c087df724ef4,
    0x1fa00d2d8083d02dff1daec7ef03fa9fcc7d56817ec84a014e3ad814ac739fe3b18180816a8e015ee72,
    0x2005333180080689ff6c7ce80011e2a00f4854801e53420057d088137d95201a51d97e9395e5fa69343,
    0x20005a537fff854dfff2bc180060cbe00030e680098f9dffeef89800198d9ffe04d48010f59dffe9757,
    0x800be3e20002fe97ffe4b6e0008efc80003e71fff7d2e7ffc77e1ffed63e]⟩, ⟨5, 2, u4 86
    [0x1fbb49347f6d81f5ff3a50180d274820323947807d2d0dfbd1fc77fcb50ce022ec8980871e2a03985ea,
    0x200346247f87e006020428b7eeeb74dff3ac317e5a54edfc0843a7e8eb24603109768020eac2000ac5c,
    0x1ff4c90a7f5ed179f75b19c7f5ea0ba01063e380a2a7ca004e2b87f685e8df9142137fbaeb71f9d40aa,
    0x1fa2bdb37f63448a0191ad08073d19dff98896808258a1fca9b1a7e0bb261fe32b377f3a7ec9f475aa1,
    0x1fd5c2227ee9bf5e05167537f2ebe89fa1748981a3e739fc800ac7fc82b39f8338317f52a641fd12bde,
    0x1ffbebbe7ffa6de9ff87a2b80142df200593f57f7874f5fdd7f6980d45eaa007b74c809d3461feceb66,
    0x200034b37ffe0c5a001ca978003535dfffeed77ff513aa0009b797ffa1eea000cad07ff0143a004733b,
    0x2002ae788006244dfff575680018d75fffebb97ffce8f9fffae4f7ffcbfd5fff1559]⟩, ⟨16, 2, u4 87
    [0x1ff5aa247f25725a00ed93781a151edfb6156e7f915b81fd712f48029f6aa0288eb97faeb311fcb7768,
    0x20015a807f996bddf9b49f3804c5419fceabf37e2d9f9a016cb237e59c015ffd77db7f3d174e01cad35,
    0x1fd5a99c80208ae1fc104c280555356053150c80f3d73dfe65c887f7a7511f9ca3337e2d53b1f948943,
    0x20415a2b7ef6f3e5fcaed6c7ec4ff3600cc4c17ed4e5e6002ee827fc0b38dfd7b4907ec7cf11ffc7822,
    0x1ff67ad17fc98e8dfc8bb507f9052a2049da727eb67831fef2d137ffd0d15fc9e7e18128c199fe28801,
    0x2004e1de800cd9b9ffdf6847ff275bdffd4f807f9b0435fc926317fb3772dfec8ecd7f5a16d6041f524,
    0x20002e648003cec5fffbc267ffd3ec5ffc7f8b7ff8d641ffe4e798006e3adfff7e7180147365fffbcb5,
    0x8004fb49fff15a28002d53600074b97fffa1f2000874a7ffc9f86000305780005715ffea570]⟩, ⟨18, 1, u4 88
    [0x1fc5b2df7f11bd5a015a20180df14a9fc3936280d11f95fdbf3197fbbcb6204652eb818c5682012eec5,
    0x1fec55257f4ff5d5fcc920880320251f7f41b68048cd8e03e87ac81f9b675fe719a87f1338f603d0404,
    0x20597b1c7fed059609796ad7f9a2d1a0144b2f813b8201f8c3cbb8000b2fa037ed6e818417ddf6a3532,
    0x200ca6277f01bf6600e4d407fa1d82a012289e8186ad75fcef9ca80c14b51fe6e0397fafef15f9f9839,
    0x1ff85ddf813998a5ff6be1c7fc323a5f7bf0da82e6b9620623e6d8168d79dff1c38f81b0f2920247ac3,
    0x2003100d7fff9c8a001d71f7ff11dd60057cdc80b77ab603964e88128c8ca05b2db47f9892f60036404,
    0x20007bc780017ff5ffdeed5800269c60019d158011e41dfff9ec4800352f9ffeecb18010226e000fe6a,
    0x2002e51d7ff93909fff475680064d3dffffa5d7ffb6fa6000a4517ffde19600017237ffc76d9fffd78b]⟩, ⟨19,
    1, u4 89
    [0x1ff22edf80588276027092480cfd215fdd25128073acf5fa917d67f55d6920523dae80312701ff08c8f,
    0x1fad41587fd16112029cb5a7c27d1e5f9ac52d808d9559f94464d7f6d2de20474b667f9f378a008cbca,
    0x1fb1374d800a098a03606fa8116fe5601ba7837e4c1b120027e147e6333f607878997f5bd411fdefc06,
    0x1fda585b7eade1edfb41b8d7e798f01fa67f437fcf3785f5cda5a7f5e43e2001bdb4805c6225fb4952f,
    0x200ae56381b50efa0299296801826c9f93536682531ffe001ce9b7df528c5f764aa18077de29f8e81ac,
    0x1ffce7627ff859360059fbd80095495ff99b547feb349200431437fd920ca00fbbc18089acda01690bf,
    0x20000dc37ffc3f1200181d38001073a00375578002459e0008ddb8001070200238d17ff79e6a0036d62,
    0x20024c6a7ffb1fb60010e658002a531ffde49a7ffb72c9ffff2bc7ffea6edfffbd2e7ffeaeba000ccf3,
    0x20020742]⟩, ⟨22, 1, u4 90
    [0x203c94f0811434520199a02804136f9fee37d27f81c88dfd5a8958001b98dffbc1007e94d929fec6eb0,
    0x1fb0c02f8004c1c5f71395d7f4ff369f8948537dd9d41200a260c7f684fe200316827eb9189602f6db9,
    0x202fc35980d24a46017d42e7e6edd1202493e7806d88a1fd6615f81f7bb3200a35a47e522d26079629b,
    0x200320397dfb48c9ff8a37f7e3bcdc5fb84b1c8012bb09fe0ab917dd78a72068fdba811ea27dfdcb38c,
    0x1ff45a0980890136006ef0b80da66fe039f40e7e81c335fcf78097fb14125f78b846820ae625fcf6283,
    0x20033aaf8015026dfffbbfb7ff5b885ffbc7397f7c949dfbaa7677ec76d49fb3b9987fc3cd9e00cf4bc,
    0x20001971800339fdffee7747ffe9119ffe932b7ffdd2c5ffd88b6800975520009f04800acbd9ffe603f,
    0x200010808004ed41fff9670800194e1fffb05d7ffb1d22000e64b8000c565fffa57c80023abdffe5c82,
    0x80063fda000560f]⟩], [⟨1, 4, u4 91
    [0x2008cd7c7f5acdf9fef92c57f544a16021711f80aebab5ffc0e15802f58d6005773580872af60078d9a,
    0x1ffba51e80a72c09ff433d48091a81e0102c837fda9bf1fdfbf458022a54201261017f97ae5a08eee11,
    0x2050f1d07fe157ce019098780faad81fc59ce37f6e3c26006eff87f5dc2e2003abac7eba1d1200e0b36,
    0x20177a7f7f86e1ea04d82a680577519fd12cc480645249fc9bc357ea8fda9fe827867dea18f9fc686c3,
    0x2020d8d580de869a007768b809eaaf6035d5e780eebf5208c1292823245920409fa280355089feed6f4,
    0x2003b4d07ff1535a00c33147fe372b1ff8906d805c4fbe0295bf37faea02206b0ffd8086f39e054ef2a,
    0x1fffa1158002cf620000e357ff7dce9ffd55c67ffe4a35fffdd6880022b2a000cfba7ff90a3600200d4,
    0x200213928000d1e5fffe0d680058949fff62af8000421a000b4ae7ffd0fe1ffee1497ffeaa9dfffe2e4,
    0x200313d67ffd85e1fff93f3]⟩, ⟨3, 4, u4 92
    [0x1ff9800f80288a15fe7d868806f3991ff641ea7fd7e4de00534c480c660be00d9e327fa86a7203452da,
    0x1ffd1ce280796cae00a05917fe30f56050d69d7fd895f1fd727117fe7953201090f580825e560218281,
    0x1ff8eed37ffbe1da005222f7fa4952dfdd3839805d4951fcf7cb6801481c5fdec9697fdbbc25ff9fc24,
    0x2020670380c93f59ffef47a80b633c6017458c804b527201b3c2480d470fdfd5e9ab7e3b430dfda9510,
    0x20379fc0807c4245fcd35be809bd285fd58f858139c34a00463f97f3bbab60794bc67ec6031dff42a27,
    0x1fff7f017ff6a035ffbfe228005c6da000e1e8801ce59a0017a4381246566010578b7fe002ae0208483,
    0x1fffd5628000180e00099487ffd48120008a787ffb7b0a0009be48000c31a000006280059c66004a2a6,
    0x200035ee7ffd8776000847d7ffe20c20002b887ffeb7f1fff9aab7ffd043e0000f6d7ffdfa75fff6d91,
    0x80054fc9fff9d397ffa3529fff678a]⟩, ⟨4, 2, u4 93
    [0x2003094d80350dadfeea16580d10605fd8477d80aaafa2009b0fe8086424e00c134d7fa49d22015ddfe,
    0x200456b58067212e01f8594809df14dfce21d880c1cfc2011eaf7809ecc8df922004805b084a023b7b7,
    0x200c50ef7fefdf65fefadf5802bbf3a007f2be7f53a0d1fda3f40805401ee00aecc7800739f60554f89,
    0x1fd4207b7fcf3fa2008aeca7f3091c5fda4ca880654da9fdab55281017c39fbbc7767ffa7c29fec05b3,
    0x1fdcfd9d7ee07151fe3c4147eefcc69ff6c46380a8f14a0193b6e802e261e00841f280cb1021fc5a7b9,
    0x20014ec57ff87c79ffd77677ffc4d32003af60800cca7a0194e3e80b82a6a012a2d47fc11e9a022bded,
    0x20002a26800032420001f837ffcac1dffdfbbd7ffd3ada001a7e47ff9f26dfff20778004784e001ddeb,
    0x1ffff35c7ffdccf5fff93937ffff3c9fffd9a5800001e200003dc7ffa45d1ffffd1a7ffe1f09ffff180,
    0x2000bfd280019295fffdba07ffffa7e00022c0]⟩, ⟨5, 2, u4 94
    [0x2018985a8041821dffebc537f50d75600a15aa8077d579ffb35547fc7322604d8c657f94c9f5fcfa039,
    0x1fffc846817b0baa01518647ee89245ff274408154c721fed72d28006a8f1fcdc030800eac8600eb56b,
    0x1ff91356800f585602da7b980286be6018f19e7faf059a01eb165808138a5f7fbaf97fd2845e05a3abe,
    0x204ff72b7ffd769600f515e81168181ffc7b0380704b9e0125a18804bcaee00a7aa180ce3291fe027f7,
    0x1fca2fe0809bdad601e62828099836dffa3401810be87e010b1447ef0b2860291f10805753ee0184e8d,
    0x1fff00867ffa3bcdffa6fd3800910b200b8a04809d1d520316a0180db735a021aa7a803b3339fcb56b8,
    0x20004ee37ffff51e000143e7fffcdda0010f588008a276000b9e47ffec3e5ffee8ee7ffcbaadfff7509,
    0x1fffd7f77ffb0d71fffc6517fffdcde0000fbe7ffe58b5fffc2da7ffc600dfffe39a7ffda1f1fffd44e,
    0x80031b6dfff9ff17ffe5bc9ffff64480022a1a00046e2]⟩, ⟨13, 4, u4 95
    [0x2015554a80776341ff692a5802aa352018c4d58022a9d9ff6c6027ff26f8a02460867f978e820155381,
    0x200ad91b8010a951fd99ca8805363520068d377fb031b205da0eb7ff11ee5fedb36a7f7607c5fb38934,
    0x1f90c45b7f831b86006fae27eb1dd6e019c38c7fbb9531ffbdf587f244cc5fddcd1280a52811ffad637,
    0x1ff546a68059478a01e627a8132fe1204e63c780693eb2048be218159307dfc54ab880d63286035d3a2,
    0x2013d1d9800b0e6205192167efea715fdbb7907f528a51fe77f4e8090553a014c26881dbdb1603fde44,
    0x1ffd867e80163f6dff342068007d44a006693f7f8b409dfe324148168e38dfa5bec17f1a677dfd021c4,
    0x200042d27ffe5141ffffc3b8005667a000f4c680065be5ffe69897ffd6d91fff7cdb8012fbce001e392,
    0x1ffe851d7fff98edffe93967ffd846a000c1127ffe98a1ffed8987ffff6ae0012c857fff5965fff3cfb,
    0x2001e88480005db60004aa27ffba579ffdbe2780005139ffed61d]⟩, ⟨16, 2, u4 96
    [0x20074e2b8047c651ff8d2a07f70759dfc3adbd7f8ba23201ebe1f802d019e017812d8027f67dfd7118a,
    0x1ffd07b9812c56d5fb896767ef253720045ca37f7bb15dff987348049a01a0164d917f3a5c6dfe902de,
    0x1fed9a078003e75e03560c17ff2fc420196fdd8081e436035a3f080522011f7c545a7fc03b3600131d4,
    0x204d7d6d80d1d5bdfc7d9c9822cea35ffec00f7f07d0cdff1ac537fa697d60026871807da0d6028a029,
    0x1fd91d7e8210d762015fe8c8181ec4601fd8ca8008143600694037fbed94a021353380a3c7d20273f28,
    0x1fffe39d800437de00209d280043e3a0026ac6803ac5da029e418800e12ee00fc6f57f60e899fb0e85e,
    0x200022e07fff9b9e0000b53800323160037d978009ba05fff7fec80004c12000d07f8000975dffca3af,
    0x1fffcbcc7ffddf45fffbdfb8000fd5200007637ffed219fff969b80021585fffe6847fff8619fffef4c,
    0x8003e485fff71cd8001b86dfff79837fff277dfffce5a800149e200062ca]⟩, ⟨18, 1, u4 97
    [0x20011fc080b7d33a0686bc680a8c439fdfe6857f83df99ff2bada7fe3c41dfec9beb80852825fd857ad,
    0x201d13297edd54aa004ee9880334859fd59fed800b206e0335e0a80e2dbf5fca2cd0801f9a5a02a87f7,
    0x1f980c5e7f80de01fc7769d7f0543ee01492928034b7be012b96b8177a335fec85da7f88505e00a7aaf,
    0x1fa39ba18089407201dfb158082fcea07326d0814f2dde015070a80da8a8dfeae3b47fdeb606047c087,
    0x1f669ace8069ca3e004a5a47f163f69fab23937f3b8591fca02a87f600b3a03b25f080646ebdfa75803,
    0x1ffe060d7ffd206dff9a3e8800d937e0095329802e1eea0046627803a506dffd5e1c806b2ef5fe56552,
    0x2000b7f37ffcff4dfffbfe68004373e000f7948001ea56002b79b7ff88db5ffe3ed57ffdbc7dffd808e,
    0x1ffe29ac80026cc60001a237ffd3d91ffef7817fff4de5fffdf4980039311ffe6c31800083c2000a92a,
    0x2000e08c800032ee0003d47800017e9fffd8277ffeb105ffde91b80007f2a00052b6]⟩, ⟨19, 1, u4 98
    [0x1fd850a2811a9b2e04285a67fa5126201776a77fdb0eedff53a207fb3c9fe01d54a27ff6f3ae0110aa4,
    0x20262d9c7fe5aa35ff28a0e7fab4e5a00d4a02802baa6dffca5507fd6e7460135591809e5c160126508,
    0x1fba24077f576559fd013ca7f26b9de03a22067f2ee916004ecb180188a81fac07927f084f6e00f3f73,
    0x1ff5d7257f5995620791e97801e09b204fc2c67f338fadffa08f28160190a0226844801850ce02d212a,
    0x1f7614d2801c19ce015d6447f79135df8106a77e8990be00bdc0d7f30584a029570380dfc8d1fd7fc02,
    0x1fff047d8004f37dffb13ab8004d19e008719f7ff1e8f6011c1d2808c054dff90c677fb1f2b5fc132e1,
    0x200103547ffefdddfff28ee8005c2920000b7e800fbefa000c1c37ffbba51ffe988280041175ffc8728,
    0x1ffe77a080001f9dfff6e037ffe16e200096b77fffcb3e0006b7080008b85ffea4c580015092000cff9,
    0x8002228a00075ed8000b4fe00088758001f6060002d3b7ffbbf79ffdff6180018185ffed4d2]⟩, ⟨22, 1, u4 99
    [0x200db8937fb3f429ff93b3f7ff00495fe4e0fb7f9a58d20253dbf8089398600ddbfd7f6f3f4e041b05a,
    0x2003f9c480c0e981fdfbc167fd712fa02cdc947ee41e4602393598009f7ba011c97d7fa137ee01b57fd,
    0x200af5258025556a029a7bc80aab669ffe42398027eb91fbecdf47fef2871faabd777fbb79ae00942ed,
    0x2012566680babbb600e2d0f8075e3a1fb6c5567feffcfe002515d7ec5c9aa0071eaf80d8f9a2010b6fe,
    0x20174c038047e1b5fdf40087f9b7471fe168057fc1aaae01905da7f6d9559fe5ecd17ff16691fbef9c6,
    0x1ffedc587ffe8bd9ffc05748009787600415f9801c3c49ffaf93280679991ffae3197fd1d591fd3edd1,
    0x2000379e80009f9a0002b5980018d660022ed78000fdfe00148af80019efe000ac1f7ffe61f9ffff3e1,
    0x1fffc3eb7ffcda45fffee7d7fff688e0004aea800424ddfff5a3a7ffcf31a000391c8000d12e000921a,
    0x200076d77fffc299fffd1647fffd8b5fffa3a88001f56e0001e1680007445fffa9b17ffbec51fffe308]⟩]]⟩

/-- block 9 of the certificate -/
private noncomputable def bl4_9 : Blk := ⟨8,
    [(0, 0), (0, 6), (0, 8), (0, 14), (0, 2), (0, 12)], 96, 192,
    [[⟨4, 2, u4 1 [0x271ef508]⟩, ⟨18, 1, u4 2 [0x9bbc5d5204d929e]⟩], [⟨1, 4, u4 3
    [0x21e15d8c80aedd49fd0f557]⟩, ⟨4, 2, u4 4 [0x8651d14e03e10fb7f09d6c5f4b8962]⟩, ⟨18, 1, u4 5
    [0x215b343d819952d1faf00ab7e3aa5e601084ec]⟩], [⟨1, 4, u4 6
    [0x8bc8c2d1fa90bb67ff65901f4dcd4a81c18bf60b24d5b]⟩, ⟨4, 2, u4 7
    [0x219be76f807219220be344b7beb3979fa3a74f80793d5205467cb]⟩, ⟨18, 1, u4 8
    [0x8988993deebd92e81593e19fb3e7387e71cdf1f37b8c1818c87120d99e16]⟩], [⟨4, 2, u4 9
    [0x20494caf7fab4149fe951e6807d96b5feda6a57fd91912032af167fc0c895fc74418]⟩, ⟨18, 1, u4 10
    [0x8246e761fe4a827801b2afdfef95207f94bdf5fde8f5b7fae1306001d39b7f64a75dfff5eb2]⟩], [⟨4, 2, u4
    11 [0x204a1aff805d185e00505f38008ab62004d9a1803175f5fdea2a5802e668dff0ed107ff4b735fc3932e]⟩,
    ⟨18, 1, u4 12
    [0x1fcaf69580bed046012f0d37fa62425fefc8b37f3ee6e5fe7d9857ec0234e01510e57ed1bb71ff32ad5,
    0x20614c13]⟩], [⟨1, 4, u4 13
    [0x20852bb37efbf431fc53ea081246ae1ecb347e80dfac0dfb2907380b72581fdd77f780252771f156d91,
    0x89943b6205413e0]⟩, ⟨4, 2, u4 14
    [0x209343ac81a46606062123978db2ba2072ba9886c1eca60840f957fdeb4bdf4ee9477bdbd2b20209910,
    0x22989c08856ab531f9eb61c]⟩], [⟨1, 4, u4 15
    [0x20ca39bc802664adfc5e5267b9b098a09be019805ba996145b3cc803fb829f5d5b567dee079a01323d3,
    0x859d0c1e0b13c188072cf59fcf2026]⟩], [⟨0, 8, u4 16
    [0x1e604cd58308c8020bb7dd9824f233a04fac107f86238e09e19377c939211f93861e7fa2d649e83e694,
    0x21f196007f1ff985fbf66157f31b7d1f314069]⟩, ⟨1, 4, u4 17
    [0x1f8b03b17cccf9e208651277c908661f3b8d8281f362be00c6b4782320939f1e74337b15edd9f4a4ed0,
    0x8425c1860d86b617f02c81a1338fe57ed3ef65fc07793]⟩], [⟨1, 4, u4 18
    [0x203e9ea8807726f9ffc978f8327ece5ff8e1017e70448e017046f7dee1acddc2cfc482890d25fc94bd0,
    0x20d8c5ad7fd1a6e1ff4927a7de3cbae0869cbf826b183e0df4f2c]⟩, ⟨4, 2, u4 19
    [0x20ae34747eb0cdbe0bdde3c7fdcf77e04a10047d7a3c35f4a5b3c818325420540dd57e5851be046aef0,
    0x851de1f60b417aa7d55a0a9fbf07ca803760060787f5d807c3a51fc05f2c]⟩, ⟨18, 1, u4 20
    [0x1ff394457ae56d19f29d2fb8087344202d5271822f20e5f441cb97a911b16023db5e7d393b72015d416,
    0x21375e8f7fc8c625f2e20cb7f390345fb83c3980d0853a02f643d8288b7da003c5d6]⟩], [⟨1, 4, u4 21
    [0x206ff71f7ee26119ff9fd287f6654c60c4bc6a7e5292fe00e075d815817e600c34ef81239775fd3d072,
    0x8534233e03c17a18171bcd6091ddb97e58b065f519d8c8094d3f9ff9e5727f809615f8d0d71]⟩, ⟨4, 2, u4 22
    [0x1f74817c7f751b25fd3b4b580776a35f7a975480698d620135b1180218c5a06834457fedff61f6f6439,
    0x20574be67f51a9ca027f7387fbeaf05f65ac9c7f2bd961fc50bf77fc1b531fd5162e7f298299fb1c89d]⟩, ⟨18,
    1, u4 23
    [0x1fdf357a81aca0a600ddbd481ceddda04c4e86813c2479ffb71e881ce3a16075a9087dc01e8e064d252,
    0x201695917e8579c5fbed2cb7e3cbf2a083e0ac80c6c60e00a3dff7f5cc4f1fe0b6408049f2620a5e9ca,
    0x208b70d8]⟩], [⟨4, 2, u4 24
    [0x1ff2df008008a2ddffbc2047fa9046e004e9017ffb895201a8fc67f36999a019cde8804e99f20227987,
    0x1fe8314181104a09ff4eaec806a997dff6cfd9805c169202095887ecd97fe003ee9e80ee3b5dffdbcd0,
    0x8052bffa0151e1d]⟩, ⟨18, 1, u4 25
    [0x204b077d7f0cc5f2014e1e480a39f1e01f04227fe23f2e0243504801b669e001a3587f05fe920079159,
    0x1fe5e6767fdfa35a011d5597fd3818a00337547fd2fc8e002e2a47fcb9db201e073f801f9e65ff45233,
    0x200871507f8991b9fcb402a]⟩], [⟨1, 4, u4 26
    [0x1f7c6d2c80b420a9fdb599a7f49bfce043fed77fd4f49200f2a2b805ece8e151bf547ec2071dfde03e4,
    0x200e5d5e7dc012de05192157f8c0df1fbf07ab804dc39e03aca7a7fd02ebe038bf087e9bd7c604df74b,
    0x80124a2dff3ec7180ddb5520a3ab28]⟩, ⟨4, 2, u4 27
    [0x201c9d987fb2a04dfd5f75a7f066d16010b9078250a8c202b27d980158449f76e5d67f3fccddfdecad4,
    0x203a0bc6833d78adfdea8837f646019fee66d37dbdbca9f8505c28128dd4df8a28bd8055e24df6a2ea0,
    0x2015f48a7fa2e0fdfd6cfd7805604fdf727431]⟩, ⟨18, 1, u4 28
    [0x20a3d1ab7f677faa038c0847ed6731dfd476277f86709e01c90d28149c1d1faf6b687efeb831fe3014d,
    0x1f728e6180a777fdfcdfeb5805bc8d2020afe77fec92f9f3d404f813b65e5f91c41a7aea540e00fa87b,
    0x8017ff65fe6a901807934f202604bb808eb0e608ecac7]⟩], [⟨4, 2, u4 29
    [0x20293209805020edf95deb78136afda019e82e80915e8e07accd57d3943ca010f8a481fcb2adf23a983,
    0x209836797e9ecd75f6a6706800152e20b4f70081c82e55f3f2fe581d5327a080d2dc7fed1c9a0b41bda,
    0x200791857fecae1a06215477e4cacf1f6444c27f2d7c75edf8113]⟩], [⟨0, 8, u4 30
    [0x1fe5a998801967adffed68b7f6ee252024c1277f75c5adfd3f1cf8107c4d5fe13a1280929c7a0740d9c,
    0x1fa8c1237fa1fe36005442d804e8759f75d8fd80d42a0e010ab3b813ec145fae2c037db8cdd9ff6f5ac,
    0x801200860004aef8007400600b7c6d7faf0a8a001e1ca7ea1c25dfb74024]⟩, ⟨1, 4, u4 31
    [0x205f5a3580b078ba04d02197fcf63ba0901a0680655731fff81f98076ac15fda551a813400d60a9f27d,
    0x1ff645577cefbece035516c7e086acdfadf0667d9c573e08c123d7ea6ecfdf83a12d7e8d94da01a748c,
    0x200ed2848033f15200d1e877fba27760b7e0e07ca24571ecd57767ee2f12e007c1be]⟩], [⟨0, 8, u4 32
    [0x207933f681a7a43a048fe4a7f9d9f19ffce1b77e8ec8a6070cbc2815d2109ff6479881398bb6076be9a,
    0x1fd11e097ddbc4420799d207de3505dff9e5fe7f1a6be9ffed91c7eee5ec1fec2d7080894d39f8fb3ba,
    0x800fd68600511e7801202d600837797ff8b2d20576db17e6e0319f733ddc7f6040f1fe0eb90]⟩, ⟨4, 2, u4 33
    [0x20490b7c7f910db1fe7de7a7fd712c20003a42805ed09dffcd4e47ff4ec31ff7497380702cfdfae08fd,
    0x20221aa07fc0759a0472e0e800c919a04ea3ff7fa86b81fe8912f7f6fd83a033f3af7f8d6326013bd5d,
    0x2000e3928000502a0019bb4800312260027a717ff0dabe014b2a47fa79d69fdd48c67fbe9ed6009f788]⟩, ⟨18,
    1, u4 34
    [0x1fc863c480415c5dfe58b907ef524da00cc0bb7ee9c246028b91c80d4175e048ec0b80cb29920200985,
    0x1f972e227ff520fa023729b7fa49899ff8cb398194fac9fe6e3fc80ad97c9fb16cf3822a92b20009abd,
    0x1fffb52b800502f5ffde7728001e642002d5868016f9a60115c127fab4135ff4c3b47f1ff55df9d58b0,
    0x20017cba]⟩], [⟨0, 8, u4 35
    [0x1fc878147fd4f779fdb7bf2802aacb1fed245c810f5bc603ecb0980ccdca5fd2505d803b5cb5fc9a336,
    0x20143b3d8128397605bff6180d0ac4202d27cb80b16741fb3b4da7dcfd0c60434e527efc35f6026f784,
    0x200109317fff7171ffdf45c7ffe6cda003032780050902002f55d7ff61cb200dabbc7ee93215fcc38fc,
    0x800829960005495]⟩, ⟨1, 4, u4 36
    [0x1fb1bc798016995601b1ecf806b37d9fd577b880c1199dfd9c65a8121d48a040a3957e6fd8f5ff7cb5f,
    0x1fb25f5f81281dee02691247f5a386603e4dc9803d6d76062098e80d809da00f337b7e9f1831fabc751,
    0x20001f9f80004361fff5e857ff8827e0029fea8005367a01b4c9e7f91e625fd2dc6680527239fc2bcf3,
    0x200180f67ffd6619fffbc06]⟩, ⟨4, 2, u4 37
    [0x2016702682160d15feceeb68071146e018524780f73fb607c6ce87f51a9ea0218d427e7e59e5feee765,
    0x2004f43f8079effa06dbd458222449a080af217eedcc860444a708154ac95f2bfc6e7f4383e1f8e278d,
    0x2001ed9680087239ff9e3317ff0eee5ffd944180191b25fb63a2281504e9e0907f2d7ec3e761fbf0b4d,
    0x8005da0e000e65380036a6a00012ef]⟩], [⟨4, 2, u4 38
    [0x1ffebb2f806f3236073008380734f2dfd3ebdf7fd09fedfa5c38b82d5828600235a17eada54dfa1d082,
    0x202ac4d380213d4dfef01957fc36e39fd5fc078011cf9601281037f7ac979fcbae6b803eb70dfb04fd5,
    0x1fff34c47ffc8c12002fe0680087c05fffb2b47fea8301fffc6f17fe9b672008b46d7ee7c55a019b54a,
    0x20026ce0800071d1ffe62e88002b052001cadd]⟩, ⟨18, 1, u4 39
    [0x205231837edf0f6e024a078801bf87e03f714a7fb05959fe3e5a080a66989f9b77807e7a77a5f93def7,
    0x203695cf81d3b3ae05378627ed644e1fa607f9813f5e26037b85180d0253df408605810bff7a01f2098,
    0x1ffe7b547fffa37a005423680135b720018f967fda3162039131f7ee77f89f9c6faf7ff79ea600ed5a9,
    0x80097bae00386f07fff51a9fff484a7ffb7b4a00017fc]⟩], [⟨1, 4, u4 40
    [0x203ad29580196e01fe07f4a7f00a3aa003ff8880890371fe52e9c80484795ffa2d3f7f0679ea03187c7,
    0x1fdd820b7e5f435a01f981f7fee2a9e073ecda7f7a7f75fe0e36c7dbef07dfd6d0547ff3871600ca58a,
    0x1fffe18d8007074dffdb8687feb2ad9ffdc6ca800eb0d1fd2c85680e9e59204d45c6802b17e1f9c9f52,
    0x200163b67ffa316a00016f3800371ce00006ea7ffc66a9ffeebfe]⟩, ⟨4, 2, u4 41
    [0x2004cb017f5b9281f88b71c7e94b0e1fd428887fbee6a600bfaae7fce037e05c578a7fd7a839febd3e2,
    0x1f6b70348038ffca0196278815b31620875c4981edcb8605895ca804fe5e20054be4808f2111ff60200,
    0x1ffe16938008b2b200153837ff9b3a6003ff277ffa1b22039722f7f1b8f11f8acbb281fa0cd5f97cf83,
    0x80090b620006b5e80029fbdfff61c77fff3b1a00257457ff6a8e9fff707b]⟩, ⟨18, 1, u4 42
    [0x1fe1b36b8092498dff2cfd77fdf6982021500f81b88fc60268ffd80604c69fe4768e7fcb6d91fdf089c,
    0x1fe6cb2c7e533755fc29c1581545ed6062be46818a0e91feec7d77dcc64ddfd0df537ed68f45fd70a0b,
    0x20001f798000d36a000ff3a8003f732006eebc7ff76da2017aa267f8e05e1feaf8ee7e6055bdfc08736,
    0x20017d7b80044c820005dd97ff8a57600057847ffc90d5ffec0e0800914520012919]⟩]]⟩

/-- block 10 of the certificate -/
private noncomputable def bl4_10 : Blk := ⟨7,
    [(0, 0), (1, 6)], 0, 64,
    [[], [⟨0, 7, u4 1 [0x21be8c30]⟩, ⟨2, 7, u4 2 [0x88a5ab72041c126]⟩, ⟨12, 7, u4 3
    [0x21ec00bb833bfc51f86cfa3]⟩], [⟨0, 7, u4 4 [0x893789f60534bae81741e4200350da]⟩, ⟨2, 7, u4 5
    [0x23a42475834620fe003ce18823ce0c207d3730]⟩, ⟨12, 7, u4 6
    [0x895aa6ea1dd2639847bd45a03ad57982ae666601d0adf]⟩], [], [], [⟨2, 7, u4 7
    [0x252b65d37ecb0569e070bc875b773f1fcb15657e630f25eaee4bc]⟩], [⟨0, 7, u4 8
    [0x818d7709fe7379b7fe4c11dff7fbb2800acc2dfff5ca27f169829ff09092]⟩, ⟨2, 7, u4 9
    [0x2159ef498789ed11f4a46707f506cf5fc2cadf8085a65e011d04779878399f942d3b]⟩], [⟨0, 7, u4 10
    [0x9fc8abe5fc6a5a47e4fc2320fb1d20788c0af5ff09b617fb67ad6004ac3e7ea00e7dce0d6d5]⟩, ⟨1, 11, u4 11
    [0x25e75fa994cc1406088b40c80d0427e0aed688726ed425fbc6b9189aa54a5f64201380d1bb75fd1fe64]⟩, ⟨2,
    7, u4 12
    [0x2083210c82c4bdc5fa838267e85bee1f88a1c3811ace15f35225180b932420e0a627779c3fedec4e153,
    0x272ecc98]⟩, ⟨3, 11, u4 13
    [0x1efd11ec8356eacde07442476bb6c7a3e0e27378c897da03bba30862e3681fb1a4028423c5f21001dda,
    0x96f8571637b5421]⟩, ⟨5, 13, u4 14
    [0x2164c9f87f920581f5c702e7d21ddd6208a8917cb298b5ff1b8a482bba5aa174d8db82e2affdf9206d2,
    0x266b177e83dfddde1b199fb]⟩, ⟨13, 11, u4 15
    [0x1e9bf4507af0566a0e37e19838eb5ae100bbee802625620c820be7c47f53df2ea9587d4291fdefabcf8,
    0x9984123dc3c1c297fa78039ef2740a]⟩], [⟨0, 7, u4 16
    [0x20a6997380a210ca03dd034812703da07ccd917e33f9a60d90d327ea9d5f60895fc67b7a247e1269639,
    0x23ad27b67c962321fb527037fe9d3c2077573c]⟩, ⟨2, 7, u4 17
    [0x20a0be417f88856dfe5b9317f0587a20f026137f5c867dfd29c43892a789de678e2f7e7d26edf5f3abb,
    0x880c3012124c1727bb755e5f2c42c87bad965e0170eaa]⟩, ⟨12, 7, u4 18
    [0x1fad39a57e4c8a8a02b8a8d80a5190a094b23d7a6433d2033a32d81540d8603442037501f3920451dc9,
    0x21f28d2b7f9c79ade3d317e7eb95169ffb52dd7db6617600a2664]⟩], [⟨0, 7, u4 19
    [0x1feaad527eaa3939ff7fafe804b147dfa0104f8232c4ee063b1597ef97d52010492e80a71b860649e5c,
    0x832f65d603826837de41771fd8c9c782cf223a0100f4582bb5c8dff47193]⟩, ⟨2, 7, u4 20
    [0x1fbeca547fd62fd60af56ff83ffee25fb4c63880b691d603a6d617f0485d9fd836207da0ba71fcfe873,
    0x213f3f7780d7a395f5f6f1a8090983604434a38075b14203b1c5f8029a3d9f8e7f98]⟩, ⟨12, 7, u4 21
    [0x1ff750337fe3ea0e00ac79b80e9397e07c07d67ee7cf89ff04db37f59a6c9ff901837e4828b5fda60fb,
    0x83347fda0a19e2280c08436049a28f7e2fd00a0db4ab47e25f76608884d67d9dad3600961e9]⟩], [], [⟨0, 7,
    u4 22 [0x1fff2b2c7fb3264a0060db8804635f9fe4d3848010a6d209f94cb7fbf03d1ffb0de67fc1eef1ed71d29,
    0x208db198816d68620491e1380c160c603d93627f39c3cdfd2d6bd80501d3a047475e7fc3ee16003862c]⟩, ⟨2, 7,
    u4 23 [0x1fab77ac80e2b6f9ffb639d7fff35d600c1f36801db4e9ffd04df80abeaaa1188f29811e7aa5f98a95e,
    0x1fb1e264800ac27601e5d867e552ed5ffc51fa804b00e9fe50244800cd299fdca7c47f9fae36025552e,
    0x20a78fd3]⟩, ⟨12, 7, u4 24
    [0x1fe8bcbe803d86f1fff315c7fffede203579d77e754d45fab92fe7ec524c1fb7601383f7963e037ab8d,
    0x207b746880fec08df8770157f13349e012b0687f8949e60343b9380ad3aa1fd76f347f8e3fb207189ba,
    0x8198783e02ef2a0]⟩], [⟨0, 7, u4 25
    [0x2077572b7e98219600fe5167ef849ddf0e004081890e55f894ca286f7d022197dc928370513df6a5830,
    0x1f7c45657c85c56df21366d84b216b1fcf928084ac0fedfd003ae7eda7a75f578cff7cfa72c1fd9bb6f,
    0x21c9f3788244d6d5fd377d4]⟩, ⟨2, 7, u4 26
    [0x2007b99f7fe4e9c9fff4e207fe454fdfef575c801621d9ff9125080768fba01c375d8046405dff54e88,
    0x1ff797567fb97f05ff0a6bd8053bc6dffe6a35804e2d05ffd6d5d7fe74489ff412fb7fcb6fadffddd9a,
    0x80f019be01e6572802c9b99ffc4936]⟩], [⟨3, 11, u4 27
    [0x1eba9f63833e2475f7c67667cce19c1e9abfa4786bb0f5fb1dc7a89dcec1dec1d6597ce360621807839,
    0x1f0bf9097f4b89bdfa8ad8981279ae9eb1096e7dae2dce0bf3e65835917461b90c8b7c89b871fc67208,
    0x22ed9fde8035eef20cb1c7e7b8b24e1cbd0a30]⟩], [⟨0, 7, u4 28
    [0x1fb3a289814f4b9dfe5bff47fa3b5020370e048069be09ff25f027dff225e04b990880342fb1fe08e8f,
    0x1fdba7a97e8a7ffa0a27709818d2fba073c7038160345dff2b2d18144b612003d95180572332023cc71,
    0x83fd9cc9ffbafa27ff8e7e201c59ae7fb590e1fe27835]⟩, ⟨2, 7, u4 29
    [0x204c08757f3d154601e24f38036d7f1fef5d8a8097b225f47022f7ef96ff202f59158028c131f71e032,
    0x20c08a507f68571202590bf8368410a06bde2282a23e7dfcd8e0b811efd0a002ed9081fc4671fdc0669,
    0x2129c59682140b9e02115a58014b25a02c0b017b4934ee0a9ce25]⟩, ⟨4, 13, u4 30
    [0x20bc4ce97e4cdb8dfb632af7e86fb69f6d95c77f8ca6ce007bb037f3ef33a005ef337ffa34b9fb41811,
    0x1ff6f09c838ed4220f806c87e04701e0a3d09a80885951fdb95e07defa5f9fe60ce5824772b1f91613c,
    0x84ad35c9fa6fb7080c4fde6090de807ff1c6d5fafc4ad82e09aa6075e48e]⟩, ⟨12, 7, u4 31
    [0x2069ee427eb13d1df99faad7dd1cf1a0058a2f7eeb6101fb83fba7ef2b5ee0301f3a80e0cf9e00a5a43,
    0x209242bb7dabb729feaaf3e7fde13ae044413e8021d801ff7e4157f5b8241fddbb308206f0d9f83d865,
    0x20c6b6657e6be62203ac20480f263160256849800203ce045b75e7b87a0ee0d9e28b]⟩, ⟨18, 14, u4 32
    [0x1f8fa07a7f6146220217313805a693a0ad60ff7fb84eddfb1f92682014ffe04ddb65805d830dfe12427,
    0x200960db7d6922b5f9f0b7c833a6e61f7ae94580ab89120352411807426be09574c97cb94231f8531db,
    0x804d460e0d4615e7d198c15ff73a9e7a9e3b81fcd384e80352bc20d92ecb7de1d401fe966e2]⟩], [⟨2, 7, u4 33
    [0x1ff984b67e3297b9fc996737ea0f02dfa8a49c7eae3df2019545882c618a2008d7257f602d65fd461bd,
    0x2020da8b7f3d73c6057dc518226cd35f335d267d04556a01a96977defaeca0197a107d5dcccdf9d57e5,
    0x201597ca803fbc85fc8954384894bc5fadf6ea81c657ba00b5b74800b648e01cdcc17f0fcbb6028d2fa]⟩, ⟨3,
    11, u4 34
    [0x1fe2f81b7e407151fb2729a7e5d3732007741b7ea5060201056b0809795fdfd1b1817f78d3a5fdd10ae,
    0x1fefe7d37df17b21f9ffa7e809c5be5fb26d3f7e13d5ddff34da67fc960420c557e77fb0e499f27742c,
    0x1fdb024e7edce5220bc41d67d27cea213f01cb81bc856a077e70d7fa7650deb8ad938633e22e0d0a529,
    0x2022f389]⟩, ⟨4, 13, u4 35
    [0x2049dc777ed4146202e8cfd806acb9a0888c8780c19bb9f6d90a17f874e65fc6971680a59905fed0bca,
    0x1fa9a4927da4ca7e07b7f3184d7fbde00dc2bf7f245159f96d5e279db51a1eb8a4a17d03e87205c9083,
    0x200b6c8280222225f94075e81b4d4e5fd5f16e801968e9f528c537fc3ce29fe07d59813ae4ce0b3aa3d,
    0x801a094dfff74fa]⟩, ⟨5, 13, u4 36
    [0x1ff4343080fbd389fc648da7ebae5bdff32ba8819d5019fb865397e62e435fe6a8787dfcdaae059f072,
    0x2067c3d18044e33e065155780fd2701fcd345f80c12ad9ff1115a8057d7ba017d3967bd4d4a60771102,
    0x1fff11907fe35ad602e44cb8007d309fc78fbc7fe641d204b7ce480377a2a00460018274d8a204bb6fc,
    0x20041eff8001e8b6002f6a3]⟩, ⟨16, 13, u4 37
    [0x1ee6d5b382b65c1dffff21b7fb7be81eec31e280cac192027c36580de2049fc1bf9f7f52ce05fab4749,
    0x1f48fdc180d51581f776e647e8c3a120331ef481a187b20793df782766fa2100a06180736f5dfcf37de,
    0x1ff3a7387fc13c3a03fbe017f0b065e05e79257e7f7b9e0f8ef008004a4a20e65cc980b49c11ff4cffa,
    0x80127dc1ffe4f1e7ff594ba003879b]⟩], [], [⟨0, 7, u4 38
    [0x1fcc5dec7f95a755fd35d8b7f6efdbdfb3cbe57f5c9a39fdf7a4580281e11fbf405b7f34510a01ae123,
    0x20094ebd809ba7ca031a536803fa48a00c4c947e5507d602df8b78041a50a047ce247efab2e9feaade8,
    0x200a28d98054198dfd3003e808efe19f947da87f7da7c1f583b9d7ffa9595ef89ae07d98890204a3340,
    0x2002fec97ff3fb86001415580017689ffa5e40]⟩, ⟨2, 7, u4 39
    [0x1fe5c95a7f42bf69fedeeba7f83de65f9c538f7e510cedff8fb767fc6f8ee01cf23e8019fc85fbc84cf,
    0x203d6d7a7ff1645a05a22eb7f7167a1fd8899d7fe028ce05d28f47ebc9861ff2f2b07fc1dda5fe0782d,
    0x1ffdc6a2801edee9ff159357ee175c20349b1b8017a799f9174057fcff3c6039d07180175365f9c03cf,
    0x80040ed9fffd5d77ffec33dffba3927ffb7fb9ffd347e]⟩, ⟨12, 7, u4 40
    [0x20582bc97ff1c799fffa9eb800eba3a03a7676811d975dfc2b12980611c6a0391860802d1685fd44f04,
    0x1f6a916b82c833e601ec4367f413405fdf77087fec2ac2040949980709309fde81e5807d0186005e36c,
    0x1ff39c487fcac1aa03cb6587e14b8ae07b96e88109dc8e039394c8052eab60626111802afe1dfc48401,
    0x2001844a7ffe6d9dffd57f57ffa2ae1fff9b6d7fedb56a002cffb]⟩]]⟩

/-- block 11 of the certificate -/
private noncomputable def bl4_11 : Blk := ⟨7,
    [(0, 0), (0, 6), (0, 8), (0, 14), (0, 2), (0, 12)], 96, 192,
    [[], [⟨0, 7, u4 1 [0x2186b360]⟩], [⟨0, 7, u4 2 [0x8965045206247b4]⟩], [], [], [⟨0, 7, u4 3
    [0x22062b2c879519aa0216680]⟩], [], [⟨0, 7, u4 4 [0x8ea17fb607bb9828176c7adebc49a2]⟩, ⟨1, 11, u4
    5 [0x2200c56288e046f60cd0a57845cdec5fef1e7e]⟩], [⟨0, 7, u4 6
    [0x8a1e24cdf8234767ce850ca05e3c937e47bb65ef49238]⟩], [⟨0, 7, u4 7
    [0x206a19c782c87e6a0bf610e80162912065d5797d061b420a7d939]⟩], [], [⟨0, 7, u4 8
    [0x815bb17600ba97c7edc88ce0466b1780b4d24603781b580895b820da039a]⟩], [], [⟨0, 7, u4 9
    [0x21326f517ff9ce21fb4f18681843c11eedb526840d035a02cc11e7db3d7d20b1d417]⟩, ⟨1, 11, u4 10
    [0x832da38de4be2ac84f74d7df50ae5f84c3df91fac24c384c7ca91f08dc3c821f48860a05798]⟩], [⟨0, 7, u4
    11 [0x2106965e830cacea02b954a858f7839f56f9c1801d22b1ff866a5802d897a00ccc927f9724c9fd642a6]⟩,
    ⟨4, 13, u4 12
    [0x202160d27f98fe45f64f38280fff8fa09388998018cf26006e943801fb3aa068d0dc8013611600310ee,
    0x2004795e]⟩, ⟨18, 14, u4 13
    [0x2000190f827e337a0db36907fa618a9f9dd32e7f9779a60a20d0f80e5201df7e62e97fad9022003acaa,
    0x803ac6a5ff9dc37]⟩], [⟨0, 7, u4 14
    [0x1f9d09528154c2c1fffe954812c1fc5fe067778092a6cdf7521fc7df61991f98c4ee81061c99ffe3f87,
    0x2004e6fd80226789ffd1722]⟩, ⟨1, 11, u4 15
    [0x1fe40b927eaffba9f6c28bc7fcc0b11f8e9afe7e82535e0d79c887caec2c5fa59e4a8068d855ff34616,
    0x80163cbdffef6f67fde1ca2003a230]⟩, ⟨4, 13, u4 16
    [0x1f62be657ff7d22a0cda28e80ad4a69f4ff64e7f3130be018d23e79f2649e191ae20812b71ae04ead39,
    0x200282da7ffe6a9a0085a8580034341ffc522f]⟩], [], [⟨0, 7, u4 17
    [0x1f7d3fcb7fbba2ce05d9d35827ca86602dadb57f7b8471ff2e4277f35eb81febee62819904f5fd94885,
    0x800ad5be002a46b8002c662009063f801768a60014ccb]⟩]]⟩

/-- block 12 of the certificate -/
private noncomputable def bl4_12 : Blk := ⟨12,
    [(0, 0), (0, 6), (0, 1), (0, 7)], 64, 128,
    [[⟨16, 3, u4 1 [0x2b7a7b25]⟩], [⟨3, 6, u4 2 [0x88d622f201bac0f]⟩, ⟨13, 5, u4 3
    [0x21f21bff7eeec312000dac4]⟩, ⟨16, 3, u4 4 [0x87a53f6a031e6a681d0bd35fbb57f9]⟩], [⟨3, 6, u4 5
    [0x22e943b683819f7dff426268151d599f9f6c13]⟩, ⟨13, 5, u4 6
    [0x8a0f5d2e019289f821a8ccdfeee7107ec3f43df21805b]⟩, ⟨16, 3, u4 7
    [0x2247bffa804b9736144d42f82b7159a1064b39838e17be06702e6]⟩], [⟨16, 3, u4 8
    [0x81f8363600c8789807addb5fcd9d57806e9675ff96c067fc1af8dfb92628]⟩], [⟨16, 3, u4 9
    [0x20d0fdd37fefe86dffdd60680b43631ffd349080378505fe9603d7ec59575fd93c53]⟩], [⟨3, 6, u4 10
    [0x8fe17a1201bb6857ef76c55dc6a4a27eb7998207f05468212f1edfb95a33790155f1df2507f]⟩, ⟨16, 3, u4 11
    [0x22e595a3827a54b20335501802a3f5e00743ae82e85821eb523307eeb1d65f6a24277e66f399fbc8329]⟩], [⟨3,
    6, u4 12
    [0x1fc19df87ecb72adfcbfa4b80c8d9421802282814a33edf929d5679fe093602b9e888030f301f2a1c23,
    0x2249e05f]⟩, ⟨13, 5, u4 13
    [0x2076431d8042106e02171c680321475f7a22567f42f55a04943e280085a71eb4dc1982b5cb91f6f49cb,
    0x85b7bce604a734f]⟩], [⟨0, 12, u4 14
    [0x1fb46ede7d6fee05f92aade7d48d781fc262a97bbefdbdfbf80937e1240adfac2daf852f5565cedcaa4,
    0x230be9eb7f54b4f60a522bd]⟩, ⟨2, 10, u4 15
    [0x20cc5def8446a64a0555c5f7d83c6020320813846ec2aa0470bcb83d75316051fbff7dfe227a06e3318,
    0x9437fafa0d18a8b819cbb89e351e59]⟩, ⟨3, 6, u4 16
    [0x21cc3c52891a191a0622f9180f17b4e19d15fb86f40c720b5ceaa7d55fdf1f5a7e6a7fb68855f691123,
    0x2506576c8d17e021fa3fd626e8f8ae1f2a56c9]⟩, ⟨13, 5, u4 17
    [0x21fd5118805d93560100d0b7e8926ba11d3f097bc33a660a1471f812645eddbe1ee77ed5cbb1fd9d1d5,
    0x8855751a1053c0b85b359d608306da7a3c5335f4ebf1b]⟩], [⟨3, 6, u4 18
    [0x1ff4907a826635c9fff416a7fb7a425f94b27a8204536df6420857d1cb125df0cc6b8209c699f8a3906,
    0x210998d57f84e09a0a12dc080069bd60572e9f7de352a605e9ae6]⟩, ⟨13, 5, u4 19
    [0x21245ee27d582995fb395a37dfb695de8be8db7f4aad8605b09677a8d9041fb8de987922a16de98740d,
    0x865f0d6e074d9527ccf51fdffc935780508d9df8b09ed7d9544e6032e97e]⟩, ⟨16, 3, u4 20
    [0x1fa2cd50845775e9fdc96db7fc4776e0433cee7e27c7d60061e437a65fba9f846ae57e28e1a9f6c5780,
    0x228992ee7ccd4f7a0b5e51380279945f6d7ff78315ddf1f6ff242815d7125efbdacb]⟩], [⟨3, 6, u4 21
    [0x203dd6ec7db9a8be0e80bc781ca70aa13ea22780d2d761f9792fd7e442b8a04cb76e816ab0fdfb37298,
    0x87f990a1f3974518482ec76039ccf680060d0df4f2bd97e1d7f79ee812327e33a5aa0fa0091]⟩, ⟨13, 5, u4 22
    [0x2072c4bc7f01cc1e06bce858128f031f75b5f37ccdebce02a3fa87f616bc604825ec82ac8265fc13051,
    0x21e80ece7eebd485fe2beb07f213c01f705baa7eb03175fcf38567ea9b0d9fd894b583c3d10dfad39dc]⟩, ⟨16,
    3, u4 23
    [0x1fac114d805c098201a3571815de9de0b298028004f0f9f92b94a7e6b72be017f477814801e9e7cc2e8,
    0x1fcc05af81ef6f1dfd073637df4657dfb6603681e2543201db1407ef72001f2a57fd7f7d1b61fe537b1,
    0x205d5946]⟩], [⟨16, 3, u4 24
    [0x201326197f90ee6dfcfaf527f1ff301fd349c0804281be01d62808050cf79ff1f71a80a7ed7dfdbc84b,
    0x1fe69fa37fec74ca02c659a7ff190a5fe041f5800beaa1ff3538c8022e6b1fdd06867f8ee7b1fcb6fe0,
    0x813f204601fd766]⟩], [⟨3, 6, u4 25
    [0x1fec32b8806bdada03ad8b48193f2d1f4c08ca7df0768200a1a848017d64a0b4382180345d5a02139d2,
    0x1f81a82b7fe1fa1a083895b8029d5ee02a60e3829dc06603248328064154df8ecbe17f2d551e09389a7,
    0x20780dd2800d7f36008cf15]⟩, ⟨13, 5, u4 26
    [0x203c68887e326cb5f273f057db4450dfca7b6d81e9ff4e07033837e738c1203bd5b1864eb9e60339962,
    0x204395e17d748c4a05a919d7e138d16086fd8781043ebe08ed6417ef9ac71f12addb8184f40a073f11f,
    0x80265b2dfef60227e445cb60073230]⟩, ⟨16, 3, u4 27
    [0x206d32bb7f6db065f2c31a280736e52009a6587f580e6df5dad1680ff6fd20480bf4817be46df549655,
    0x20055ae87bd0d9f5fccd74a80baa68204af4c281284ea603a7f3280ff420dff664ba807c23da02950f3,
    0x203a2b2a81590ffa002c0a57f5acbce03a144c]⟩], [⟨3, 6, u4 28
    [0x1fde1d657eb770de0bfafee821283d20537c917a956e5e0a9916e81694535fe795e87de83c0205844d6,
    0x1fc46e3e7eea7a85e07d4107e054dc5e1286467d5810aa04b282d7f28c8aa02d21a87f159ef1f65d6f9,
    0x818dffb60376a4f7fbb0ede03458747f85b235fc3d060]⟩, ⟨16, 3, u4 29
    [0x1fb33a248117d41df9173cf7fa4a90a0cabda2800ecc12043cf80816cb3aa025ef7b7e963b39fdf732e,
    0x200eb0a87ed3b5ddfd5bebe8005f3ba03fe20b83d071de02188477be9f5d605515f48087cd01ffb5ed4,
    0x2005d73c80d1d75203261ed805b6addfde59d7805cec220697d96]⟩], [⟨0, 12, u4 30
    [0x1f8d92e8808e6e5602eafe381b202bdf1eb2957e166b0e0ae060080aa7f3dfa3f35d7f1b79ba05b6ea8,
    0x1fcb1ece81068c7a030f38f7f547bb1f4b5a477acfa98a07558a68127aae60a7a1897ee6cae5f7b6dd3,
    0x8070e241ffa45c479965869f48795181d835a6072a16b7f061fde0ae3cc7]⟩, ⟨3, 6, u4 31
    [0x1fcdd6e3805816e603af4107fd2b0660ba8b9585129b31fe4a8117d0992fa045f5b5814d00ee0a51457,
    0x1e1b3b107da4fae1f2b7cfb7d93449e1126ac7794203d9fb5cdd68046f79e02fe05c78e51775fbffd58,
    0x20136e867fda45ae0085433820ce889ff2a8ce7db4f96e0ec912a7c28cf5e135c094]⟩], [⟨0, 12, u4 32
    [0x1f1979e2800897d9fea143980e4ba35fe60a4380d50915fde411380fa8482031ad3f7fbfd3e5ff6f515,
    0x20773212801e78e2023007f820ba8c202c0a4c7ed94f7a064152980e7c04dfa4de86802de7860011a62,
    0x800df5adff7798d8003fdf2001541380a4d8760500b6c81393905f1e0085831c2f81feb802c]⟩, ⟨2, 10, u4 33
    [0x1fd017c27ef2d679f96701a7e0c7275fa50df17f8f5809f86815980ee6245ffb16b07f3d6611fbea17f,
    0x2030ec1b817370f5fd1ca9e7ffbb0f1f12e0e67fb9998a04ea8587faefea1fd005f67d459736011754e,
    0x20039cf87ff87aa9ffe72b5801027e9ff886047d1e95b1f9d7b0c8075eab602d4e447e8eada9f1a1cd7]⟩, ⟨12,
    9, u4 34
    [0x202a6c3f7e0392520506fdd7f709ec1fd3de0c7efcbe99fc39f5080dedf2e03f71067f706fddfecbdea,
    0x1fa627be7e7d3845fb65faa81367c6e05e83fb7fb7bf5dfb9d930806096adfccac7b7fdda0b1f7fe757,
    0x200009068009c24e0009a6e7fceaffe0052c07834b34be06c6b027f4ecef1fb4198d829c77b200fe5a6,
    0x20023c19]⟩, ⟨16, 3, u4 35
    [0x20114fdb7ef61a8600255597f6d81d1fba13cf809c1215f8dd4708077e655fbe7c2b80117519fe60397,
    0x208ab4a27ff3f3c9fefa79a7ef6c411fdce968800ba8e9f724782816400f9ff366f27e50300e00d9609,
    0x2002f2217fff126a00113407fcbcc91ffe6ff681c5c33603da4467fb639b5fe2bcce7ec9a941f51bb3d,
    0x80081965ffee1e3]⟩], [⟨0, 12, u4 36
    [0x1ffd718e821344fa01186e57f472db9fd7dae08005fcd5ffc455d7f42873e01c4ef47dc76545fe5087e,
    0x1ff3fa9f7fcc277dfad6d758099e04e0331ca981c115c5fa36b958145f6e1f14d883801a4c3df67105a,
    0x2000c0e180013112000b0757ff3935dffeaa487f658831fd0f7277f7a3099fe495997f2fb1e9fdd6c8b,
    0x2001adb68004bbb200038cd]⟩, ⟨2, 10, u4 37
    [0x200668fc8023c9ca00eebf780893151f92d8c37f1549adfcb28467f4c1019fba6e988000b8c602ab939,
    0x20c6ba088000fcf602ec8807f17590a056347a84fc19b1fb338d580e700f20058bd57f577dedfdb9f1a,
    0x1ffeb2768004bf21fff0eb280030b060010acc7f9aa195ff101b380210565ff040cd7f6e1c8609b9ad0,
    0x800a5306000343f800794a5ffe81a2]⟩, ⟨3, 6, u4 38
    [0x202e1b8e7e6a2bd9ff98c1980fc2a1dfda834181d7bfb603e5b9480882ca1fea413e80ca2b99fc83eb9,
    0x1fedde6e819736f602372a67f4221b9feed6b180661e9e0ea020c7b35ddd1f8664047f19611dfd109d0,
    0x1ffd6f497ffcd4ddffce9cb80051c51ffc9c42808d5ba6028276e8076ac8200251ff7f30ee05fd87fba,
    0x20024f698006623a000294c80017a92001b141]⟩, ⟨16, 3, u4 39
    [0x1fddc1c17fb693f201804f9810b9cf9fee232d7fefd62e049b37d800e9fea047cb387fdeb02a015b9ac,
    0x1ff64bce8131ff0201316547f899b89f862b0d8063d6a5fd7ffe68041871e0121b2f80a0332e02b7718,
    0x2000149e8003d0c9ffe86f17ff8728dffe9368819d206208f321b81d3cd15fed5e3f7e1e905207bf4c9,
    0x8004fb05fff132880048851ffec3058008911a0002c2d]⟩], [⟨16, 3, u4 40
    [0x201092997c71fa55ff68c84805ed58200dfdcb80667d0dffd23dd7f5f7e7a009fc0d7edc465204df83d,
    0x1ffb0f3b8112460604621417fd9596dfd63d867f963ba1fdcbe868221ed36029d8c580749f59fd0e070,
    0x1fff9b677ffd73620014c8b800647e600097c77f16acddfbe1e597f6031a201e2bf980ddd951ff2a37d,
    0x2000eacf7ffe83d5ffe90867ffe1c29fffb9a17ffd1f2dffec149]⟩], [⟨3, 6, u4 41
    [0x1fe7e6aa7faee9f2034dfaa8032f64e01fc609814b498e01df17980ce58fe015964a7f2b20c1fa05928,
    0x1ffcd1aa7f2bfe46000d4b97ffb52be011e93980b4da35fcd475d8001d7be01b78fd805d9bb9fe4ae9d,
    0x2000b3918000e11dfffea717ff140c1fffa6ba8067536e0048fd67fb64859fce83037ed8bd6dfdecbef,
    0x80029519fff5c618001fdb1ffff9c68000057e0004aa18002e86dfffbd2e]⟩, ⟨13, 5, u4 42
    [0x1f81b9917f019526027735580f300a9fc17d3e7fadb5c6020e7228086d99a06e941e7fee35de021f4af,
    0x20632d7b7eb043ea02963008222e2a1f807f0e819b370e000c3c07ff37d8dfc6de2680efdfaa03077d5,
    0x20008dd67ff51532000b6568007f322000deb78021efae014023f803fb8620d2c5c3801b01b5fce33ad,
    0x2000dee9800232660005f7f7ffd6dcdfffae3f7ff79fe20003fe87ff5d2fe0026108]⟩, ⟨16, 3, u4 43
    [0x200841f17ccd9ef1f9e6cdb7f36691205e50657fd5e88dfb139a181b558ae019e30481322c6202f838f,
    0x2038d3e7812d0369feb968e7f4f39da0a704f380702f2a035ae197f13b051fa82a8881eabc7a011d582,
    0x200135ef7ffbc936002f9878005b1aa00606c480ba6ef2028c68480418aee0796dde7fb6b969fe3e7fa,
    0x800139c20004f6a7ffca8360003fe68000fb89ffebcc87ff96611ffd54d57fefec1dfff9a42]⟩]]⟩

/-- block 13 of the certificate -/
private noncomputable def bl4_13 : Blk := ⟨12,
    [(0, 0), (0, 6), (1, 1), (1, 7)], 0, 128,
    [[⟨16, 3, u4 1 [0x29c70109]⟩], [⟨3, 6, u4 2 [0x87c08215fe9d13a]⟩, ⟨13, 5, u4 3
    [0x219d22767e994cd2004f553]⟩, ⟨16, 3, u4 4 [0x8781b19206bc1fd8171c781f7b48ad]⟩], [⟨3, 6, u4 5
    [0x2344b7e8807828c60349b7d818843be00b9f9a]⟩, ⟨13, 5, u4 6
    [0x8d7b51e9ff88188803fbd020c5adeb7ece605a1ba9b76]⟩, ⟨16, 3, u4 7
    [0x234d09677e04a42df472d8881a477de03d60577a1fb6de0466904]⟩], [⟨16, 3, u4 8
    [0x81a1ac8600194d47fcd06f6001b14e7f13e3c9ffe993e803835d1fa880de]⟩], [⟨16, 3, u4 9
    [0x209efb528138c32a004f56c7fb6afd1fee402d7eb50025ff3157580090425fb063d6]⟩], [⟨3, 6, u4 10
    [0x93c12ab6103937f7e359175fc94ede80d09219dfe99f17f67e2d608a7947857f076de4f6300]⟩], [⟨3, 6, u4
    11 [0x224c54c583d722fe0b524d48082157e06ac3ae7cc1f219fadbe898572387e05ed54f7e67312605a66d9]⟩],
    [⟨0, 12, u4 12
    [0x1f8587967eb20689edb61f47dce11edfe566618406b22a04d3b7181ca8c66052b9d27cb17c21cc43580,
    0x22e1a9dd]⟩, ⟨3, 6, u4 13
    [0x21831c2b84de871202bf2017f08c8d5ee8212d801b87c1ffaf9e7840b4141e5772967a1945460d4be47,
    0x90bb11820e8214e]⟩], [⟨3, 6, u4 14
    [0x1f7dfa4b7f413299fddc8968023f505f92ef318124bc4a04745287e462925ef8cdd58016b61dfbc183b,
    0x2267b1468019ee2e0859f8c]⟩, ⟨13, 5, u4 15
    [0x205f9ca57f835fce11ef7717bb6bb35eb4f68384ee3296098cfbb7cf7aa4dfc0e0d0787db5a9f1bb27f,
    0x850f8285fe596df7da2301df944dc5]⟩, ⟨16, 3, u4 16
    [0x1fa5aceb7b5c4785fdc1ee08084c441fd53a9a7eacab45fbfe0e083d7b1de06320f87f3b455df67abda,
    0x22025b7d7feb34fdf5ec45082e1fc4a05c6515]⟩], [⟨3, 6, u4 17
    [0x2175012f82bb706dec5aa017daed905efd2f9f7e73e4d1f8271307e54388e041e7a982995ba5fbbca02,
    0x8798c655ef2b3dd819c801206ba4ab7f482c6a15a9655]⟩, ⟨13, 5, u4 18
    [0x20081da980b070b9fdaab297e670d11ff167a0806a9cc5fc9bf587d62bff607f62267f312b69feddd86,
    0x2155d41d7b15e615ff12e8a7f6f3d1a1a05ac3822b6bc6003ede1]⟩, ⟨16, 3, u4 19
    [0x1f96ff287e3e129a0014f1782882dbe032206d81cca60e01e727880c9c701fc404d980214759f8a99b9,
    0x82904729fa4d77c7ed77c9601529f47ef39ebe06a6c647f33dbc9f47c0e3]⟩], [⟨16, 3, u4 20
    [0x201923498015e462019822e7ef8a641fcdeb60800f1165fe042798098dc2dfe4c7657fbd7331fe4aa0c,
    0x204c84088043c365ff28aef7f9c4822002fba07fb0f811ff386cf7fae3d820108e35]⟩], [⟨3, 6, u4 21
    [0x200dc1e4814a09c200114b67fb56fa1feec95780e00a71ffb045c7f1c154a15d42387fca25f1fe52c9a,
    0x81333dae00f9a8e8012289e01986477e23e94dfd3cd797e831d4a002cbfc7e641bd9fd07543]⟩, ⟨13, 5, u4 22
    [0x204b9c4f80c9dfb20a401358327b506014837d80e1082a07f8bab823f9882052858385dcf381f9fb539,
    0x2048337d7f56423a04a188a81b6c9e1fc47ae87fa9313e00163917e7e9dd5fa589c382fe57ea037f9f0]⟩, ⟨16,
    3, u4 23
    [0x1f413d497fc88bfe109698e80981569facb3e6802a74b9fc4625a8014c579fbf5a5e808d9dc60d4590e,
    0x200a43a180c6d29dffcf09281e0594dfc539827c693e81f8d94927f8add2dfb6538f80fcfc41ffb4e57,
    0x2063c672]⟩], [⟨3, 6, u4 24
    [0x1f8e26ce830a9831fecbf578101d8b5f8153bc7db6882206659f683f9dfca05d07407c25fb69f95bf7b,
    0x1fe3adb77e04342609b08ad7ea16c99fa5ee477f7bcc85f24ef758045be120cb6ba67d3cbf320018acc,
    0x8031ec05f705209]⟩], [⟨0, 12, u4 25
    [0x2107c8047d3f107a02c83fc809aac11fc390ad803c3515fa8885580bcbe2dfbd02ee7f548f860f8caea,
    0x20ea6195837f8901f1fab3282ff832e0c80e9c80a96ea1edbe0f87cf4a809f538e1b7d27c9ee1190bc6,
    0x205083047d72b5b215526d3]⟩], [⟨2, 10, u4 26
    [0x1fe321978164a172036cc6280d6ffd204987d280204481fbfc4a47f376165ff6810e7ff43d9e02c7fbb,
    0x1fab619a80364606019c2d87d4b7439ef2f09e7f01bc81fed15487f6cbb9a0872510835b9f05ff04d00,
    0x8020549601923e47f9d3fc1fa40b54]⟩, ⟨12, 9, u4 27
    [0x1f44dda1814fde7df8efaab80c89fa1fe709a57d01ee820244984808e1be9f83cbfb8049e466039dd3e,
    0x202c584c7fbff451f0bef19813abade0b4f94d7e921569fb07d788049ebf5fe75a427d6e436e06a8a8b,
    0x20058c3780112c0a043fecc7e21cf4e0927b0e]⟩, ⟨16, 3, u4 28
    [0x1fc42f5f7fb52469ffcaa637ff8f4c5faf8b2e7f93d00e02d58fa7fcf1651fd9303880fe7756047ae01,
    0x202a5758801284d20071d2580cc8596055a701811a797e03ca1667e2e32b603d2fce7edc8b89f9d500a,
    0x80062b81ffe4db17fea2f01fe5420280839f6dfff8638]⟩], [⟨0, 12, u4 29
    [0x1f7268af7e595059fb4d11e7fd6ec29fba4368818d0456084778a81604625fff2f678082b8c1fbaf236,
    0x205bae2b8192216e0523f4a7f01db19ffbd8947fa847edfcd0e8c7f5a19e9fc123397ec72c820e48b59,
    0x200300317ffbe4d9ffc6d1d7fefe781fdb4b5980c2f18a013428d]⟩, ⟨2, 10, u4 30
    [0x1fa1d3be8015db55ffc636d7f28cc61f9a7ffc7fdaeb6e001e57f7fb9c77a03f16357faa6089fc6bde6,
    0x212a2dba7b5cb1f1f8f84537bc23e89f36138880654cca09fda2a7c20d7de01323e37fefe70a01042ea,
    0x804f623e00553ea80038ca5ff9b34e7fbaecbdf9d0ec081ed318216f642f]⟩, ⟨3, 6, u4 31
    [0x202752b57dd9b545fc787588117c1b9f8f5baf7eebfd69fc5e78580419c81fe79aa47ec707d9fb7a071,
    0x2038f6bc8147bd5dfe4a6e37e956ac5fed8f347e06cac206f24d78024dd66018b8517ba740c1fdf03c7,
    0x20037fe67ffce3a6001efde7ffd1249ff9fe027feff219fd6d68e80e9b201f926313]⟩], [⟨16, 3, u4 32
    [0x2026c1c97d2c7a7a009e57e7fc39959f5ee5ac7fb697d6027f9ac7f20c1c1febcdec8036aeea02776c9,
    0x1f7ffc237e44e70e030d7967d7c563e0bd69ca7eaa73e5f3957407cc1ac79f7300118116dd35fcca2de,
    0x800c6b91ffcb6ef7ffdb38dffe27a6800437d60050c74801cf82203051187f0aa09dff06ee6]⟩], [⟨3, 6, u4 33
    [0x202c47db806e8b91fe2ac4d7ea7a849fdd98c88123614a003398e7f0a1a29fdcbe778010327607d8225,
    0x1fd98e0481502b5a00b45ef7eb19ed603456627fe45246027d6a87e9971e1fe31fb57e88a83a025d7e5,
    0x20010f1d800774c5ffe615c7ffe17a5fffe20f80006aedfff35838005295a008a69d7fbd954200c4bc0]⟩, ⟨13,
    5, u4 34
    [0x1feb2dae7fcab9b601abea58048234e01bbc7180084a2604b89ff804394ba007f2d0801407b2028f854,
    0x1fb937e77dd8a452069ec947f871b79fd1204680f5de6dfcdd2c281a9de1dfd279cc7e3d96c5fbe36f7,
    0x2002daf280099eb5ffb3d308018af96000d46180004e0a003e1267ff50151fe176b180c6b22e0ab4c25,
    0x20038cd8]⟩, ⟨16, 3, u4 35
    [0x1fe456c27de5eb31f84ef9a80f8e5a5f9522ea7fa3c006030aa6e825a304dffc35527dd38c3dff5b704,
    0x1fa08ca7810351da0113bd37cffdcee0365ada7fca35aa017d8ab80c0d996034718380938e2dfa32641,
    0x20023e098004bb19ffc5aa97ffd53e20028f0a7ff856be000e64c7ff46ca1fd56a7281240a49fee78d3,
    0x8002d129fffa33e]⟩]]⟩

/-- block 14 of the certificate -/
private noncomputable def bl4_14 : Blk := ⟨12,
    [(0, 0), (1, 6), (0, 1), (1, 7)], 0, 128,
    [[], [⟨3, 6, u4 1 [0x21cb17ea]⟩, ⟨13, 5, u4 2 [0x87fe359df761939]⟩, ⟨16, 3, u4 3
    [0x21cb17ea8042f4e60033842]⟩], [⟨3, 6, u4 4 [0x8c850979fc9847381f3cf9a0342d7d]⟩, ⟨13, 5, u4 5
    [0x223dc2b17ef5336a0025e08815a572dfc7f36e]⟩, ⟨16, 3, u4 6
    [0x89d0f061fb8580b84c43ce60d11af27e3dbe95f7f322c]⟩], [], [], [⟨3, 6, u4 7
    [0x220837e0760125ddf35f10380c43b85ff9197682852da5ec33a6d]⟩, ⟨16, 3, u4 8
    [0x8a53e665fff4d6f7f197cde129e60e7c37dd72024a9957b509fedf985164]⟩], [⟨3, 6, u4 9
    [0x221fb6e17fe6679601aa57c835e9cae1493edb807588addec834c82005249e87ad59]⟩, ⟨13, 5, u4 10
    [0x8499f6b601c120e7fdb6481ffe626681732079f9e361d7ff0af2604a03767d1e2901fdafea5]⟩], [⟨0, 12, u4
    11 [0x259fb6777eba2845eaa5c8580c7a48618873577e6460f61f74be97fa78ef200face984391e420af5b5d]⟩,
    ⟨3, 6, u4 12
    [0x1d47b75b7c32587616cb0957bd841323cdbf0c863becba0388f577e217886177b63481bc0ee5ee0491e,
    0x2365f6f2]⟩], [⟨3, 6, u4 13
    [0x1fcc418e82531755fa4a2c27fd17299f844a10807fe34a0473ca87b03edcdfd0b7ef7771421209b3a27,
    0x84782ec5f1032ff]⟩, ⟨13, 5, u4 14
    [0x1f89689181761d1dfa872b07ee48cee04bb0fa7d777fda07bfbe87ff61cf1f97c86a7f823265f495457,
    0x225bb74081628245f1c7553]⟩, ⟨16, 3, u4 15
    [0x20d2bd1b81a55aa1dfdb9287a17b09a09b920081e5f56e07ecc067c485c29db671147d49eaa1fa9bfda,
    0x89172576015d0b180e5af161446e3e]⟩], [⟨3, 6, u4 16
    [0x20d7880b7f82618e0092424835bfa2dff6d011817b3779eff28d77fe061d9f839a1482c5002e0094068,
    0x20dc26157affdc7dfff254c7e980bd9f4575d2]⟩, ⟨13, 5, u4 17
    [0x204307dc815734a60fded307cf41b020085914800f2ee1f2af8ac7fcf3c32031a97c7f4407a1fd69a54,
    0x84a1e4f200fc16d7f8e664a071819b7dd04f520ff822e]⟩, ⟨16, 3, u4 18
    [0x209e90ff806880fa075fe507e08cd7dfe0b1377ed6951608dcece80522d09fa053577f8df9c5f32f1b6,
    0x20bd9beb80c5e982090a39f80bc05d1f35b9f080e68eb1ff5b612]⟩], [], [⟨3, 6, u4 19
    [0x200971d17ff201da0552a367e43bff6009ea3d7fcd0809fc2f5aa7ea35bbe0118ee885bcf03dff3ab46,
    0x836f9b6a04fca3d7cffcbb5fb5bb3c812f9ef6012ba7b8216e525fcef8cb]⟩, ⟨13, 5, u4 20
    [0x1feeb0e47e85db19fde22ce80ffd046033ecba81c2f4b60abeeb57e0dc8edfd0ffd681947682181b2af,
    0x208135bf807ec1d1fa846cf7fe48ca1fd2969d804ef921fe62d1880632b1a0263115]⟩, ⟨16, 3, u4 21
    [0x20582ebb7f829e5a04b4e227f9c7c12017cc3681cf4b820e6f5827fabf6be12fe6118043a359fd1fde6,
    0x8145121a014ab3880df8b19f9d591480fab67dfb6c9fc7ff76c520818c1d813bc869ff65c0b]⟩], [⟨3, 6, u4 22
    [0x20431e617eca19321ffe99d7c55c98200b051c7f4bfc5e072d753843ff1fe056bfdb7f382292088ac79,
    0x202a0df17f40f355ff684c97bc0c3a20b53c057e45ce59fb256197dee11ea03a5cb57a6aef96067bf71]⟩, ⟨16,
    3, u4 23
    [0x200767237dbd7821f698f2c82947a3dfe3bda384edabcdf9a492280d637ce0e30d5480f8201de3cfb5c,
    0x20dbdce780932ed1fd538938099d265f127b2c8087ee4e0b0bbfb812f32d1f2bb3da7ff02795f8f2719,
    0x2036f525]⟩], [⟨3, 6, u4 24
    [0x20529d177f85ecd21efb6db811e272a0d2af4e82ae2625f9bfbc27dc2521e01941d47c03095609a7b03,
    0x1f7156d97f0c9665fa49b0b86208b9a03adc0d80a6ec8e1d6c7be8412f76212f285f7d14786e1c1feef,
    0x80810979fe577f3]⟩], [⟨0, 12, u4 25
    [0x20463fdb80fadf59fb945617f4f40c5fe129997f9c1a6e06b042b7ff7b9ee0048df67fbbb119febb13a,
    0x1ffe975d801d27b9fe1161e80e35a42000860f7f02d5d605b81167f464289ff58aee7e203771ff28a00,
    0x202972da80939db600aa7dd]⟩, ⟨2, 10, u4 26
    [0x1fa686557c610cc9fd53012801c33c9fe026bc7f081ea6013a3a87dcbc44e0857b3c80a26469fc982dc,
    0x1eed4c877d4d6069fa8b8728014cf21fd7de73820f80ae17a97c680caf98a00a409f80453c3dffdfa76,
    0x80218fa9fa743237f5a99a5fb4e36c]⟩, ⟨12, 9, u4 27
    [0x1f9877fc7ebcab26033496d8075daee1048c3880024e61f7e5f347fdb304e00d7bf180c258fdff79ea2,
    0x2075c2be80a6d76a0bf81cd7dfe7915ff140e57e2c1261f9225b47f38913a0072f137ff802edfa9090e,
    0x2003e7187ff2ac19fcfe44d7f4853fa0083f2a]⟩], [⟨2, 10, u4 28
    [0x1ff4249d83f7ffc5f7f8cf581873e55fee40a780d8fa2204f455581a7168a01c790a820e798dfbfae86,
    0x1fc6598b7ee9ab3e04d250a7ba253a9fbfa16b7e7f4cb6029a2cc7f96aac9fbfc2ba7e2a5a7a02842b6,
    0x8009c66a003390280046cb9fca2ca97f776ce9fdfc5b7]⟩, ⟨3, 6, u4 29
    [0x1fe6c01d815a36920541fbd80b1b091f8bb7cf7e7cb185fd7a5148371b5a1f94e66480a37b2e018c97b,
    0x20546f67802a4c11f1b6e08808ba81df40859d8063cb1e01ad58080845611f9390c7803563760170173,
    0x2002b7a07fff1cfe00092b680046b09ffc66467ffc7f7e01791ed]⟩, ⟨16, 3, u4 30
    [0x1fd6fdf1805990c1f9dda447e4f5906032a68d80cca675fff669380d6a66dfc021c580f344f5fda055f,
    0x1ff870608231f8b9fcfb7f1829b9ccdfe1a3877fce2fea005fcfe7e93ed0a03791927d7588e201a95a3,
    0x800dcdea00165427ffc6fc9ffdad627fea7b6e01fec49804ba7460053c24]⟩], [⟨16, 3, u4 31
    [0x200867927de3259dfc663be81b6eea9f8762e77e2fb31dfd169248098ba59fa031f87fe6adc9fb2cfd1,
    0x1feeb3538186019e0346e1b7ebc3a5e0c39a6c7da18b5200253277eeabe42052b5dd81189a5212e89da,
    0x2007f43c7ff89ca5ffec6248005534e0019a0e80023eaa038f78c80c081cdffffef5]⟩], [⟨3, 6, u4 32
    [0x1f7563f17ff67f9e00f99a07fb4c8b9fdc60787fe19a6dffa33f980646ee202d174e805cea4e04296b3,
    0x20948b4b81c066760102b107fcacf31fa2603a807ba92e07a9a5d808a46a5f997e547fcc0a45fd56bdd,
    0x8007020dfff5dd97ff36e6a00181247ff8a27a00211227ffb741e009c8d180144532025b725]⟩, ⟨13, 5, u4 33
    [0x202b771d7f3cd3ca043111c7e29a84df9f37ae80523b4df8a83b98040c791fef675981ad97bdffc9173,
    0x200a27677f0ee26a092fc5782064e75fb1ef4d7ed5ff3e04b1b3481b369ba06848f67e8d38720676210,
    0x200126a58000d03dffffb6a8002e699fff6c43800ac5160042ff78000eb91fbd2a907f5b4d0dfed5ffc]⟩, ⟨16,
    3, u4 34
    [0x205eb71d803dd4d6005b5917fafd81dfe4e766822e9fcdfae0b1e7e17f7160286a5480f66a36012f6ea,
    0x2067e3b8801c31de04480d47fb4a331fd03e79809b37ae06961e67e68e919fed889181010b41fdbe84e,
    0x1fff394c7ffc1f120006d9580029bae0003ef880030da60013ce67fff9551ff29a1b7fd5296a0117b61,
    0x2000cb2e]⟩]]⟩

/-- block 15 of the certificate -/
private noncomputable def bl4_15 : Blk := ⟨12,
    [(0, 0), (1, 6), (1, 1), (0, 7)], 0, 128,
    [[], [⟨3, 6, u4 1 [0x21c00feb]⟩, ⟨13, 5, u4 2 [0x87c82b35fd3972a]⟩, ⟨16, 3, u4 3
    [0x21bced2f80ed06d203c6f54]⟩], [⟨3, 6, u4 4 [0x8cee863a086684c80598925f94da4d]⟩, ⟨13, 5, u4 5
    [0x232323327c78ca11f1ec79882a1fe49f9faba7]⟩, ⟨16, 3, u4 6
    [0x87907daa016061b7d65d285f89fa7d7f8642020a7802a]⟩], [], [], [⟨3, 6, u4 7
    [0x2303b6df808ac502180454877f8c63e0ecfb908535769a04dce0d]⟩], [⟨3, 6, u4 8
    [0x87903335f643af07fdaee520ee2865813a689a18cea647e484d11eef7ae0]⟩], [⟨0, 12, u4 9
    [0x28ec74a47b60f03a1bf39417f3dbfa60a37d4d7cb5fac20f19c6e7ffe58fdec84fd1]⟩, ⟨2, 10, u4 10
    [0x906fa239fc2921d743c17e20e2f73c825c47ee00632e7807d7841fb0734f829d751e00351e0]⟩, ⟨3, 6, u4 11
    [0x254d76fb9255799e176e60b72a3e661d2b365d87b9161a08d01a47de0d899fdf9e117ea4b39df3b9ef8]⟩, ⟨13,
    5, u4 12
    [0x222f29c88669ac1a044efe27963856df27e8f97f88e6c60192f5b80a4e4f1ffbe09379c7e6bdfaed4b8,
    0x23a40c4b]⟩], [⟨3, 6, u4 13
    [0x1f5756aa809f5f99fcf48e882693a29f6df3c982df515a0a77bca8473ff5e00b48e07bae940e02ae6a6,
    0x8885aa4dfef58d3]⟩, ⟨13, 5, u4 14
    [0x21eacd747e2a1ed5f3c29b981128225fe90bde7d48529e02b30e3807c76da1772aa58089a725ece533d,
    0x21feb753839fbc61f38eb64]⟩, ⟨16, 3, u4 15
    [0x1f06c78d86aee18dec7e6a08127cd9debfd63a7d0e9069f2608ff7d52d8520f356b480121285ef0645d,
    0x8438e981eaa65a27e11bd41fb040b5]⟩], [⟨3, 6, u4 16
    [0x1fcce8e47b2d29e1f6d5e9980bb860a01fe1187f648e5df9227597fd3a1de09fec267ec00dee07eda2c,
    0x20bd31cf7c3503060a4e4cb7fd0d81605cd1ea]⟩, ⟨13, 5, u4 17
    [0x1f82cf157ff3144a019121082a87fd20097c427fcbad320315cc480b09459f67ffe381de3afa052bbe8,
    0x82dc8a82027555b803057d205b2681843eca55f6e1e4f]⟩, ⟨16, 3, u4 18
    [0x20f46e228042734dfd90520813332fe051d2217f5b2445fe934477f35472a08ade447fb6128a0cf595d,
    0x206b38a47f16a101fcfc47d82223f2a03cc1fa823fc1e1f91397c]⟩], [], [⟨3, 6, u4 19
    [0x2040e0407fad6b4601215ba815e0e3201942aa8028746dfde02898039dc55fe860dc869a51f2011a181,
    0x8056ad1dfdabc5080e47999fffa6477ffe04320037cb67ed6b2f60001890]⟩, ⟨13, 5, u4 20
    [0x202ea15580b9055606375128206acadfe195df7e4603fe04a434880722f2601de489809f6eba16ba95b,
    0x2057da948090698e088a23f7f2e7c19fa357e7814524a9fab66cc80fbd501fd1d9d7]⟩, ⟨16, 3, u4 21
    [0x20cde4247f1b81f1fc5fd5c80fc3b0603d2b3c7ec0680a0a328ac80145dbdf0919027f5f4cb9f85900c,
    0x80b04231fd8245f8000f6aa011506680b16985f71fe4b81286511f6e322c805f5b25fe5fd4a]⟩], [⟨3, 6, u4 22
    [0x1f741ea37f882e4a0a2b24b7d0f9ce1f4b01ca7f8158d60e22630847561edffb89b98465b325f0a483b,
    0x2018e8ee851863c1faa97827f6de2920da56797f33cd5e0ec0d347b624459f7ab3a1813af09613c1b56]⟩], [],
    [⟨2, 10, u4 23
    [0x2017d4a57f56c6b600b58cd80df8885ff840ab7e55b20a029e1247e5568bdf62b64e7f3507d207ebb2c,
    0x200e14b4815863f5fde2b417e0db299eee6f878107890df2928348259cb160df87df7ea7e8aa0c040e8,
    0x201d4bd1]⟩, ⟨12, 9, u4 24
    [0x205ac2747f0dfb3202df5da8064d2a5f741786808dc4c5f846d6680297a5e01fac9f7fcac16a0108ac6,
    0x1ff837f67df92f7a10dfcb781ac73fa0189e507fda99b9f7c456b7b279ff9f356998823dfe4602da816,
    0x801a68760077199]⟩], [⟨2, 10, u4 25
    [0x1fd4e5037dc61bbdfe3c15f7fc8d3be047336c8119e42200ffb097eff45e601ea5487f8a4c2dfd5d4f0,
    0x2004f56c825eb32e1230747831c9a3e033a96f8420e0160dafd2e863530c1fd2761f845c54961af87e2,
    0x2019c3728020971202a1343]⟩, ⟨3, 6, u4 26
    [0x204a32fa7cc4aa8601d8ea57ed4a8b5f1a52337d1cb171f7ff4547d827dd9f4cb164814985b1f3d79c1,
    0x1ff45b647e9c42e1fdd4fd880c994d5fe1a66a7ee001fdf92e310804fa261fe71e6180dcf295fec73ea,
    0x800a5f6dffdfe257fedd95dfef5050]⟩], [⟨16, 3, u4 27
    [0x2059b79f806f895dff059878205242a0737b207b798d7e00133747fd6ecc9f9ddd4d7fa3c94200b7070,
    0x1ffe9b087ce08ef1fed5e3c7bfa717df643e0583859f1a111fb147f2fcf3df2951fb7fc33ba201cfeee,
    0x200df2467feb7b8dffcbc10802c1b660267d6d]⟩], [⟨3, 6, u4 28
    [0x20a005347f066209fd4d1de7f38558604326587e53ce1e031f77d8037de2a082ecff801c51ee08c333a,
    0x2000cd98800e2f5604bc2087fd707e9fc4b8dc821a4211ffda7107fc24745fe6e6b7805d59edf834b91,
    0x8009bab2001dc167ffc4eb2002880f8010781601154f8]⟩, ⟨13, 5, u4 29
    [0x20206cdf7f9e279e00fab107e194c45fd2301880e4f8a605f690c811b08920325d1e8019a722003842e,
    0x1ffc97ba7dfb74b6025a7e47da43c1e03d596a7e1977d2033e717802f9efdffeeaab7e2611ba033d430,
    0x2002dcd47ffe06e600616237ffaadd1ffd32408009257200f9a57]⟩, ⟨16, 3, u4 30
    [0x1fa43e0f823106ea048c4f37f71c91dfdc841780207c860223dfe817bae7a029b22d80f2a685fd6a399,
    0x1ffb7d897f1e8a39fb32eba7fbde311fa5694a7f3041d1fe9ad21810d2829fccf45d81c6e9860301f1d,
    0x80049101fff82b5800969ee001c39e80045bb5fff0a157ffcdbd1ffc034e]⟩]]⟩

/-- the tables for 4 generators -/
private noncomputable def d4 : Dat where
  m := 4
  N := 24
  R := 18
  NC := 5401
  NL := 22388
  β := 72
  βg := 88
  O := 536870912
  ks := 8
  A := gt 256 oAT4
  A' := gt 256 oBT4
  l := gt 8 lnT4
  kc := gt 32 kcT4
  ρ := gt 8 rdT4
  pc := gt 64 pcT4
  inv := gt 8 ivT4
  mt a b := gt 8 (gt 192 mtT4 a) b
  can l q := gt 8 (gt 192 cnT4 l) q
  sm := gt 64 smT4
  cell := gt2 26 128 ceT4
  D := cW 4 (gt 256 oAT4) (gt 256 oBT4) (gt 64 pcT4) (gt 64 smT4)
    clT4
  off o o2 q := gt 16 (gt 384 ofT4 (Nat.sub
    (Nat.add (Nat.mul 3 (gt 8 lnT4 o)) (gt 8 lnT4 o2)) 8)) q
  msk o o2 q := gt 8 (gt 192 mkT4 (Nat.sub
    (Nat.add (Nat.mul 3 (gt 8 lnT4 o)) (gt 8 lnT4 o2)) 8)) q
  prs := prs4
  bl := [bl4_0, bl4_1, bl4_2, bl4_3, bl4_4, bl4_5, bl4_6, bl4_7,
    bl4_8, bl4_9, bl4_10, bl4_11, bl4_12, bl4_13, bl4_14, bl4_15]

/-- links between the orbits -/
private def lk4 : OrbitPairs := [
  (0, 1, 26, 72), (0, 2, 218, 72), (0, 3, 530, 26), (0, 4, 654, 26), (0, 5, 804, 72),
  (0, 6, 1380, 72), (0, 7, 2076, 96), (0, 8, 3516, 72), (0, 9, 4524, 72), (0, 10, 5652, 26),
  (0, 11, 6020, 72), (0, 12, 7340, 72), (5, 13, 9452, 192), (5, 14, 12140, 192),
  (5, 15, 15212, 192), (5, 16, 18452, 120), (5, 17, 20588, 120)]

/-- the transvections -/
private def ts4 : List TD := [
  ⟨(0, 1, true, true), 0xf000e000d000c000b000a0009000800070006000500040035004200000000, 4292616⟩,
  ⟨(0, 1, true, false), 0xf000e000d000c000b000a0009000800070006000500040053002400000000, 2195464⟩,
  ⟨(0, 1, false, true), 0xf000e000d000c000b000a0009000800070006000500040034005200000000, 6389768⟩,
  ⟨(0, 1, false, false), 0xf000e000d000c000b000a0009000800070006000500040043002500000000, 98312⟩,
  ⟨(0, 2, true, true), 0xf000e000d000c000b000a0009000800070006000500040037006200000000, 4390920⟩,
  ⟨(0, 2, true, false), 0xf000e000d000c000b000a0009000800070006000500040073002600000000, 2293768⟩,
  ⟨(0, 2, false, true), 0xf000e000d000c000b000a0009000800070006000500040036007200000000, 6488072⟩,
  ⟨(0, 2, false, false), 0xf000e000d000c000b000a0009000800070006000500040063002700000000, 196616⟩,
  ⟨(0, 3, true, true), 0xf000e000d000c000b000a0009000800070006000500040039008200000000, 4489224⟩,
  ⟨(0, 3, true, false), 0xf000e000d000c000b000a0009000800070006000500040093002800000000, 2392072⟩,
  ⟨(0, 3, false, true), 0xf000e000d000c000b000a0009000800070006000500040038009200000000, 6586376⟩,
  ⟨(0, 3, false, false), 0xf000e000d000c000b000a0009000800070006000500040083002900000000, 294920⟩,
  ⟨(1, 0, true, true), 0xf000e000d000c000b000a0009000800070006005300240003000200000000, 4194312⟩,
  ⟨(1, 0, true, false), 0xf000e000d000c000b000a0009000800070006003500420003000200000000, 2097160⟩,
  ⟨(1, 0, false, true), 0xf000e000d000c000b000a0009000800070006005200340003000200000000, 6291464⟩,
  ⟨(1, 0, false, false), 0xf000e000d000c000b000a0009000800070006002500430003000200000000, 8⟩,
  ⟨(1, 2, true, true), 0xf000e000d000c000b000a0009000800070006005700640003000200000000, 4423688⟩,
  ⟨(1, 2, true, false), 0xf000e000d000c000b000a0009000800070006007500460003000200000000, 2326536⟩,
  ⟨(1, 2, false, true), 0xf000e000d000c000b000a0009000800070006005600740003000200000000, 6520840⟩,
  ⟨(1, 2, false, false), 0xf000e000d000c000b000a0009000800070006006500470003000200000000, 229384⟩,
  ⟨(1, 3, true, true), 0xf000e000d000c000b000a0009000800070006005900840003000200000000, 4521992⟩,
  ⟨(1, 3, true, false), 0xf000e000d000c000b000a0009000800070006009500480003000200000000, 2424840⟩,
  ⟨(1, 3, false, true), 0xf000e000d000c000b000a0009000800070006005800940003000200000000, 6619144⟩,
  ⟨(1, 3, false, false), 0xf000e000d000c000b000a0009000800070006008500490003000200000000, 327688⟩,
  ⟨(2, 0, true, true), 0xf000e000d000c000b000a0009000800730026000500040003000200000000, 4227080⟩,
  ⟨(2, 0, true, false), 0xf000e000d000c000b000a0009000800370062000500040003000200000000, 2129928⟩,
  ⟨(2, 0, false, true), 0xf000e000d000c000b000a0009000800720036000500040003000200000000, 6324232⟩,
  ⟨(2, 0, false, false), 0xf000e000d000c000b000a0009000800270063000500040003000200000000, 32776⟩,
  ⟨(2, 1, true, true), 0xf000e000d000c000b000a0009000800750046000500040003000200000000, 4325384⟩,
  ⟨(2, 1, true, false), 0xf000e000d000c000b000a0009000800570064000500040003000200000000, 2228232⟩,
  ⟨(2, 1, false, true), 0xf000e000d000c000b000a0009000800740056000500040003000200000000, 6422536⟩,
  ⟨(2, 1, false, false), 0xf000e000d000c000b000a0009000800470065000500040003000200000000, 131080⟩,
  ⟨(2, 3, true, true), 0xf000e000d000c000b000a0009000800790086000500040003000200000000, 4554760⟩,
  ⟨(2, 3, true, false), 0xf000e000d000c000b000a0009000800970068000500040003000200000000, 2457608⟩,
  ⟨(2, 3, false, true), 0xf000e000d000c000b000a0009000800780096000500040003000200000000, 6651912⟩,
  ⟨(2, 3, false, false), 0xf000e000d000c000b000a0009000800870069000500040003000200000000, 360456⟩,
  ⟨(3, 0, true, true), 0xf000e000d000c000b000a0093002800070006000500040003000200000000, 4259848⟩,
  ⟨(3, 0, true, false), 0xf000e000d000c000b000a0039008200070006000500040003000200000000, 2162696⟩,
  ⟨(3, 0, false, true), 0xf000e000d000c000b000a0092003800070006000500040003000200000000, 6357000⟩,
  ⟨(3, 0, false, false), 0xf000e000d000c000b000a0029008300070006000500040003000200000000, 65544⟩,
  ⟨(3, 1, true, true), 0xf000e000d000c000b000a0095004800070006000500040003000200000000, 4358152⟩,
  ⟨(3, 1, true, false), 0xf000e000d000c000b000a0059008400070006000500040003000200000000, 2261000⟩,
  ⟨(3, 1, false, true), 0xf000e000d000c000b000a0094005800070006000500040003000200000000, 6455304⟩,
  ⟨(3, 1, false, false), 0xf000e000d000c000b000a0049008500070006000500040003000200000000, 163848⟩,
  ⟨(3, 2, true, true), 0xf000e000d000c000b000a0097006800070006000500040003000200000000, 4456456⟩,
  ⟨(3, 2, true, false), 0xf000e000d000c000b000a0079008600070006000500040003000200000000, 2359304⟩,
  ⟨(3, 2, false, true), 0xf000e000d000c000b000a0096007800070006000500040003000200000000, 6553608⟩,
  ⟨(3, 2, false, false), 0xf000e000d000c000b000a0069008700070006000500040003000200000000, 262152⟩]

/-- the multipliers -/
private def gs4 : List GD := [
  ⟨112220554777329664,
    0xf000e000d000c000b000a0082003900040005000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005000600070083002900000000,
    4489224,
    [14696452, 8404997, 10502148, 12599301, 14729220, 8437765, 10534916, 12632069, 0, 65539,
    2162689, 4259842, 14794761, 8503306, 10600458, 12697609, 10551309, 18939917, 27328525,
    2162701, 10551307, 2162700, 10551308, 2162699, 14893065, 8601610, 10698762, 12795913,
    10567693, 18956301, 27344909, 2179085, 10567691, 2179084, 10567692, 2179083, 6586374, 294920,
    2392071, 303111, 319497, 8708106, 8708105, 319498, 303113, 8691722, 8691721, 303114]⟩,
  ⟨3905465301860352,
    0xf000e000d000c000b000a0042003500840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270827063900000000,
    10502154,
    [4521992, 8405008, 10502158, 12599311, 31490069, 25198614, 27295765, 29392918, 14745617,
    8454164, 10551314, 12648467, 14794775, 8404996, 10600472, 12697625, 31588387, 25296932,
    27394083, 29491236, 2113540, 8552482, 10649632, 12746785, 31653918, 25362463, 27459615,
    29556766, 31686696, 18874409, 27263017, 29589544, 31719468, 25428013, 27525165, 29622316,
    14975002, 8683549, 10780699, 12877852, 15007781, 10502153, 10813478, 12910631, 31817770,
    25526315, 27623466, 29720619]⟩,
  ⟨404620279021568,
    0xf000e000d000c000b000a0424053500420035000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005008700690669087700000000,
    2097159,
    [4194312, 2097158, 368778, 2097226, 385163, 10739839, 8773771, 14934143, 368779, 10707071,
    8757387, 14901375, 6291544, 1, 368720, 4196381, 2285616, 8773657, 188464, 385049, 2187312,
    8757273, 90160, 368665, 6488185, 10485889, 2097281, 4391033, 2097205, 2097190, 10485798,
    10485813, 21094483, 18997331, 16900179, 23191635, 6586489, 10502273, 2113665, 4489337,
    2113589, 2113574, 10502182, 10502197, 20996179, 18899027, 16801875, 23093331]⟩,
  ⟨6597069766656000,
    0xf000e000d000c000b000a0425043500420035000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006900870687069700000000,
    2097158,
    [8, 2097227, 2097236, 2097159, 2285653, 10739798, 188501, 14934102, 2187349, 10707030, 90197,
    14901334, 6389847, 3, 368718, 4292696, 385074, 8773655, 8773682, 385047, 368690, 8757271,
    8757298, 368663, 14876761, 8585306, 10682458, 12779609, 10485797, 10485812, 2097204, 2097189,
    31719515, 25428059, 27525211, 29622363, 14975065, 8683610, 10780762, 12877913, 10502181,
    10502196, 2113588, 2113573, 31817819, 25526363, 27623515, 29720667]⟩,
  ⟨10027546045317120,
    0xf000e000d000c000b000a0082003900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270083002900000000,
    10551308,
    [2162780, 10551316, 8757257, 10551361, 31490144, 25198689, 27295840, 29392993, 4521992,
    8454239, 10551389, 12648542, 2261084, 10649620, 8658953, 10649665, 31588448, 25296993,
    27394144, 29491297, 4489224, 8552543, 10649693, 12746846, 10649668, 19054637, 27443245,
    27426884, 10551364, 18956333, 27344941, 27328580, 31719522, 10551395, 27328611, 29622370,
    8708148, 8609801, 8708150, 319526, 8609844, 8708105, 8609846, 221222, 16982073, 16998441,
    25370681, 221225]⟩,
  ⟨13633944184422400,
    0xf000e000d000c000b000a0028009300840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270038009200000000,
    12648459,
    [12648512, 16486, 12648467, 4259943, 6340713, 31719528, 2146409, 29622376, 4259941, 4521992,
    12648542, 4259940, 14794854, 2261056, 10649703, 2261011, 278632, 25313385, 2375784, 29507689,
    2392072, 8552549, 10649700, 2261086, 10666028, 19038275, 2261059, 2277420, 12648515, 21053484,
    29442092, 29425731, 19038306, 12648546, 29425762, 2261090, 221194, 6610981, 14999605, 6610983,
    8609829, 14999562, 8609831, 221237, 8609832, 23388200, 25387048, 6610984]⟩,
  ⟨11962686510202880,
    0xf000e000d000c000b000a0062003700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270085004900000000,
    27295757,
    [18907245, 27295766, 27295854, 27295813, 4521992, 25198700, 27295850, 29393003, 14803048,
    27295841, 17129568, 2146409, 19038317, 27426838, 27426926, 27426885, 14688360, 27426913,
    16998496, 2277481, 4390920, 25329772, 27426922, 29524075, 10666075, 25198605, 16998483,
    2277459, 16982078, 16998443, 16982079, 16998442, 16982083, 16998445, 16982084, 16998444,
    17113150, 17129515, 17113151, 17129514, 10535003, 18907149, 17129555, 2146387, 17113155,
    17129517, 17113156, 17129516]⟩,
  ⟨3254554418216960,
    0xf000e000d000c000b000a0642035700420035006400570008000900000000,
    0xf000e000d000c000b000a0002000300780096049607850085004900000000,
    2097212,
    [2228233, 99754, 2229671, 4294029, 12681974, 353800, 353013, 2229633, 353040, 17130969,
    17130256, 353753, 15065440, 188426, 15065441, 353591, 14966794, 352608, 15066423, 352609,
    15065464, 17129848, 31842680, 352632, 15066632, 2228982, 12682625, 15065845, 14812586,
    12681225, 10618253, 12682663, 15066585, 31843088, 31843801, 15065872, 12746920, 29459227,
    12682011, 8552616, 23250337, 8553889, 12748193, 19056033, 2229019, 19054760, 23249064,
    19006235]⟩,
  ⟨4855443348258816,
    0xf000e000d000c000b000a0825043900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300276383292700000000,
    10551316,
    [2466674, 369595, 10551416, 10551308, 10650487, 17048515, 27427703, 271299, 8405002, 8406162,
    10650408, 17619, 8405603, 2466508, 12600014, 10551388, 31588897, 16777675, 27394593, 25166283,
    12853388, 16840, 2466246, 8405447, 2466423, 17146578, 369362, 19243639, 17146407, 16810537,
    21004841, 369191, 8405170, 16777364, 25165972, 25182386, 2466222, 8454170, 2466194, 371204,
    2466151, 2162807, 2466153, 2466043, 2466159, 19243263, 19243375, 2466047]⟩,
  ⟨2603643534573568,
    0xf000e000d000c000b000a0286079300460075008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025025607430058009400000000,
    2302075,
    [21106438, 25267568, 29461870, 29495045, 27265550, 25201375, 27298525, 25168399, 29493851,
    29409337, 12716584, 21105245, 21037721, 25185856, 29378066, 29429561, 21105488, 15015946,
    19008368, 21105780, 23423561, 16902946, 6646401, 31711273, 29491953, 26189, 21103346, 26188,
    122997, 25315662, 19106899, 29509739, 163936, 31745600, 21119722, 31745599, 25510056, 4344222,
    15067715, 21121218, 21120047, 25347912, 29541424, 14869921, 16802839, 4259884, 16802840,
    25511714]⟩,
  ⟨5787829208612864,
    0xf000e000d000c000b000a0824053900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300272783296300000000,
    10551361,
    [222894, 10551308, 10551415, 370399, 2213554, 17049330, 18990770, 272114, 12599305, 272923,
    2213523, 319508, 8454209, 8406632, 10602091, 12600860, 29360586, 25298324, 20971978, 29492628,
    2211981, 8553874, 4211142, 12748177, 222762, 17147502, 370286, 16999978, 29393067, 369597,
    17146813, 25198763, 12599473, 20971667, 29360275, 29376689, 222594, 8454203, 222569, 12600840,
    6620464, 2162808, 2426161, 10551657, 222528, 17146239, 16999744, 369023]⟩,
  ⟨650910883643392,
    0xf000e000d000c000b000a0442035500420035008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025007800960696078700000000,
    27525203,
    [29458445, 17066042, 17066040, 17066041, 17066068, 17066098, 17066099, 17066069, 17049651,
    17066026, 17066025, 17049652, 17066045, 25165931, 29362239, 17066046, 17065418, 17064507,
    17065420, 17064506, 17049040, 17064513, 17065426, 17048128, 6678680, 6678686, 6678681,
    6678687, 23300250, 21169631, 23267483, 21201460, 6660103, 25291652, 25290880, 31583106,
    23381347, 19136933, 19187044, 27525540, 23414125, 19153321, 19219822, 27541928, 17066023,
    25428051, 27527195, 25291667]⟩,
  ⟨2304576371818496,
    0xf000e000d000c000b000a0026007300460075008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025025607430258094300000000,
    29409337,
    [31457453, 25165999, 27263150, 8495166, 29409443, 12730377, 27312292, 29409445, 8388778,
    25247916, 25165995, 2302075, 31555757, 25264303, 27361454, 8511550, 29507747, 12632073,
    27410596, 29507749, 8487082, 25346220, 25264299, 2400379, 31506483, 25362593, 21102751,
    29556896, 31604787, 25395361, 21004447, 29589664, 29409435, 25428126, 21020828, 29622429,
    31768742, 25477289, 27574439, 8388776, 31801510, 25510057, 27607207, 8487080, 31817880,
    21004329, 27623586, 29720729]⟩,
  ⟨1231453023109120,
    0xf000e000d000c000b000a0082003900840059008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025006300270083002900000000,
    27328611,
    [31457426, 25165972, 16883780, 29360275, 31490194, 25198740, 16982084, 29393043, 10665996,
    20988055, 23085205, 6307990, 31555730, 25264276, 16900164, 29458579, 31588498, 25297044,
    17080388, 29491347, 10567692, 21086359, 23183509, 6406294, 31654034, 25362580, 16998468,
    29556883, 31686802, 25395348, 17096772, 29589651, 10551308, 21184663, 23281813, 6504598,
    25469080, 25288761, 25469081, 27426970, 25370776, 25272377, 25370777, 27328666, 25272472,
    25370681, 25272473, 27345050]⟩,
  ⟨2234207627640832,
    0xf000e000d000c000b000a0828093900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270383029200000000,
    12648542,
    [14696672, 8405218, 6611008, 12746977, 14999786, 17146091, 31777002, 368875, 12648459,
    10551308, 4260072, 6308073, 14794968, 8503514, 2162734, 12648665, 368859, 23085276, 17146075,
    6308060, 4259842, 2113734, 6406358, 8405207, 21053676, 10567917, 2179309, 29442284, 31703267,
    25411812, 27508964, 29606115, 23085236, 23085206, 6307990, 6308020, 319526, 14999605, 2162917,
    12648678, 12648669, 8708111, 4260062, 286943, 23371940, 29532391, 31760548, 31629543]⟩,
  ⟨3025855999639552,
    0xf000e000d000c000b000a0829083900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270283029300000000,
    8454239,
    [14696654, 319553, 2416705, 12599502, 2466004, 17146068, 19243220, 368852, 8454156, 6308051,
    4210899, 10551308, 65583, 8503496, 2162735, 12697800, 368841, 20988106, 17146057, 4210890,
    65539, 16583, 2212037, 2212038, 16859349, 27345109, 18956501, 25247957, 14926031, 8634576,
    10731728, 12828879, 4210869, 4210839, 20988055, 20988085, 8454353, 10805300, 10551505,
    8708148, 6619339, 8708151, 2425036, 8454349, 17080483, 21094610, 25469091, 23191762]⟩,
  ⟨5400801115635712,
    0xf000e000d000c000b000a0826073900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270583029400000000,
    29392993,
    [6408740, 10652195, 23420997, 2214434, 12618780, 10551308, 12618778, 6310420, 29392909,
    6308052, 12618277, 6308075, 12913160, 2394614, 2179123, 6587562, 27363813, 6310379, 17050089,
    25168358, 12632069, 4309194, 6408687, 6406364, 10666052, 25200917, 10685398, 29394986,
    29393359, 25396638, 21004752, 29590940, 23421112, 23421075, 23421076, 23421113, 23152358,
    23404606, 18958053, 369600, 370141, 23404613, 370143, 369205, 368811, 369192, 368810, 369193]⟩,
  ⟨1864771720708096,
    0xf000e000d000c000b000a8482395900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270873026900000000,
    8708188,
    [6409662, 10653150, 8757304, 2215360, 273438, 17050148, 17050654, 272932, 8757257, 8757454,
    272380, 8757472, 6311192, 273746, 90160, 2115814, 93093, 16869896, 16870309, 92680, 10551300,
    2261039, 6408691, 8757464, 23119611, 2280485, 10669093, 18925307, 14912261, 8620989, 10718141,
    12815109, 25534640, 25550994, 17162386, 8757424, 14747291, 368701, 10552988, 10650469, 271885,
    368706, 2426383, 10551954, 368815, 4317870, 17146031, 6415022]⟩,
  ⟨457396837154816,
    0xf000e000d000c000b000a0644055700420035006400570008000900000000,
    0xf000e000d000c000b000a0002000304940585008500490649085700000000,
    12812327,
    [335879, 287210, 287208, 286942, 287493, 287380, 287377, 287490, 287281, 27263540, 17064497,
    10486324, 287004, 8740888, 4423966, 287050, 14909473, 2097569, 2229599, 10486178, 287008,
    17064283, 17064224, 287067, 6480804, 6480743, 6480801, 6480740, 14870576, 10485770, 6480102,
    14869304, 6464449, 14852969, 14853057, 6464361, 287321, 17064540, 287324, 17064537, 286907,
    21201089, 4423873, 17064123, 6464263, 14852779, 6464171, 14852871]⟩,
  ⟨2427721674129408,
    0xf000e000d000c000b000a0692038700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270852034900000000,
    14803048,
    [23186461, 27427726, 19041311, 18990810, 27429920, 2452507, 10652705, 6646809, 354163,
    20988139, 27295757, 21038142, 29690788, 355287, 21302233, 354270, 18923817, 4581865, 14748561,
    23136939, 14761988, 16943003, 19040942, 29475035, 27445669, 2280401, 10669011, 19056841,
    31542154, 10667335, 14764939, 23153548, 17113264, 17129664, 17129663, 2277443, 23365281,
    31540073, 17129515, 27345768, 31523376, 17113109, 23134769, 21300706, 31539746, 17138541,
    23151139, 2375812]⟩,
  ⟨4415638697148416,
    0xf000e000d000c000b000a0628093700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270385049200000000,
    2146409,
    [23186173, 27429633, 19041020, 18991874, 12648459, 10521627, 21039845, 10521625, 21038142,
    27295757, 21037290, 10521347, 29690561, 19170551, 21301971, 23366336, 23202475, 2099691,
    23169513, 10521260, 2146309, 25332399, 27429549, 25280732, 6342942, 19054659, 2148404,
    12782549, 23299513, 2130427, 19105211, 10519036, 17113265, 17129662, 17129661, 17113266,
    17129514, 25248706, 31778532, 29443009, 31777331, 17113110, 31777332, 31778273, 31777318,
    2180029, 6373927, 31777724]⟩,
  ⟨70368744177664,
    0xf000e000d000c000b000a2884599300840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270378096200000000,
    6660198,
    [6409666, 10653504, 2264895, 2215361, 224001, 17001503, 17001217, 224287, 6359800, 15048714,
    15048930, 223990, 4263692, 8407510, 12602709, 225034, 14773209, 31550145, 31550425, 14772929,
    4259844, 10652349, 10652360, 6660312, 21056550, 25216876, 29411180, 29445158, 23300701,
    17009647, 19106799, 21203549, 6676662, 31842496, 23453888, 15065270, 15048733, 8455014,
    2393757, 12649319, 12649220, 6660113, 4260613, 12912212, 29442842, 25527148, 21054234,
    29721452]⟩,
  ⟨686095255732224,
    0xf000e000d000c000b000a0286079300420035008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025094607580058009400000000,
    2375723,
    [23453806, 25264695, 31744569, 29459003, 31744677, 31744783, 21070605, 31744675, 14967306,
    29393371, 31744477, 14967304, 29647381, 15015946, 31744531, 31744529, 29426329, 31744780,
    31744778, 31744663, 14967291, 31744462, 31744464, 14967289, 27493279, 31630274, 27460509,
    25396160, 21070747, 25297847, 29492121, 29459381, 4292618, 19155881, 31744827, 19155879,
    27590824, 31744294, 14967169, 31744296, 14967164, 31744291, 14967162, 10764580, 31744448,
    278572, 31744421, 21351388]⟩,
  ⟨4626744929681408,
    0xf000e000d000c000b000a0486079500420035008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025005800940694058700000000,
    2375743,
    [15015946, 23422443, 31811052, 31744531, 31811091, 31811172, 31811171, 29476370, 31811002,
    31810974, 27279754, 31811003, 31458765, 17162262, 27264460, 31811017, 31811083, 18875151,
    19007072, 31810318, 15033776, 18891401, 31810960, 15033121, 23103191, 27264761, 18876118,
    18908920, 23299795, 14853862, 23266322, 21202660, 2097161, 10750888, 31811215, 10750886,
    15033684, 2359676, 2409811, 10748285, 6636315, 2376037, 15033657, 10764646, 31810943, 278595,
    31810916, 12946397]⟩,
  ⟨2269391999729664,
    0xf000e000d000c000b000a0662037700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270855044900000000,
    27295850,
    [23186451, 27427626, 19041300, 18990741, 27295757, 8424434, 10521584, 12618737, 23136996,
    20990484, 23087635, 21039845, 355230, 355270, 355271, 355231, 18909870, 18876911, 23071214,
    27298477, 2129921, 2132861, 10521467, 18910076, 31492387, 16998483, 27297848, 12782581,
    23299562, 18907665, 19105260, 27296272, 23332334, 18924055, 19138032, 27312662, 23365262,
    19039035, 19170959, 27427642, 27314530, 18907242, 10537088, 354432, 8431255, 10494784, 42648,
    14689087]⟩,
  ⟨862017116176384,
    0xf000e000d000c000b000a0626073700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270585049400000000,
    29393003,
    [6646805, 355350, 6646806, 355349, 29392909, 27295757, 12618737, 10521585, 6646809, 355354,
    6646810, 355353, 6646688, 355233, 355232, 6646689, 29360347, 18874588, 23068891, 25166044,
    4227074, 4230015, 19041148, 21007230, 10649683, 19038291, 27297849, 29395001, 29393426,
    18907667, 21004819, 27296274, 29409816, 18924057, 21021209, 27312664, 6646694, 355239, 355238,
    6646695, 29412225, 21004395, 12635010, 6646658, 16982243, 8593636, 8593635, 16982244]⟩,
  ⟨2603643534573568,
    0xf000e000d000c000b000a0627063700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270485049500000000,
    25198700,
    [2452503, 355352, 2452504, 355351, 25198605, 10521586, 8424434, 27295757, 2452507, 355356,
    2452508, 355355, 2452386, 355235, 355234, 2452387, 16811931, 16777418, 20971721, 25201327,
    32771, 35712, 2263933, 4361087, 25200698, 19038299, 27297850, 27426907, 23299561, 16810517,
    19105259, 25199124, 23332333, 16826907, 19138031, 25215514, 2452392, 355241, 355240, 2452393,
    25217923, 16810092, 8440708, 355204, 16829104, 8593616, 8593615, 14690236]⟩,
  ⟨3641582511194112,
    0xf000e000d000c000b000a8462375900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270875046900000000,
    25518189,
    [23186891, 27430369, 17051085, 18992588, 8757257, 8424471, 17050643, 12618773, 17050363,
    17050146, 17050144, 17050365, 23072025, 17050966, 17050968, 18877722, 16968383, 10666035,
    16968180, 16968385, 10518532, 8555426, 10652574, 12749728, 31492408, 19038250, 27297876,
    12782585, 23298523, 18907799, 19105299, 27296406, 23332405, 18924210, 19138103, 27312817,
    17049301, 17048473, 17049303, 17048472, 15010168, 18907232, 10815640, 12913594, 18925240,
    18957186, 23152313, 27313025]⟩,
  ⟨2955487255461888,
    0xf000e000d000c000b000a0842035908480959000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005036302720872036900000000,
    2261038,
    [12746846, 14902843, 10503738, 14902778, 14902719, 19039678, 31679935, 2262462, 14902692,
    14902673, 14901362, 2262417, 14698152, 6512704, 10503847, 14903017, 14902955, 31679705,
    31680171, 14902489, 2113545, 12902503, 14902913, 14902479, 23102917, 27264452, 18875844,
    18908613, 18875904, 18908735, 23103039, 27264512, 19039638, 31679894, 14902678, 2262422,
    14902582, 2261297, 14901955, 10649906, 14902642, 163894, 14902615, 10505049, 14902589,
    17047862, 31679805, 270646]⟩,
  ⟨1565704557953024,
    0xf000e000d000c000b000a0849085908420359000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005028302930693028700000000,
    2261039,
    [8552543, 10806845, 2262588, 10806779, 10806721, 19039680, 27583937, 2262464, 10805363,
    2262418, 10806675, 2262437, 14698153, 2416705, 8660587, 10807016, 10806956, 27583640,
    27584172, 10806424, 10502153, 10806417, 10806914, 8609884, 23102919, 27264454, 18875846,
    18908615, 18875905, 18908736, 23103040, 27264513, 2262438, 2262423, 19039639, 19039654,
    10806581, 270643, 10806580, 10649908, 10806643, 163892, 10806616, 370189, 10806588, 2277687,
    27583804, 10666295]⟩,
  ⟨1512927999819776,
    0xf000e000d000c000b000a8826739900040005000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005000600075833229400000000,
    2179209,
    [8695974, 10555546, 25473190, 2166938, 12898608, 2162689, 4509999, 12636295, 12632069,
    2183318, 2183333, 2183317, 21007857, 25169277, 29363581, 29396465, 29362708, 29395685,
    21007077, 25168404, 29395715, 4229669, 12618277, 21007107, 14729329, 8440154, 2183022,
    12634232, 21127978, 23258773, 16933674, 31647381, 4317991, 6465171, 123688, 14853778, 4245889,
    8470605, 12667042, 12635925, 29411047, 4244415, 12633831, 21021631, 12666591, 12633018,
    4245214, 8471483]⟩,
  ⟨334251534843904,
    0xf000e000d000c000b000a8492385908490859000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005026302730087006900000000,
    10707059,
    [6409534, 118027, 4312329, 2215228, 25332642, 166819, 8555426, 16944035, 166589, 8757448,
    2261039, 8553710, 10710504, 273849, 10710502, 273847, 10710511, 17051068, 27487727, 273852,
    8757258, 273787, 10710802, 8757257, 25349032, 183209, 8571817, 16960424, 6442305, 16928022,
    21122326, 2248001, 10708029, 27484373, 10707157, 27485245, 14976545, 164460, 368947, 8553067,
    8554569, 8757338, 12748894, 8757337, 31835687, 16958067, 27641383, 25346675]⟩,
  ⟨1284229581242368,
    0xf000e000d000c000b000a8425435908420359000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006900876387692700000000,
    8757359,
    [8757257, 14952591, 273784, 2154608, 273832, 27520490, 17051048, 31714794, 273826, 10710504,
    273827, 14904807, 14698796, 10551416, 10504260, 12699949, 23201312, 18874980, 19007008,
    27263588, 6455382, 2114143, 2262557, 10502750, 23104786, 273719, 17050935, 18910482, 18875292,
    18908174, 23102478, 27263900, 4319653, 2222469, 125317, 6416805, 6360335, 273714, 273715,
    273680, 2116281, 2162747, 371191, 10504888, 27282330, 2116507, 10505114, 18893723]⟩,
  ⟨562949953421312,
    0xf000e000d000c000b000a8422335908420359000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005696327870087006900000000,
    368717,
    [8552567, 8505442, 14952545, 12699718, 14951014, 31729183, 31728230, 14951967, 14951010,
    14951964, 14951011, 14951963, 14952591, 8757257, 14952590, 272546, 14952593, 17049763,
    31729809, 272547, 368647, 273831, 14952568, 273830, 14952165, 31728577, 14951361, 31729381,
    23357515, 25299044, 29493348, 31746123, 31729716, 31746090, 23357482, 14952500, 6587753,
    2261393, 2393448, 10650002, 14952480, 163921, 2263062, 273718, 6669675, 2277780, 2475371,
    10666388]⟩,
  ⟨4697113673859072,
    0xf000e000d000c000b000a8462375908460759000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005056302740087006900000000,
    31711349,
    [6409541, 25267470, 29461773, 2215236, 2277427, 19032768, 16968385, 16935414, 2190035,
    2155690, 92680, 58615, 31714794, 273862, 31714793, 273861, 31715158, 8757257, 31715157,
    273789, 385034, 273866, 31714801, 273865, 29491823, 31712729, 21103216, 29558308, 27345018,
    31713584, 31715056, 29493323, 29508214, 25445930, 21119607, 29640233, 29509238, 4342489,
    12732020, 21119706, 272710, 29368443, 272484, 273736, 29541998, 29508305, 21120621, 25346770]⟩]

end Cert

end

/-! ### Certificate data for five generators -/

section

namespace Cert

/-- letter tables of the permutations -/
private def pcL5 : Blocks := [
  0xfedc9876ba543210fedc76ba98543210fedcba7698543210fedc98ba76543210fedcba9876543210,
  0xfedc54ba98763210fedcba5498763210fedc98ba54763210fedcba9854763210fedc7698ba543210,
  0xfedcba5476983210fedc76ba54983210fedcba7654983210fedc5498ba763210fedc9854ba763210,
  0xfedc769854ba3210fedc987654ba3210fedc5476ba983210fedc7654ba983210fedc54ba76983210,
  0xfedcba9876325410fedc547698ba3210fedc765498ba3210fedc549876ba3210fedc985476ba3210,
  0xfedc7698ba325410fedc9876ba325410fedc76ba98325410fedcba7698325410fedc98ba76325410,
  0xfedc9832ba765410fedc32ba98765410fedcba3298765410fedc98ba32765410fedcba9832765410,
  0xfedc32ba76985410fedcba3276985410fedc76ba32985410fedcba7632985410fedc3298ba765410,
  0xfedc983276ba5410fedc769832ba5410fedc987632ba5410fedc3276ba985410fedc7632ba985410,
  0xfedc98ba54327610fedcba9854327610fedc327698ba5410fedc763298ba5410fedc329876ba5410,
  0xfedcba9832547610fedc5498ba327610fedc9854ba327610fedc54ba98327610fedcba5498327610,
  0xfedc3298ba547610fedc9832ba547610fedc32ba98547610fedcba3298547610fedc98ba32547610,
  0xfedc5432ba987610fedc32ba54987610fedcba3254987610fedc54ba32987610fedcba5432987610,
  0xfedc329854ba7610fedc983254ba7610fedc549832ba7610fedc985432ba7610fedc3254ba987610,
  0xfedcba5476329810fedc76ba54329810fedcba7654329810fedc325498ba7610fedc543298ba7610,
  0xfedc76ba32549810fedcba7632549810fedc5476ba329810fedc7654ba329810fedc54ba76329810,
  0xfedcba5432769810fedc3276ba549810fedc7632ba549810fedc32ba76549810fedcba3276549810,
  0xfedc3254ba769810fedc5432ba769810fedc32ba54769810fedcba3254769810fedc54ba32769810,
  0xfedc543276ba9810fedc327654ba9810fedc763254ba9810fedc547632ba9810fedc765432ba9810,
  0xfedc54987632ba10fedc98547632ba10fedc76985432ba10fedc98765432ba10fedc325476ba9810,
  0xfedc98327654ba10fedc76983254ba10fedc98763254ba10fedc54769832ba10fedc76549832ba10,
  0xfedc54983276ba10fedc98543276ba10fedc32769854ba10fedc76329854ba10fedc32987654ba10,
  0xfedc76543298ba10fedc32549876ba10fedc54329876ba10fedc32985476ba10fedc98325476ba10,
  0xfedc32547698ba10fedc54327698ba10fedc32765498ba10fedc76325498ba10fedc54763298ba10]

/-- packed form of `pcL5` -/
private noncomputable def pcT5 : ℕ := jn 320 pcL5

/-- nibble codes of the permutations -/
private def cdL5 : Blocks := [
  0x3142000014320000413200003412000043120000234100003241000024310000423100003421000043210,
  0x1324000031240000231400003214000012430000214300001423000041230000241300004213000013420,
  0x4032100034021000430210002340100032401000243010004230100034201000432010001234000021340,
  0x2304100032041000024310002043100004231000402310002403100042031000034210003042100004321,
  0x4301200013402000314020001430200041302000341020004310200002341000203410000324100030241,
  0x143200010432000041320004013200014032000410320000341200030412000043120004031200034012,
  0x2140300014203000412030002410300042103000013420001034200003142000301420001304200031042,
  0x412300040123000140230004102300002413000204130000421300040213000240130004201300012403,
  0x3120400023104000321040000124300010243000021430002014300012043000210430000142300010423,
  0x1302400031024000023140002031400003214000302140002301400032014000123040002130400013204,
  0x1234000102340000213400020134000120340002103400001324000103240000312400030124]

/-- packed form of `cdL5` -/
private noncomputable def cdT5 : ℕ := jn 352 cdL5

/-- inverses of the permutations -/
private def ivL5 : Blocks := [
  0x624a34326149604831301d1b1c1a19181711150f0b091610140e0a08130d120c0706050304020100,
  0x3a382e282c262220735b6d55433d725a6c54423c674f664e37362b252a241f1e654d634b3533644c,
  0x775f71594741755d6f57453f6b5369513b392f292d272321765e70584640745c6e56443e6a526850]

/-- packed form of `ivL5` -/
private noncomputable def ivT5 : ℕ := jn 320 ivL5

/-- multiplication table of the permutations -/
private def mtL5 : Blocks := [
  0x27262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a2928,
  0x77767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a59585756555453525150,
  0x2d2c2b2a212023221e1f1b1a1d1c181911100f0e0d0c17161514131209080b0a0607030205040001,
  0x676665646362616041403f3e3d3c47464544434239383b3a36373332353430312928272625242f2e,
  0x5f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494877767574737271706f6e6d6c6b6a6968,
  0x21201f1e2928272625241c1d19181b1a1514171612130b0a0908070611100f0e0d0c040501000302,
  0x37363534333231305f5e5d5c5b5a595857565554535251504f4e4d4c4b4a49482d2c2f2e2a2b2322,
  0x71706f6e6d6c77767574737269686b6a666763626564606147464544434241403f3e3d3c3b3a3938,
  0x2f2e2a2b27262928242519181c1d1a1b0b0a090807061514171612130f0e11100c0d010004050203,
  0x66676362656460615958575655545f5e5d5c5b5a515053524e4f4b4a4d4c4849232221201f1e2d2c,
  0x47464544434241403f3e3d3c3b3a3938373635343332313071706f6e6d6c77767574737269686b6a,
  0x23221e1f2f2e2d2c2b2a1a1b18191d1c0f0e11100c0d09080b0a0607171615141312020300010504,
  0x363733323534303177767574737271706f6e6d6c6b6a696867666564636261602726292824252120,
  0x5958575655545f5e5d5c5b5a515053524e4f4b4a4d4c484941403f3e3d3c47464544434239383b3a,
  0x292824252d2c2f2e2a2b18191a1b1c1d09080b0a06070f0e11100c0d151417161213000102030405,
  0x4e4f4b4a4d4c484971706f6e6d6c77767574737269686b6a6667636265646061212023221e1f2726,
  0x41403f3e3d3c47464544434239383b3a36373332353430315958575655545f5e5d5c5b5a51505352,
  0x3f3e3d3c3b3a3938373635343332313016171312151410110d0c0f0e0504030201000b0a09080706,
  0x55544c4d49484b4a2f2e2d2c2b2a292827262524232221201f1e1d1c1b1a19184746454443424140,
  0x7574777672736b6a6968676671706f6e6d6c6465616063625d5c5f5e5a5b535251504f4e59585756,
  0x4544434239383b3a363733323534303110110d0c0f0e16171312151403020504000109080b0a0607,
  0x6d6c6465616063622928272625242f2e2d2c2b2a212023221e1f1b1a1d1c181941403f3e3d3c4746,
  0x5d5c5f5e5a5b535251504f4e5958575655544c4d49484b4a7574777672736b6a6968676671706f6e,
  0x3938373641403f3e3d3c34353130333213121617141505040302010010110d0c0f0e0a0b07060908,
  0x1f1e1d1c1b1a19185d5c5f5e5a5b535251504f4e5958575655544c4d49484b4a4544474642433b3a,
  0x6b6a696867667574777672736f6e71706c6d6160646562632f2e2d2c2b2a29282726252423222120,
  0x474642433f3e41403c3d3130343532330504030201001312161714150d0c10110e0f07060a0b0809,
  0x6c6d616064656263535251504f4e5d5c5f5e5a5b57565958545549484c4d4a4b3b3a393837364544,
  0x2f2e2d2c2b2a292827262524232221201f1e1d1c1b1a19186b6a696867667574777672736f6e7170,
  0x3b3a36374746454443423233303135340d0c10110e0f030205040001161713121514080906070b0a,
  0x1e1f1b1a1d1c18197574777672736b6a6968676671706f6e6d6c6465616063623f3e41403c3d3938,
  0x535251504f4e5d5c5f5e5a5b57565958545549484c4d4a4b2928272625242f2e2d2c2b2a21202322,
  0x41403c3d4544474642433031323334350302050400010d0c10110e0f131216171415060708090a0b,
  0x545549484c4d4a4b6b6a696867667574777672736f6e71706c6d61606465626339383b3a36373f3e,
  0x2928272625242f2e2d2c2b2a212023221e1f1b1a1d1c1819535251504f4e5d5c5f5e5a5b57565958,
  0x57565554535251504f4e4d4c4b4a49481415121317160a0b0706090804050100030211100f0e0d0c,
  0x3d3c3435313033322d2c2f2e2a2b232221201f1e2928272625241c1d19181b1a5f5e5d5c5b5a5958,
  0x6f6e71706c6d69686b6a66677776757473726263606165644544474642433b3a3938373641403f3e,
  0x5d5c5b5a515053524e4f4b4a4d4c48490a0b070609081415121317160100040502030f0e11100c0d,
  0x7372626360616564232221201f1e2d2c2f2e2a2b27262928242519181c1d1a1b5958575655545f5e,
  0x4544474642433b3a3938373641403f3e3d3c3435313033326f6e71706c6d69686b6a666777767574,
  0x51504f4e5958575655544c4d49484b4a1213141516170405010003020a0b0706090810110d0c0f0e,
  0x25241c1d19181b1a4544474642433b3a3938373641403f3e3d3c3435313033325d5c5f5e5a5b5352,
  0x69686b6a66676f6e71706c6d7574777672736061626364652d2c2f2e2a2b232221201f1e29282726,
  0x5f5e5a5b57565958545549484c4d4a4b04050100030212131415161707060a0b08090d0c10110e0f,
  0x72736061626364653b3a393837364544474642433f3e41403c3d313034353233535251504f4e5d5c,
  0x2d2c2f2e2a2b232221201f1e2928272625241c1d19181b1a69686b6a66676f6e71706c6d75747776,
  0x53524e4f5f5e5d5c5b5a4a4b48494d4c07060a0b08090100040502031415121317160e0f0c0d1110,
  0x242519181c1d1a1b6f6e71706c6d69686b6a66677776757473726263606165645756595854555150,
  0x3b3a393837364544474642433f3e41403c3d313034353233232221201f1e2d2c2f2e2a2b27262928,
  0x595854555d5c5f5e5a5b48494a4b4c4d01000405020307060a0b08091213141516170c0d0e0f1011,
  0x3c3d31303435323369686b6a66676f6e71706c6d757477767273606162636465515053524e4f5756,
  0x232221201f1e2d2c2f2e2a2b27262928242519181c1d1a1b3b3a393837364544474642433f3e4140,
  0x6f6e6d6c6b6a696867666564636261600e0f0c0d1110080906070b0a020300010504171615141312,
  0x4342323330313534272629282425212023221e1f2f2e2d2c2b2a1a1b18191d1c7776757473727170,
  0x575659585455515053524e4f5f5e5d5c5b5a4a4b48494d4c3f3e41403c3d39383b3a363747464544,
  0x7574737269686b6a6667636265646061080906070b0a0e0f0c0d1110000102030405151417161213,
  0x5b5a4a4b48494d4c212023221e1f2726292824252d2c2f2e2a2b18191a1b1c1d71706f6e6d6c7776,
  0x3f3e41403c3d39383b3a3637474645444342323330313534575659585455515053524e4f5f5e5d5c,
  0x6968676671706f6e6d6c6465616063620c0d0e0f1011020300010504080906070b0a161713121514,
  0x2b2a1a1b18191d1c3f3e41403c3d39383b3a36374746454443423233303135347574777672736b6a,
  0x515053524e4f5756595854555d5c5f5e5a5b48494a4b4c4d272629282425212023221e1f2f2e2d2c,
  0x777672736f6e71706c6d6160646562630203000105040c0d0e0f1011060708090a0b131216171415,
  0x5a5b48494a4b4c4d39383b3a36373f3e41403c3d4544474642433031323334356b6a696867667574,
  0x272629282425212023221e1f2f2e2d2c2b2a1a1b18191d1c515053524e4f5756595854555d5c5f5e,
  0x6b6a6667777675747372626360616564060708090a0b0001020304050e0f0c0d1110141512131716,
  0x2a2b18191a1b1c1d575659585455515053524e4f5f5e5d5c5b5a4a4b48494d4c6f6e71706c6d6968,
  0x39383b3a36373f3e41403c3d454447464243303132333435212023221e1f2726292824252d2c2f2e,
  0x71706c6d757477767273606162636465000102030405060708090a0b0c0d0e0f1011121314151617,
  0x4243303132333435515053524e4f5756595854555d5c5f5e5a5b48494a4b4c4d69686b6a66676f6e,
  0x212023221e1f2726292824252d2c2f2e2a2b18191a1b1c1d39383b3a36373f3e41403c3d45444746,
  0xf0e0d0c0b0a090807060504030201002f2e2d2c2b2a292827262524232221201f1e1d1c1b1a1918,
  0x4948535251504f4e46474342454440413d3c3f3e3534333231303b3a393837361716151413121110,
  0x76777372757470716d6c6f6e6564636261606b6a696867665e5f5b5a5d5c5859555457564d4c4b4a,
  0x1514131209080b0a06070302050400012928272625242f2e2d2c2b2a212023221e1f1b1a1d1c1819,
  0x61606b6a6968676640413d3c3f3e46474342454433323534303139383b3a363711100f0e0d0c1716,
  0x5e5f5b5a5d5c5859555457564d4c4b4a4948535251504f4e76777372757470716d6c6f6e65646362,
  0x908070611100f0e0d0c0405010003022d2c2f2e2a2b232221201f1e2928272625241c1d19181b1a,
  0x31303b3a393837365e5f5b5a5d5c5859555457564d4c4b4a4948535251504f4e1514171612130b0a,
  0x70716d6c6f6e76777372757463626564606169686b6a666746474342454440413d3c3f3e35343332,
  0x171612130f0e11100c0d010004050203232221201f1e2d2c2f2e2a2b27262928242519181c1d1a1b,
  0x606169686b6a66675859555457565e5f5b5a5d5c4b4a4d4c4849515053524e4f0b0a090807061514,
  0x46474342454440413d3c3f3e3534333231303b3a3938373670716d6c6f6e76777372757463626564,
  0xb0a0607171615141312020300010504272629282425212023221e1f2f2e2d2c2b2a1a1b18191d1c,
  0x303139383b3a363776777372757470716d6c6f6e6564636261606b6a696867660f0e11100c0d0908,
  0x5859555457565e5f5b5a5d5c4b4a4d4c4849515053524e4f40413d3c3f3e46474342454433323534,
  0x11100c0d151417161213000102030405212023221e1f2726292824252d2c2f2e2a2b18191a1b1c1d,
  0x4849515053524e4f70716d6c6f6e76777372757463626564606169686b6a666709080b0a06070f0e,
  0x40413d3c3f3e46474342454433323534303139383b3a36375859555457565e5f5b5a5d5c4b4a4d4c,
  0x3d3c3f3e3534333231303b3a393837362e2f2b2a2d2c2829252427261d1c1b1a1918232221201f1e,
  0x575652534f4e515017161514131211100f0e0d0c0b0a090807060504030201004647434245444041,
  0x73727677747565646362616070716d6c6f6e6a6b676669685b5a5e5f5c5d4d4c4b4a494858595554,
  0x4342454433323534303139383b3a36372829252427262e2f2b2a2d2c1b1a1d1c1819212023221e1f,
  0x6f6e6a6b6766696811100f0e0d0c17161514131209080b0a060703020504000140413d3c3f3e4647,
  0x5b5a5e5f5c5d4d4c4b4a494858595554575652534f4e515073727677747565646362616070716d6c,
  0x3332313040413d3c3f3e3a3b373639382b2a2e2f2c2d1d1c1b1a191828292524272622231f1e2120,
  0x7060504030201005b5a5e5f5c5d4d4c4b4a494858595554575652534f4e51504342464744453534,
  0x6564636261607372767774756d6c70716e6f67666a6b686917161514131211100f0e0d0c0b0a0908,
  0x464744453d3c40413e3f37363a3b38391d1c1b1a19182b2a2e2f2c2d2524282926271f1e22232021,
  0x6e6f67666a6b68694d4c4b4a49485b5a5e5f5c5d5554585956574f4e525350513534333231304342,
  0x17161514131211100f0e0d0c0b0a090807060504030201006564636261607372767774756d6c7071,
  0x35343031464743424544383936373b3a2524282926271b1a1d1c18192e2f2b2a2d2c20211e1f2322,
  0x60703020504000173727677747565646362616070716d6c6f6e6a6b676669683d3c40413e3f3332,
  0x4d4c4b4a49485b5a5e5f5c5d5554585956574f4e5253505111100f0e0d0c17161514131209080b0a,
  0x40413e3f434246474445363738393a3b1b1a1d1c18192524282926272b2a2e2f2c2d1e1f20212223,
  0x56574f4e525350516564636261607372767774756d6c70716e6f67666a6b68693332353430313d3c,
  0x11100f0e0d0c17161514131209080b0a06070302050400014d4c4b4a49485b5a5e5f5c5d55545859,
  0x555457564d4c4b4a4948535251504f4e2c2d2a2b2f2e22231f1e21201c1d19181b1a292827262524,
  0x3f3e3a3b373639381514171612130b0a0908070611100f0e0d0c0405010003025e5f5b5a5d5c5859,
  0x6d6c70716e6f636265646061767773727574686966676b6a43424647444535343332313040413d3c,
  0x5b5a5d5c4b4a4d4c4849515053524e4f22231f1e21202c2d2a2b2f2e19181c1d1a1b272629282425,
  0x7574686966676b6a0b0a090807061514171612130f0e11100c0d0100040502035859555457565e5f,
  0x43424647444535343332313040413d3c3f3e3a3b373639386d6c70716e6f63626564606176777372,
  0x4b4a494858595554575652534f4e51502a2b2c2d2e2f1c1d19181b1a22231f1e2120282925242726,
  0xd0c04050100030243424647444535343332313040413d3c3f3e3a3b373639385b5a5e5f5c5d4d4c,
  0x6362656460616d6c70716e6f737276777475666768696a6b1514171612130b0a0908070611100f0e,
  0x5e5f5c5d5554585956574f4e525350511c1d19181b1a2a2b2c2d2e2f1f1e22232021252428292627,
  0x7475666768696a6b3534333231304342464744453d3c40413e3f37363a3b38394d4c4b4a49485b5a,
  0x1514171612130b0a0908070611100f0e0d0c0405010003026362656460616d6c70716e6f73727677,
  0x4d4c48495e5f5b5a5d5c50514e4f53521f1e2223202119181c1d1a1b2c2d2a2b2f2e262724252928,
  0xc0d0100040502036d6c70716e6f636265646061767773727574686966676b6a5554585956574b4a,
  0x3534333231304342464744453d3c40413e3f37363a3b38390b0a090807061514171612130f0e1110,
  0x585956575b5a5e5f5c5d4e4f5051525319181c1d1a1b1f1e222320212a2b2c2d2e2f242526272829,
  0x3e3f37363a3b38396362656460616d6c70716e6f737276777475666768696a6b4b4a4d4c48495554,
  0xb0a090807061514171612130f0e11100c0d0100040502033534333231304342464744453d3c4041,
  0x6d6c6f6e6564636261606b6a6968676626272425292820211e1f23221a1b18191d1c2f2e2d2c2b2a,
  0x4544383936373b3a0f0e11100c0d09080b0a06071716151413120203000105047677737275747071,
  0x5554585956574b4a4d4c48495e5f5b5a5d5c50514e4f53523d3c40413e3f33323534303146474342,
  0x7372757463626564606169686b6a666720211e1f232226272425292818191a1b1c1d2d2c2f2e2a2b,
  0x5d5c50514e4f535209080b0a06070f0e11100c0d15141716121300010203040570716d6c6f6e7677,
  0x3d3c40413e3f333235343031464743424544383936373b3a5554585956574b4a4d4c48495e5f5b5a,
  0x6362616070716d6c6f6e6a6b676669682425262728291a1b18191d1c20211e1f23222e2f2b2a2d2c,
  0x13120203000105043d3c40413e3f333235343031464743424544383936373b3a7372767774756564,
  0x4b4a4d4c48495554585956575b5a5e5f5c5d4e4f505152530f0e11100c0d09080b0a060717161514,
  0x767774756d6c70716e6f67666a6b68691a1b18191d1c2425262728291e1f202122232b2a2e2f2c2d,
  0x5c5d4e4f505152533332353430313d3c40413e3f434246474445363738393a3b6564636261607372,
  0xf0e11100c0d09080b0a06071716151413120203000105044b4a4d4c48495554585956575b5a5e5f,
  0x65646061767773727574686966676b6a1e1f2021222318191a1b1c1d2627242529282c2d2a2b2f2e,
  0x12130001020304055554585956574b4a4d4c48495e5f5b5a5d5c50514e4f53526d6c70716e6f6362,
  0x3332353430313d3c40413e3f434246474445363738393a3b09080b0a06070f0e11100c0d15141716,
  0x70716e6f737276777475666768696a6b18191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f,
  0x4445363738393a3b4b4a4d4c48495554585956575b5a5e5f5c5d4e4f505152536362656460616d6c,
  0x9080b0a06070f0e11100c0d1514171612130001020304053332353430313d3c40413e3f43424647,
  0xd0c0f0e0504030201000b0a0908070647464544434241403f3e3d3c3b3a39383736353433323130,
  0x4b4a5958575655542e2f2b2a2d2c2829252427261d1c1b1a1918232221201f1e1617131215141011,
  0x7475727377766a6b6766696864656160636271706f6e6d6c5c5d5a5b5f5e52534f4e51504c4d4948,
  0x1312151403020504000109080b0a060741403f3e3d3c47464544434239383b3a3637333235343031,
  0x636271706f6e6d6c2829252427262e2f2b2a2d2c1b1a1d1c1819212023221e1f10110d0c0f0e1617,
  0x5c5d5a5b5f5e52534f4e51504c4d49484b4a5958575655547475727377766a6b6766696864656160,
  0x302010010110d0c0f0e0a0b070609084544474642433b3a3938373641403f3e3d3c343531303332,
  0x1918232221201f1e5c5d5a5b5f5e52534f4e51504c4d49484b4a5958575655541312161714150504,
  0x6a6b676669687475727377766160646562636f6e71706c6d2e2f2b2a2d2c2829252427261d1c1b1a,
  0x161714150d0c10110e0f07060a0b08093b3a393837364544474642433f3e41403c3d313034353233,
  0x62636f6e71706c6d52534f4e51505c5d5a5b5f5e49484c4d4a4b5756595854550504030201001312,
  0x2e2f2b2a2d2c2829252427261d1c1b1a1918232221201f1e6a6b6766696874757273777661606465,
  0x5040001161713121514080906070b0a3f3e41403c3d39383b3a3637474645444342323330313534,
  0x1819212023221e1f7475727377766a6b6766696864656160636271706f6e6d6c0d0c10110e0f0302,
  0x52534f4e51505c5d5a5b5f5e49484c4d4a4b5756595854552829252427262e2f2b2a2d2c1b1a1d1c,
  0x10110e0f131216171415060708090a0b39383b3a36373f3e41403c3d454447464243303132333435,
  0x4a4b5756595854556a6b676669687475727377766160646562636f6e71706c6d0302050400010d0c,
  0x2829252427262e2f2b2a2d2c1b1a1d1c1819212023221e1f52534f4e51505c5d5a5b5f5e49484c4d,
  0x252427261d1c1b1a1918232221201f1e46474342454440413d3c3f3e3534333231303b3a39383736,
  0x515058595554575616171312151410110d0c0f0e0504030201000b0a090807062e2f2b2a2d2c2829,
  0x7273747576776465616063626a6b6766696870716d6c6f6e5a5b5c5d5e5f4c4d49484b4a52534f4e,
  0x2b2a2d2c1b1a1d1c1819212023221e1f40413d3c3f3e46474342454433323534303139383b3a3637,
  0x696870716d6c6f6e10110d0c0f0e16171312151403020504000109080b0a06072829252427262e2f,
  0x5a5b5c5d5e5f4c4d49484b4a52534f4e51505859555457567273747576776465616063626a6b6766,
  0x1b1a191828292524272622231f1e212043424647444535343332313040413d3c3f3e3a3b37363938,
  0x1000b0a090807065a5b5c5d5e5f4c4d49484b4a52534f4e51505859555457562b2a2e2f2c2d1d1c,
  0x64656160636272737475767767666a6b68696d6c70716e6f16171312151410110d0c0f0e05040302,
  0x2e2f2c2d2524282926271f1e222320213534333231304342464744453d3c40413e3f37363a3b3839,
  0x68696d6c70716e6f4c4d49484b4a5a5b5c5d5e5f4f4e525350515554585956571d1c1b1a19182b2a,
  0x16171312151410110d0c0f0e0504030201000b0a0908070664656160636272737475767767666a6b,
  0x1d1c18192e2f2b2a2d2c20211e1f23223d3c40413e3f333235343031464743424544383936373b3a,
  0x109080b0a06077273747576776465616063626a6b6766696870716d6c6f6e2524282926271b1a,
  0x4c4d49484b4a5a5b5c5d5e5f4f4e5253505155545859565710110d0c0f0e16171312151403020504,
  0x282926272b2a2e2f2c2d1e1f202122233332353430313d3c40413e3f434246474445363738393a3b,
  0x505155545859565764656160636272737475767767666a6b68696d6c70716e6f1b1a1d1c18192524,
  0x10110d0c0f0e16171312151403020504000109080b0a06074c4d49484b4a5a5b5c5d5e5f4f4e5253,
  0x4f4e51504c4d49484b4a5958575655544445424347463a3b3736393834353130333241403f3e3d3c,
  0x272622231f1e212013121617141505040302010010110d0c0f0e0a0b070609085c5d5a5b5f5e5253,
  0x67666a6b68696160646562637475727377766e6f6c6d71702b2a2e2f2c2d1d1c1b1a191828292524,
  0x5a5b5f5e49484c4d4a4b5756595854553a3b373639384445424347463130343532333f3e41403c3d,
  0x77766e6f6c6d71700504030201001312161714150d0c10110e0f07060a0b080952534f4e51505c5d,
  0x2b2a2e2f2c2d1d1c1b1a191828292524272622231f1e212067666a6b686961606465626374757273,
  0x49484b4a52534f4e51505859555457564243444546473435313033323a3b3736393840413d3c3f3e,
  0xf0e0a0b070609082b2a2e2f2c2d1d1c1b1a191828292524272622231f1e21205a5b5c5d5e5f4c4d,
  0x61606465626367666a6b68697273747576776c6d6e6f707113121617141505040302010010110d0c,
  0x5c5d5e5f4f4e5253505155545859565734353130333242434445464737363a3b38393d3c40413e3f,
  0x76776c6d6e6f70711d1c1b1a19182b2a2e2f2c2d2524282926271f1e222320214c4d49484b4a5a5b,
  0x13121617141505040302010010110d0c0f0e0a0b0706090861606465626367666a6b686972737475,
  0x4c4d4a4b5c5d5a5b5f5e56575455595837363a3b38393130343532334445424347463e3f3c3d4140,
  0xe0f07060a0b080967666a6b68696160646562637475727377766e6f6c6d71704f4e525350514948,
  0x1d1c1b1a19182b2a2e2f2c2d2524282926271f1e222320210504030201001312161714150d0c1011,
  0x525350515a5b5c5d5e5f54555657585931303435323337363a3b38394243444546473c3d3e3f4041,
  0x26271f1e2223202161606465626367666a6b68697273747576776c6d6e6f707149484c4d4a4b4f4e,
  0x504030201001312161714150d0c10110e0f07060a0b08091d1c1b1a19182b2a2e2f2c2d25242829,
  0x6766696864656160636271706f6e6d6c3e3f3c3d4140383936373b3a323330313534474645444342,
  0x2d2c20211e1f23220d0c10110e0f030205040001161713121514080906070b0a7475727377766a6b,
  0x4f4e5253505149484c4d4a4b5c5d5a5b5f5e5657545559582524282926271b1a1d1c18192e2f2b2a,
  0x727377766160646562636f6e71706c6d383936373b3a3e3f3c3d4140303132333435454447464243,
  0x5f5e5657545559580302050400010d0c10110e0f131216171415060708090a0b6a6b676669687475,
  0x2524282926271b1a1d1c18192e2f2b2a2d2c20211e1f23224f4e5253505149484c4d4a4b5c5d5a5b,
  0x616063626a6b6766696870716d6c6f6e3c3d3e3f4041323330313534383936373b3a464743424544,
  0x1514080906070b0a2524282926271b1a1d1c18192e2f2b2a2d2c20211e1f23227273747576776465,
  0x49484c4d4a4b4f4e525350515a5b5c5d5e5f5455565758590d0c10110e0f03020504000116171312,
  0x7475767767666a6b68696d6c70716e6f3233303135343c3d3e3f4041363738393a3b434246474445,
  0x5e5f5455565758591b1a1d1c18192524282926272b2a2e2f2c2d1e1f202122236465616063627273,
  0xd0c10110e0f030205040001161713121514080906070b0a49484c4d4a4b4f4e525350515a5b5c5d,
  0x646562637475727377766e6f6c6d7170363738393a3b3031323334353e3f3c3d4140444542434746,
  0x1415060708090a0b4f4e5253505149484c4d4a4b5c5d5a5b5f5e56575455595867666a6b68696160,
  0x1b1a1d1c18192524282926272b2a2e2f2c2d1e1f202122230302050400010d0c10110e0f13121617,
  0x6a6b68697273747576776c6d6e6f7071303132333435363738393a3b3c3d3e3f4041424344454647,
  0x2c2d1e1f2021222349484c4d4a4b4f4e525350515a5b5c5d5e5f5455565758596160646562636766,
  0x302050400010d0c10110e0f131216171415060708090a0b1b1a1d1c18192524282926272b2a2e2f,
  0x706090804050100030211100f0e0d0c5f5e5d5c5b5a595857565554535251504f4e4d4c4b4a4948,
  0x333241403f3e3d3c2c2d2a2b2f2e22231f1e21201c1d19181b1a2928272625241415121317160a0b,
  0x6e6f6c6d7170686966676b6a6263606165647776757473724445424347463a3b3736393834353130,
  0x121317160100040502030f0e11100c0d5958575655545f5e5d5c5b5a515053524e4f4b4a4d4c4849,
  0x656477767574737222231f1e21202c2d2a2b2f2e19181c1d1a1b2726292824250a0b070609081415,
  0x4445424347463a3b3736393834353130333241403f3e3d3c6e6f6c6d7170686966676b6a62636061,
  0x10003020a0b0706090810110d0c0f0e5d5c5f5e5a5b535251504f4e5958575655544c4d49484b4a,
  0x1b1a2928272625244445424347463a3b3736393834353130333241403f3e3d3c1213141516170405,
  0x686966676b6a6e6f6c6d71706061626364657574777672732c2d2a2b2f2e22231f1e21201c1d1918,
  0x1415161707060a0b08090d0c10110e0f535251504f4e5d5c5f5e5a5b57565958545549484c4d4a4b,
  0x64657574777672733a3b373639384445424347463130343532333f3e41403c3d0405010003021213,
  0x2c2d2a2b2f2e22231f1e21201c1d19181b1a292827262524686966676b6a6e6f6c6d717060616263,
  0x40502031415121317160e0f0c0d1110575659585455515053524e4f5f5e5d5c5b5a4a4b48494d4c,
  0x1a1b2726292824256e6f6c6d7170686966676b6a62636061656477767574737207060a0b08090100,
  0x3a3b373639384445424347463130343532333f3e41403c3d22231f1e21202c2d2a2b2f2e19181c1d,
  0xa0b08091213141516170c0d0e0f1011515053524e4f5756595854555d5c5f5e5a5b48494a4b4c4d,
  0x32333f3e41403c3d686966676b6a6e6f6c6d71706061626364657574777672730100040502030706,
  0x22231f1e21202c2d2a2b2f2e19181c1d1a1b2726292824253a3b3736393844454243474631303435,
  0x1f1e21201c1d19181b1a2928272625245e5f5b5a5d5c5859555457564d4c4b4a4948535251504f4e,
  0x393840413d3c3f3e1415121317160a0b0706090804050100030211100f0e0d0c2c2d2a2b2f2e2223,
  0x6c6d6e6f7071626360616564686966676b6a7677737275744243444546473435313033323a3b3736,
  0x2a2b2f2e19181c1d1a1b2726292824255859555457565e5f5b5a5d5c4b4a4d4c4849515053524e4f,
  0x6b6a7677737275740a0b070609081415121317160100040502030f0e11100c0d22231f1e21202c2d,
  0x4243444546473435313033323a3b3736393840413d3c3f3e6c6d6e6f707162636061656468696667,
  0x19181b1a22231f1e21202829252427265b5a5e5f5c5d4d4c4b4a494858595554575652534f4e5150,
  0x30211100f0e0d0c4243444546473435313033323a3b3736393840413d3c3f3e2a2b2c2d2e2f1c1d,
  0x6263606165646c6d6e6f7071666768696a6b7372767774751415121317160a0b0706090804050100,
  0x2c2d2e2f1f1e222320212524282926274d4c4b4a49485b5a5e5f5c5d5554585956574f4e52535051,
  0x6a6b73727677747534353130333242434445464737363a3b38393d3c40413e3f1c1d19181b1a2a2b,
  0x1415121317160a0b0706090804050100030211100f0e0d0c6263606165646c6d6e6f707166676869,
  0x1c1d1a1b2c2d2a2b2f2e2627242529285554585956574b4a4d4c48495e5f5b5a5d5c50514e4f5352,
  0x2030f0e11100c0d6c6d6e6f7071626360616564686966676b6a7677737275741f1e222320211918,
  0x34353130333242434445464737363a3b38393d3c40413e3f0a0b0706090814151213171601000405,
  0x222320212a2b2c2d2e2f2425262728294b4a4d4c48495554585956575b5a5e5f5c5d4e4f50515253,
  0x38393d3c40413e3f6263606165646c6d6e6f7071666768696a6b73727677747519181c1d1a1b1f1e,
  0xa0b070609081415121317160100040502030f0e11100c0d34353130333242434445464737363a3b,
  0x3736393834353130333241403f3e3d3c5c5d5a5b5f5e52534f4e51504c4d49484b4a595857565554,
  0x21202829252427261213141516170405010003020a0b0706090810110d0c0f0e4445424347463a3b,
  0x666768696a6b6061626364656e6f6c6d71707475727377762a2b2c2d2e2f1c1d19181b1a22231f1e,
  0x424347463130343532333f3e41403c3d52534f4e51505c5d5a5b5f5e49484c4d4a4b575659585455,
  0x717074757273777604050100030212131415161707060a0b08090d0c10110e0f3a3b373639384445,
  0x2a2b2c2d2e2f1c1d19181b1a22231f1e2120282925242726666768696a6b6061626364656e6f6c6d,
  0x313033323a3b3736393840413d3c3f3e5a5b5c5d5e5f4c4d49484b4a52534f4e5150585955545756,
  0x90810110d0c0f0e2a2b2c2d2e2f1c1d19181b1a22231f1e21202829252427264243444546473435,
  0x606162636465666768696a6b6c6d6e6f70717273747576771213141516170405010003020a0b0706,
  0x4445464737363a3b38393d3c40413e3f4c4d49484b4a5a5b5c5d5e5f4f4e52535051555458595657,
  0x70717273747576771c1d19181b1a2a2b2c2d2e2f1f1e222320212524282926273435313033324243,
  0x1213141516170405010003020a0b0706090810110d0c0f0e606162636465666768696a6b6c6d6e6f,
  0x343532334445424347463e3f3c3d41404f4e5253505149484c4d4a4b5c5d5a5b5f5e565754555958,
  0x8090d0c10110e0f666768696a6b6061626364656e6f6c6d717074757273777637363a3b38393130,
  0x1c1d19181b1a2a2b2c2d2e2f1f1e2223202125242829262704050100030212131415161707060a0b,
  0x3a3b38394243444546473c3d3e3f404149484c4d4a4b4f4e525350515a5b5c5d5e5f545556575859,
  0x2021252428292627606162636465666768696a6b6c6d6e6f70717273747576773130343532333736,
  0x4050100030212131415161707060a0b08090d0c10110e0f1c1d19181b1a2a2b2c2d2e2f1f1e2223,
  0x66676b6a62636061656477767574737256575455595850514e4f53524a4b48494d4c5f5e5d5c5b5a,
  0x2f2e26272425292807060a0b08090100040502031415121317160e0f0c0d11106e6f6c6d71706869,
  0x37363a3b38393130343532334445424347463e3f3c3d41401f1e2223202119181c1d1a1b2c2d2a2b,
  0x6c6d717060616263646575747776727350514e4f535256575455595848494a4b4c4d5d5c5f5e5a5b,
  0x47463e3f3c3d414001000405020307060a0b08091213141516170c0d0e0f1011686966676b6a6e6f,
  0x1f1e2223202119181c1d1a1b2c2d2a2b2f2e26272425292837363a3b383931303435323344454243,
  0x60616564686966676b6a7677737275745455565758594a4b48494d4c50514e4f53525e5f5b5a5d5c,
  0x17160e0f0c0d11101f1e2223202119181c1d1a1b2c2d2a2b2f2e2627242529286c6d6e6f70716263,
  0x31303435323337363a3b38394243444546473c3d3e3f404107060a0b080901000405020314151213,
  0x6e6f7071666768696a6b7372767774754a4b48494d4c5455565758594e4f505152535b5a5e5f5c5d,
  0x46473c3d3e3f404119181c1d1a1b1f1e222320212a2b2c2d2e2f2425262728296263606165646c6d,
  0x7060a0b08090100040502031415121317160e0f0c0d111031303435323337363a3b383942434445,
  0x626364656e6f6c6d71707475727377764e4f5051525348494a4b4c4d5657545559585c5d5a5b5f5e,
  0x16170c0d0e0f101137363a3b38393130343532334445424347463e3f3c3d4140666768696a6b6061,
  0x19181c1d1a1b1f1e222320212a2b2c2d2e2f24252627282901000405020307060a0b080912131415,
  0x68696a6b6c6d6e6f707172737475767748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f,
  0x2e2f24252627282931303435323337363a3b38394243444546473c3d3e3f40416061626364656667,
  0x1000405020307060a0b08091213141516170c0d0e0f101119181c1d1a1b1f1e222320212a2b2c2d,
  0x6070b0a02030001050417161514131277767574737271706f6e6d6c6b6a69686766656463626160,
  0x353447464544434226272425292820211e1f23221a1b18191d1c2f2e2d2c2b2a0e0f0c0d11100809,
  0x56575455595850514e4f53524a4b48494d4c5f5e5d5c5b5a3e3f3c3d4140383936373b3a32333031,
  0xc0d111000010203040515141716121371706f6e6d6c77767574737269686b6a6667636265646061,
  0x4d4c5f5e5d5c5b5a20211e1f232226272425292818191a1b1c1d2d2c2f2e2a2b080906070b0a0e0f,
  0x3e3f3c3d4140383936373b3a32333031353447464544434256575455595850514e4f53524a4b4849,
  0x10504080906070b0a1617131215147574777672736b6a6968676671706f6e6d6c646561606362,
  0x1d1c2f2e2d2c2b2a3e3f3c3d4140383936373b3a3233303135344746454443420c0d0e0f10110203,
  0x50514e4f535256575455595848494a4b4c4d5d5c5f5e5a5b26272425292820211e1f23221a1b1819,
  0xe0f1011060708090a0b1312161714156b6a696867667574777672736f6e71706c6d616064656263,
  0x4c4d5d5c5f5e5a5b383936373b3a3e3f3c3d41403031323334354544474642430203000105040c0d,
  0x26272425292820211e1f23221a1b18191d1c2f2e2d2c2b2a50514e4f535256575455595848494a4b,
  0x20304050e0f0c0d11101415121317166f6e71706c6d69686b6a6667777675747372626360616564,
  0x1c1d2d2c2f2e2a2b56575455595850514e4f53524a4b48494d4c5f5e5d5c5b5a060708090a0b0001,
  0x383936373b3a3e3f3c3d414030313233343545444746424320211e1f232226272425292818191a1b,
  0x8090a0b0c0d0e0f101112131415161769686b6a66676f6e71706c6d757477767273606162636465,
  0x343545444746424350514e4f535256575455595848494a4b4c4d5d5c5f5e5a5b0001020304050607,
  0x20211e1f232226272425292818191a1b1c1d2d2c2f2e2a2b383936373b3a3e3f3c3d414030313233,
  0x1e1f23221a1b18191d1c2f2e2d2c2b2a76777372757470716d6c6f6e6564636261606b6a69686766,
  0x3b3a4647434245440e0f0c0d1110080906070b0a0203000105041716151413122627242529282021,
  0x5455565758594a4b48494d4c50514e4f53525e5f5b5a5d5c3c3d3e3f404132333031353438393637,
  0x2425292818191a1b1c1d2d2c2f2e2a2b70716d6c6f6e76777372757463626564606169686b6a6667,
  0x53525e5f5b5a5d5c080906070b0a0e0f0c0d111000010203040515141716121320211e1f23222627,
  0x3c3d3e3f4041323330313534383936373b3a4647434245445455565758594a4b48494d4c50514e4f,
  0x18191d1c20211e1f23222e2f2b2a2d2c73727677747565646362616070716d6c6f6e6a6b67666968,
  0x5041716151413123c3d3e3f4041323330313534383936373b3a4647434245442425262728291a1b,
  0x4a4b48494d4c5455565758594e4f505152535b5a5e5f5c5d0e0f0c0d1110080906070b0a02030001,
  0x262728291e1f202122232b2a2e2f2c2d6564636261607372767774756d6c70716e6f67666a6b6869,
  0x52535b5a5e5f5c5d3233303135343c3d3e3f4041363738393a3b4342464744451a1b18191d1c2425,
  0xe0f0c0d1110080906070b0a0203000105041716151413124a4b48494d4c5455565758594e4f5051,
  0x1a1b1c1d2627242529282c2d2a2b2f2e6d6c70716e6f636265646061767773727574686966676b6a,
  0x4051514171612135455565758594a4b48494d4c50514e4f53525e5f5b5a5d5c1e1f202122231819,
  0x3233303135343c3d3e3f4041363738393a3b434246474445080906070b0a0e0f0c0d111000010203,
  0x202122232425262728292a2b2c2d2e2f6362656460616d6c70716e6f737276777475666768696a6b,
  0x3a3b4342464744454a4b48494d4c5455565758594e4f505152535b5a5e5f5c5d18191a1b1c1d1e1f,
  0x80906070b0a0e0f0c0d11100001020304051514171612133233303135343c3d3e3f404136373839,
  0x36373b3a3233303135344746454443427475727377766a6b6766696864656160636271706f6e6d6c,
  0x23222e2f2b2a2d2c0c0d0e0f1011020300010504080906070b0a1617131215143e3f3c3d41403839,
  0x4e4f5051525348494a4b4c4d5657545559585c5d5a5b5f5e2425262728291a1b18191d1c20211e1f,
  0x3c3d41403031323334354544474642436a6b676669687475727377766160646562636f6e71706c6d,
  0x59585c5d5a5b5f5e0203000105040c0d0e0f1011060708090a0b131216171415383936373b3a3e3f,
  0x2425262728291a1b18191d1c20211e1f23222e2f2b2a2d2c4e4f5051525348494a4b4c4d56575455,
  0x30313534383936373b3a4647434245447273747576776465616063626a6b6766696870716d6c6f6e,
  0xb0a1617131215142425262728291a1b18191d1c20211e1f23222e2f2b2a2d2c3c3d3e3f40413233,
  0x48494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f0c0d0e0f101102030001050408090607,
  0x3e3f4041363738393a3b43424647444564656160636272737475767767666a6b68696d6c70716e6f,
  0x58595a5b5c5d5e5f1a1b18191d1c2425262728291e1f202122232b2a2e2f2c2d3233303135343c3d,
  0xc0d0e0f1011020300010504080906070b0a16171312151448494a4b4c4d4e4f5051525354555657,
  0x323334353e3f3c3d414044454243474667666a6b68696160646562637475727377766e6f6c6d7170,
  0xa0b1312161714154e4f5051525348494a4b4c4d5657545559585c5d5a5b5f5e363738393a3b3031,
  0x1a1b18191d1c2425262728291e1f202122232b2a2e2f2c2d0203000105040c0d0e0f101106070809,
  0x38393a3b3c3d3e3f404142434445464761606465626367666a6b68697273747576776c6d6e6f7071,
  0x22232b2a2e2f2c2d48494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f3031323334353637,
  0x203000105040c0d0e0f1011060708090a0b1312161714151a1b18191d1c2425262728291e1f2021,
  0x4e4f53524a4b48494d4c5f5e5d5c5b5a6e6f6c6d7170686966676b6a626360616564777675747372,
  0x29282c2d2a2b2f2e060708090a0b0001020304050e0f0c0d11101415121317165657545559585051,
  0x363738393a3b3031323334353e3f3c3d41404445424347461e1f2021222318191a1b1c1d26272425,
  0x5455595848494a4b4c4d5d5c5f5e5a5b686966676b6a6e6f6c6d7170606162636465757477767273,
  0x4140444542434746000102030405060708090a0b0c0d0e0f101112131415161750514e4f53525657,
  0x1e1f2021222318191a1b1c1d2627242529282c2d2a2b2f2e363738393a3b3031323334353e3f3c3d,
  0x48494d4c50514e4f53525e5f5b5a5d5c6c6d6e6f7071626360616564686966676b6a767773727574,
  0x11101415121317161e1f2021222318191a1b1c1d2627242529282c2d2a2b2f2e5455565758594a4b,
  0x303132333435363738393a3b3c3d3e3f4041424344454647060708090a0b0001020304050e0f0c0d,
  0x565758594e4f505152535b5a5e5f5c5d6263606165646c6d6e6f7071666768696a6b737276777475,
  0x404142434445464718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f4a4b48494d4c5455,
  0x60708090a0b0001020304050e0f0c0d1110141512131716303132333435363738393a3b3c3d3e3f,
  0x4a4b4c4d5657545559585c5d5a5b5f5e666768696a6b6061626364656e6f6c6d7170747572737776,
  0x1011121314151617363738393a3b3031323334353e3f3c3d41404445424347464e4f505152534849,
  0x18191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f000102030405060708090a0b0c0d0e0f,
  0x505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f7071727374757677,
  0x28292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f,
  0x102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f2021222324252627]

/-- packed form of `mtL5` -/
private noncomputable def mtT5 : ℕ := jn 320 mtL5

/-- representatives of the permutations with given first images -/
private def cnL5 : Blocks := [
  0x0, 0x0, 0x0,
  0x18181818181818181818181818181818000000000000000000000000000000000000000000000000,
  0x48484848484848483030303030303030303030303030303030303030303030301818181818181818,
  0x60606060606060606060606060606060606060606060606048484848484848484848484848484848,
  0x242424241e1e1e1e1e1e1818181818181212121212120c0c0c0c0c0c060606060606000000000000,
  0x4e4e4848484848484242424242423c3c3c3c3c3c3636363636363030303030302a2a2a2a2a2a2424,
  0x7272727272726c6c6c6c6c6c6666666666666060606060605a5a5a5a5a5a5454545454544e4e4e4e,
  0x26262424222220201e1e1c1c1a1a181816161414121210100e0e0c0c0a0a08080606040402020000,
  0x4e4e4c4c4a4a484846464444424240403e3e3c3c3a3a383836363434323230302e2e2c2c2a2a2828,
  0x76767474727270706e6e6c6c6a6a686866666464626260605e5e5c5c5a5a58585656545452525050,
  0x27262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a2928,
  0x77767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a59585756555453525150,
  0x27262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x4f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a2928,
  0x77767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a59585756555453525150]

/-- packed form of `cnL5` -/
private noncomputable def cnT5 : ℕ := jn 320 cnL5

/-- letter tables of the sign changes -/
private def smL5 : Blocks := [
  0x110000000000000000111100000000000011000000000000000011000000000000000000,
  0x11000011000000001100000000000000001111110000000000111100000000000011001100,
  0x11111100000000001111001100000000111100000000000011001111000000001100110000,
  0x1100001111000000110000110000000011000000110000001100000000000000001111111100,
  0x1111000000000000110011111100000011001111000000001100110011000000110011000000,
  0x1111110011000000111111000000000011110011110000001111001100000000111100001100,
  0x1111111111000000111111110000]

/-- packed form of `smL5` -/
private noncomputable def smT5 : ℕ := jn 320 smL5

/-- offsets of the cells -/
private def ofL5 : Blocks := [
  0x8000000000000000000000006000000000000000000000004000000000000000000000000,
  0x1000000000000000000000000e00000000000000000000000a0000000000000000,
  0x1600000000000000000000001400000000000000000000001200000000,
  0x1c00000000000000000000001a000000000000000000000019000000000000000000000018,
  0x2000000000000000000000001f00000000000000000000001e0000000000000000,
  0x2500000000000000000000002400000000000000000000002200000000,
  0x1c0000001a000000180000001400000012000000100000000c000000080000000400000000,
  0x3c000000380000003600000034000000300000002c00000028000000240000002200000020,
  0x5600000054000000500000004e0000004c000000480000004600000044000000400000003e,
  0x6a000000680000006600000062000000610000005f0000005d0000005c0000005a00000058,
  0x800000007c0000007b0000007900000077000000760000007400000072000000700000006e,
  0x950000009300000091000000900000008e0000008c0000008a000000880000008400000082,
  0x440040003e003a003800340030002c002a002600240020001c001800140010000c000800040000,
  0x8c008800840080007e007a007800740070006c006800640060005c005800540052004e004c0048,
  0xce00ca00c800c400c000bc00ba00b600b400b000ac00a800a600a200a0009c009800940092008e,
  0x1080104010200fe00fc00f800f400f000ee00ec00ea00e600e400e000de00dc00da00d600d400d0,
  0x1440140013c0138013601340132012e012c0128012601240122011e011c0118011601120110010c,
  0x17e017c017a017601740170016e016c016a016601640160015e015a015801540150014c014a0146,
  0xa000000000000000000000008000000000000000000000004000000000000000000000000,
  0x1400000000000000000000001000000000000000000000000c0000000000000000,
  0x1c00000000000000000000001800000000000000000000001600000000,
  0x26000000000000000000000024000000000000000000000022000000000000000000000020,
  0x2b00000000000000000000002a0000000000000000000000280000000000000000,
  0x3100000000000000000000002f00000000000000000000002d00000000,
  0x2a0000002800000024000000200000001c00000018000000100000000c0000000800000000,
  0x5800000054000000500000004c00000044000000400000003c00000034000000320000002e,
  0x84000000800000007800000074000000700000006800000066000000620000005e0000005c,
  0xa6000000a4000000a00000009c0000009a0000009600000092000000900000008c00000088,
  0xc4000000c0000000be000000bc000000ba000000b8000000b4000000b0000000ae000000aa,
  0xe2000000e0000000de000000dc000000d8000000d4000000d2000000ce000000ca000000c8,
  0x780070006c00680064005c00580050004c004400400038003000280024001c0018001000080000,
  0xf400ec00e800e000dc00d400d000c800c000b800b400ac00a800a000980090008c00880084007c,
  0x16c016401600158015001480144013c0138013001280120011c01180114010c0108010000fc00f8,
  0x1d801d001cc01c801c401bc01b801b001ac01a801a4019c01980190018c01880184017c01780170,
  0x23c02340230022802240220021c021802140210020c0208020401fc01f801f001ec01e801e401dc,
  0x29c029802940290028c028802840280027c02740270026802640260025c02540250024802440240,
  0xc000000000000000000000008000000000000000000000004000000000000000000000000,
  0x1600000000000000000000001200000000000000000000000e0000000000000000,
  0x2000000000000000000000001c00000000000000000000001a00000000,
  0x2e00000000000000000000002a000000000000000000000028000000000000000000000024,
  0x380000000000000000000000360000000000000000000000320000000000000000,
  0x3e00000000000000000000003c00000000000000000000003a00000000,
  0x3c000000380000003000000028000000240000001c00000014000000100000000800000000,
  0x78000000700000006c000000640000005c0000005800000050000000480000004400000040,
  0xb4000000ac000000a4000000a000000098000000900000008c000000880000008400000080,
  0xec000000e8000000e0000000d8000000d4000000d0000000cc000000c8000000c0000000b8,
  0x124000001200000011c0000011800000114000001100000010800000100000000fc000000f4,
  0x14c0000014800000144000001400000013c0000013800000134000001300000012c00000128,
  0xc800c000b800b000a8009800900080007800700068005800500040003800300028001800100000,
  0x1980188018001700168016001580148014001300128012001180108010000f000e800e000d800d0,
  0x2580250024802380230022002180210020801f801f001e001d801d001c801c001b801b001a801a0,
  0x32003100308030002f802e802e002d002c802c002b802b002a802a0029802900288027802700260,
  0x3d803d003c803c003b803b003a803a0039803900388038003780368036003500348034003380328,
  0x47804700468046004580450044804400438043004280420041804100408040003f803f003e803e0]

/-- packed form of `ofL5` -/
private noncomputable def ofT5 : ℕ := jn 320 ofL5

/-- masks of the sign changes -/
private def mkL5 : Blocks := [
  0x2000000000002000000000003000000000001000000000001000000000001000000000003,
  0x20000000000010000000000000000000000000000000000020000000000010000000000020000,
  0x200000000000100000000000000000000000000000000,
  0x20003000200020003000300030003000100010003000100010003000100010003000300030003,
  0x30001000100030000000200010000000200010002000200030001000100030002000200030002,
  0x2000100000002000100020002000300010001000300000002000100000002000100020002,
  0x2030303020302030303030303030303010301030303010301030303010301030303030303030303,
  0x3030103010303030201020301030201020301030203020303030103010303030203020303030203,
  0x2010203010302010203010302030203030301030103030302010203010302010203010302030203,
  0x2000000000006000000000003000000000001000000000001000000000005000000000003,
  0x20000000000010000000000040000000000040000000000060000000000050000000000020000,
  0x400000000000200000000000100000000000000000000000400000000,
  0x60003000600060007000300030007000100050003000100050003000500050007000300030007,
  0x30001000500030004000600050004000600050006000600070005000500070002000600030002,
  0x40002000100040006000500020006000300010005000300040002000100040006000500020006,
  0x6070307060706070707030703070707050305070307050305070307050705070707030703070707,
  0x3070503050703070605060705070605060705070607060707070507050707070603060703070603,
  0x6050603050306050607050706030607030705030507030706050603050306050607050706030607,
  0xa000000000006000000000003000000000001000000000009000000000005000000000003,
  0xa00000000000900000000000400000000000c0000000000060000000000050000000000020000,
  0x800000000000400000000000200000000000100000000000800000000000c00000000,
  0xe000b0006000e00070003000b00070009000500030009000d000b0005000d00070003000b0007,
  0xb0009000d000b000c00060005000c000e000d0006000e00070005000d0007000a00060003000a,
  0xc000a0009000c00060005000a00060003000900050003000c000a0009000c000e000d000a000e,
  0xe0f0b0f0e070e0f070f0b070b0f070f0d0b0d070b070d0b0d0f0b0f0d070d0f070f0b070b0f070f,
  0xb0f0d0b0d0f0b0f0e0d0e070d070e0d0e0f0d0f0e070e0f070f0d070d0f070f0e0b0e070b070e0b,
  0xe0d0e0b0d0b0e0d0e070d070e0b0e070b070d0b0d070b070e0d0e0b0d0b0e0d0e0f0d0f0e0b0e0f]

/-- packed form of `mkL5` -/
private noncomputable def mkT5 : ℕ := jn 320 mkL5

/-- tables of the orbit representatives -/
private def oAL5 : Blocks := [
  0xf000e000d000c000b000a0009000800070006000500040035004200000000,
  0xf000e000d000c000b000a0009000800070006005700640035004200000000,
  0xf000e000d000c000b000a0009000800370062000500040035004200000000,
  0xf000e000d000c000b000a0009000800070006005700640037006200000000,
  0xf000e000d000c000b000a0009000800570064000500040035004200000000,
  0xf000e000d000c000b000a0009000800790086000500040035004200000000,
  0xf000e000d000c000b000a0009000800070006053706240037006200000000,
  0xf000e000d000c000b000a0009000803570642000500040035004200000000,
  0xf000e000d000c000b000a0009000800070006053706240003000200000000,
  0xf000e000d000c000b000a0009000803750462000500040003000200000000]

/-- packed form of `oAL5` -/
private noncomputable def oAT5 : ℕ := jn 256 oAL5

/-- tables of the inverses of the orbit representatives -/
private def oBL5 : Blocks := [
  0xf000e000d000c000b000a0009000800070006000500040034005200000000,
  0xf000e000d000c000b000a0009000800070006005600740374056200000000,
  0xf000e000d000c000b000a0009000805270634000500040034005200000000,
  0xf000e000d000c000b000a0009000800070006005600740036007200000000,
  0xf000e000d000c000b000a0009000800470065000500040034005200000000,
  0xf000e000d000c000b000a0009000800780096000500040034005200000000,
  0xf000e000d000c000b000a0009000800070006005200340036007200000000,
  0xf000e000d000c000b000a0009000800270063000500040034005200000000,
  0xf000e000d000c000b000a0009000800070006056203740003000200000000,
  0xf000e000d000c000b000a0009000802740563000500040003000200000000]

/-- packed form of `oBL5` -/
private noncomputable def oBT5 : ℕ := jn 256 oBL5

/-- support cutoffs (lengths of initial generator segments) for the representatives -/
private def lnL5 : Blocks := [
  0x3030303040303030302]

/-- packed form of `lnL5` -/
private noncomputable def lnT5 : ℕ := jn 320 lnL5

/-- labels of the classes of the representatives -/
private def kcL5 : Blocks := [
  0xcc000500a60004000c200a0066200901a0000d0020000b00a1800c00cc000900a0000a00460008]

/-- packed form of `kcL5` -/
private noncomputable def kcT5 : ℕ := jn 320 kcL5

/-- radii of the orbits -/
private def rdL5 : Blocks := [
  0x2020202020202020201]

/-- packed form of `rdL5` -/
private noncomputable def rdT5 : ℕ := jn 320 rdL5

/-- labels of the cells -/
private def ceL5 : Blocks := [
  0x1800020602007180001c6000063840014e100043820014e080043800014e00004100000c0000021800004000000,
  0x3808028e020097810035e0000d3800030e0000b3808028e020093840028e100093820028e080093800028e00009,
  0x3000040e0000f38000384d80087850035e1000d3840030e1000b3808028e020097830035e0800d3820030e0800b,
  0x7800059e000153800050e000133800048e000113040040e1000f38400385980083020040e0800f3820038538008,
  0x3840050e100133840048e100117830059e0c0157820059e080153820050e080133820048e080117810059e04015,
  0x3840060e1001739a0010e080193820060e080173980010e000193800060e000177850059e140157840059e10015,
  0x3820074e0801c382006ce0801a781007de0401e780007de0001e3800074e0001c380006ce0001a39c0010e10019,
  0x38000802c0004785007de1401e784007de1001e3840074e1001c384006ce1001a783007de0c01e782007de0801e,
  0x78100a5e0402878000a5e000281b60024e000273800098e000257810091e040237800091e000233800088e00021,
  0x3820088e080213820080320004f8100b9e0402d78100b1e0402b78100abe0002e78000b5e0002c78000ade0002a,
  0x78200ade0802a78300a5e0c02878200a5e080281ce0024e080273820098e080257830091e0c0237820091e08023,
  0x7840091e100233840088e100213840080380004f8300b9e0c02d78300b1e0c02b78300abe0802e78200b5e0802c,
  0x78400b5e1002c78400ade1002a78500a5e1402878400a5e100281e60024e100273840098e100257850091e14023,
  0x3000240c0008f3800238e0008d3800230e0008b19e0004000000f8500b9e1402d78500b1e1402b78500abe1002e,
  0x3800260e000973800258e020953800254e00094701024de040927810244e88004700024de000927800244e80004,
  0x7808271e0209b7808269e020997810271e0409b7810269e040997800271e0009b7800269e0009938001b4e02098,
  0x7810281e0409f7810279e0409d7808271e0209b7808269e02099f80028be000a17800281e0009f7800279e0009d,
  0x7800221e020a878002a1e000a7380021ce000863808298e020a53800298e000a53800290e000a3f81028be040a1,
  0x78002bde0005f38002b8e000ad38002b0e0207538002ace000aa38002a4e020657810221e020a878102a1e040a7,
  0x78002e5e000b878002dde000b678002d5e000b478002cde000b278102c5e040b078102bde0405f78002c5e000b0,
  0x38001d4e00065f8102efe040ba78102e5e040b878102dde040b678102d5e040b478102cde040b2f8002efe000ba,
  0x78082d5e020b378082d1e020b278082d5e020b378082d1e020b238082b8e020ab38082b4e020aa38082b0e020a9,
  0x7810305e040c07b6008de000c27800305e000c01300014e0003138002fce020bd38080c4e000be38002f4e000bc,
  0x7810311e040c3f80032fe000ca7800325e000c8780031de000c67800315e020c47800311e000c37b7008de040c2,
  0x78082dde020b678082c5e020b078082bde0205ff81032fe040ca7810325e040c8781031de040c67810315e020c4,
  0xf800347e000d0780033de000ce7800335e000cc7b6808de020c17808309e020c0f8082efe020ba78082e5e020b8,
  0xf808357e020d4f80832fe020caf800357e000d478001c9e020d3780034de000d27808325e020c77808321e020c6,
  0x7808309e020c0f8082efe020ba78082e5e020b878082dde020b678082c5e020b078082bde0205ff80035fe000d6,
  0x781034de040d27808325e020c77808321e020c6f810347e040d0781033de040ce7810335e040cc7b6808de020c1,
  0x38000c0e0002f18080800d8004f81035fe040d6f808357e020d4f80832fe020caf810357e040d478101c9e020d3,
  0x78000d160202338000cce0003233000c4e6000538400c0e1002f180808019800438200c0e0802f1808080138004,
  0x38400cce1003236000c4e7000578300d160202378200d160202338200cce0803234800c4e6800578100d1602023,
  0x38400d8e1003504e0028e0803738200d8e080350360028e0003738000d8e0003578500d160202378400d1602023,
  0x4e0020e08039202003cc0803866600a1e0403a64e00a1e0003a0360020e00039200003cc000380660028e10037,
  0x38000f0e0003b64f00a1e1403a63700a1e1003a0660020e10039204003cc1003866700a1e0c03a63600a1e0803a,
  0x7810115e040447800115e00044380010c0c200a3800108e000417810101e0403f7800101e0003f38000f8e0003d,
  0x38200f8e0803d38200f0e0803bf810129e040497810121e04047781011be0004a7800125e00048780011de00046,
  0x782011de080467830115e0c0447820115e08044382010c0c200a3820108e080417830101e0c03f7820101e0803f,
  0x7840101e1003f38400f8e1003d38400f0e1003bf830129e0c0497830121e0c047783011be0804a7820125e08048,
  0x7840125e10048784011de100467850115e140447840115e10044384010c0c200a3840108e100417850101e1403f,
  0x38003748c20dc380036ce000da3800364e000d83800200e00081f850129e140497850121e14047785011be1004a,
  0x3800390e000e33800388e020e13800214e000847810381e040df78103798c20477800381e000df78003798c2047,
  0x78003b5e000ec78003ade0008978103a9e040e978103a1e040e778003a9e000e978003a1e000e73800398e020e5,
  0x78103c5e040f078103bde040ee78103b5e040ec78103ade04089f8003cfe000f278003c5e000f078003bde000ee,
  0x1a0008de000fa78003e5e000f819e005c67801838003dce0203238003d8e000f538003d0e02033f8103cfe040f2,
  0x7800409e0010111e000c0780023800400e000ff38003f8e000fd30003f0c000fb1a2008de040fa78103e5e040f8,
  0x7800429e001097800420ee00343a00015e001077800419c001057810411e041037810409e041017800411e00103,
  0x3800438e0010df810433e0410b7810429e041097810420ee80343a20015e041077810419c04105f800433e0010b,
  0x7810459e041157810451e041137800459e001157800451e0011311e81d8e001123808444e021101808190e0010f,
  0x7810475e0411c78001cde0011e7800475e0011c380046ce0011a38001ece0007a38001b8e001193800460e00117,
  0x7810481e0411ff80049fe001267800179e001257800491e001237800489e001217800481e0011f78101cde0411e,
  0x78004b5e0012c78004ad01a12a78004a5e00128f81049fe041267810179e041257810491e041237810489e04121,
  0x78d84e960e13978004e0e3213778004d9e0013578004d18c20487b084cd2da132f8004c7e0013078004bde0012e,
  0xf800523e00147f80051be00145f800513e001437800509e001417800501e0013f78004f9e0013d78004f1e0013b,
  0x7b084cd2da132f8104c7e0413078104bde0412e78104b5e0412c78104ad01a12a78104a5e04128f80052be00149,
  0x7810501e0413f78104f9e0413d78104f1e0413b78d84e960e13978104e0e3213778104d9e0413578104d18c2048,
  0x3b002386000013b00234000000f81052be04149f810523e04147f81051be04145f810513e041437810509e04141,
  0x3808064e600047810f5de043d63600334d800cc7800f5de003d63480334d200cc1800f54e003d41800f4ce003d2,
  0x7808f79e023dd7808f716100247808f79e023dd7808f716080243800f6ce023da3800f68e003d93800f60e00019,
  0x7810f79e043dd7810f71664024f800f86d800d05800f81e003df7b00248e080047800f79e003dd7800f71660024,
  0x38001f466000b3808f90e0207c3800f90e0007c3800f8ce003e2f810f86d200d05810f81e043df7b10248e10004,
  0x3800face023ea3800fa4e002c13800fa0e003e778101fde023e67810f99e043e578001fde023e67800f99e003e5,
  0x4300055e003f17800fc1e003ef7808fb9e043217808fb5e023ec7808fb9e003217808fb5e023ec3808208e6200a,
  0x7810fd10c401f7810fcde043f24310055e043f17810fc1e043eff800fdbe003f57800fd10c001f7800fcde003f2,
  0x4308055e023f07808fc5e023ef3800208e023e93980028e022c13808face023e83800fa8e023e7f810fdbe043f5,
  0x7800ff1e023fb3800228e023fa0300020e023f83800fe8e003f93800fe0e003f74308055e023f07808fc5e023ef,
  0x780100de0040278004a9e004017480225e024007801001e003ff7808ff9e023fd7810ff1e023fb7808ff9e023fd,
  0x7800fb5e003ecf809017e02404781100de0440278104a9e044017600225e024007811001e043fff809017e02404,
  0x780101de004067800ff9e023fc7800ff5e003fbf808fdbe023f57808fd10c201f7808fcde023f27800fb9e02321,
  0xf809043e0240f7801039e0240d7801035e0040c780900de0212a7809009e02401f80102fe0040a7801025e00408,
  0x7808fd10c201f7808fcde023f27810fb9e023217810fb5e043ecf80104be00411f801043e0040ff801017e00404,
  0x7809009e02401f81102fe0440a7811025e04408781101de044067810ff9e023fc7810ff5e043fbf808fdbe023f5,
  0xf81104be04411f811043e0440ff811017e04404f809043e0240f7811039e0240d7811035e0440c780900de0212a,
  0x380013047800801200508480421808024e1004b00c00508300421808024e0804b00600508180421808024e0004b,
  0x7830141e0c04f7820141e0804f3020138e0804d38201304900087810141e0404f7800141e0004f3000138e0004d,
  0x1988024e0804b00600508180421988024e0004b7850141e1404f7840141e1004f3040138e1004d38401304a8008,
  0x2c200b4b100452bc00b4af804519e8024e1a02618680dc61a03501200508480421988024e1004b00c0050830042,
  0x2ec00b4bb804519e8024e1a02618680dc61a0352da00b4b700452d400b4b5804519e8024e1a02618680dc61a035,
  0x1868024e7a02619e80dc67a0357810141e0404f7800141e0004f3000138e0004d38001304780082f200b4bd0045,
  0xf81014de040527810145e1a02938880ebe000537800149e0005178680a4e2203a2c200b4b100452bc00b4af8045,
  0x2d400b4b580451868024e7a02619e80dc67a0357830141e0c04f7820141e0804f3020138e0804d3820130490008,
  0x38401304a8008f83014de0c0527830145e1a02938880ebe000537800149e0005178680a4e2203a2da00b4b70045,
  0x2f200b4bd00452ec00b4bb80451868024e7a02619e80dc67a0357850141e1404f7840141e1004f3040138e1004d,
  0x11e81a407a068380052c660087f83014de0c0527830145e1a02938880ebe040537810149e0405178680a4e2203a,
  0x19e001c6780067810545e0415002481ade0414f7800545e0015002481ade0014f3800538e0014d3800530660085,
  0x7810565e04158781055de041567800565e00158780055de0015610680e0c001553800550e0015318680e4e00152,
  0x7010571e0415b7810568e82009e0c858be001617800581e0015f7800579e0015d7000571e0015b7800568e82009,
  0x3800538e0014d380053066008510681a401a068380052c660087e0c858be041617810581e0415f7810579e0415d,
  0x39885a0e001673800598e001653988590e001637810545e0415000c81ade0414f7800545e0015000c81ade0014f,
  0x59e81a9e0016f78005b9e0016d78105b1e0416b18285a9e0416978005b1e0016b18285a9e00169300819467a064,
  0x78105c9e0417178105c0b2204f59e81a9e0416f78105b9e0416df8005d3e0017378005c9e0017178005c0b2204f,
  0x7800565e00158780055de0015611e80e0c001553800550e0015319e80e4e0015219e001c678006f8105d3e04173,
  0x19a85a9e00169318819461a06438085a0e001673800598e001653808590e001637810565e04158781055de04156,
  0x19e80e9e0017b78005e9e0017978005e1e0017778005d9e0017578105b1e0416b19a85a9e0416978005b1e0016b,
  0x7800568e22009f8105f7e0417c19e80e9e0417b78105e9e0417978105e1e0417778105d9e04175f8005f7e0017c,
  0x78005c0b3a04f58681a9e0016f78005b9e0016de24858be001617800581e0015f7800579e0015d7000571e0015b,
  0xf8005f7e0017c18680e9e0017b78005e9e0017978005e1e0017778005d9e00175f8005d3e0017378005c9e00171,
  0x7810581e0415f7810579e0415d7010571e0415b7810568e22009f80060fe00182f800607e00180f8005ffe0017e,
  0x78105d9e04175f8105d3e0417378105c9e0417178105c0b3a04f58681a9e0416f78105b9e0416de24858be04161,
  0xf80060fe00182f800607e00180f8005ffe0017ef8105f7e0417c18680e9e0417b78105e9e0417978105e1e04177,
  0x74a89e5e042b07801065e0041874a89e5e002b0380105cec24163801054e0041439889cc6da009380104c67a066,
  0x7801079e0041d59881a9e001d03801070e0041b38001a0e0041a398819cc6214c00600202020847811065e04418,
  0xf801093e00222780108de0042278010840fa06b7801081e0041f74a85c1e000587811079e0441d59881a9e041d0,
  0x38089cc6c2009380104c61a066f811093e04222781108de0442278110840fa06b7811081e0441f74a85c1e04058,
  0x38010986004257811065e0441875089e5e042b07801065e0041875089e5e002b0380105ceda4163801054e00414,
  0x5a68505e0442b78110a9e044295a68505e0042b78010a9e00429180002067a00f186801ce0018638090a0600427,
  0x1a080a1e041b678110b5e0442cf8010cfe0043278010c5eda43078010bde0042e1a080a1e001b678010b5e0042c,
  0x3801070e0041b38001a0e0041a380819cc0214c0060020262084f8110cfe0443278110c5eda43078110bde0442e,
  0x19e801ce0018639890a060042738010986004257811079e0441d58081a9e041d07801079e0041d58081a9e001d0,
  0x3a08029e0018a78010d560043458e8505e0442b78110a9e0442958e8505e0042b78010a9e00429180002061a00f,
  0x78110e1e044374e800b1e044363a08029e0418a78110d5604434f8010ebc3243978010e1e004374d000b1e00436,
  0x78010b5e0042cf801093e00222780108de0042278010840f206b7801081e0041f75085c1e00058f8110ebc32439,
  0x4d000b1e004363888029e0018a78010d5600434f8010cfe0043278010c5ec243078010bde0042e18880a1e001b6,
  0x7811081e0441f75085c1e04058f8010ffe0043ef8010f7e0043cf8006ebe0043bf8010ebc9243978010e1e00437,
  0x78110c5ec243078110bde0442e18880a1e041b678110b5e0442cf811093e04222781108de0442278110840f206b,
  0xf8006ebe0043bf8110ebc9243978110e1e044374e800b1e044363888029e0418a78110d5604434f8110cfe04432,
  0x7801810238101200180c000602298180401800228018040780023801800000000f8010ffe0043ef8010f7e0043c,
  0x30001b4c001193008464e783e33800030e0007038081c0e006067811815e6460478118102501017801815e60604,
  0x780181ce8000b7808761e024c008e81cde0259a7810761e044c009401cde0459a7800761e004c008e01cde0059a,
  0xf81182fe0460a7011825e04608781181ce8800b7808761e024c008e81cde0259af80182fe0060a7001825e00608,
  0x78118102501017801815e606047801810238101200180c000602298180401800228018040780023801800000000,
  0x7980761e604c00a601cde6059a31801b4c601193980030e600703008464e183e338081c0e606067811815e64604,
  0xf98182fe6060a7181825e60608798181ce2000b780876023a0737809301e0259a7990761e644c00ac01cde6459a,
  0x3800030e0007039881c0e00606f99182fe6460a7191825e64608799181ce2800b780876023a0737809301e0259a,
  0x39881c0e606067810761e044c009401cde0459a7800761e004c008e01cde0059a30001b4c001193188464e783e3,
  0x7990761e644c00ac01cde6459a7980761e604c00a601cde6059a31801b4c601193980030e600703188464e183e3,
  0x7e201c8f8811e3ca84786283e5f80092fe004cc7d001c8f4011e3ca84786803e57ca01c8f2811e3ca84786203e5,
  0x7001825e00608780181ce8000b7988761e624c00a681cde6259af81092fe044cc7e801c8fa011e3ca84786883e5,
  0x3d084786203e5f98182fe6060a7181825e60608798181ce2000b798876029a0737989301e6259af80182fe0060a,
  0xf801837e0060cf80892fe024ccf80892fe024ccf80092fe004cc7d001c8f4011e3d084786803e57ca01c8f2811e,
  0x798876029a0737989301e6259af81182fe0460a7011825e04608781181ce8800b7988761e624c00a681cde6259a,
  0x7e801c8fa011e3d084786883e57e201c8f8811e3d084786283e5f99182fe6460a7191825e64608799181ce2800b,
  0x3820150290008300015400004d3800150278008f801837e0060cf80892fe024ccf80892fe024ccf81092fe044cc,
  0x781016407c05878001640780582060104018013380015ce00056304015401004d38401502a8008302015400804d,
  0x78401640a80582120104048013384015ce100567830164094058782016409005820c0104030013382015ce08056,
  0x368028e02036180809c6020250368028e02036180809c6020250368028e02036180809c60202578501640ac058,
  0x33c00b0cf8044182015860805710c004cc3004136c00b0db804435400b0d580441800158600057106004cc18041,
  0x23680948da02703680d8e0200a35a00b0d7004434200b0d100441840158610057112004cc4804137200b0dd0044,
  0x52401606080596660144adc05164e0144ad805119e0020600054200013440005563680a160202863680a1602028,
  0x63680a160202823680948da02703680d8e0200af810168b100442c200b14a80581840167e0005a2be0110af002c,
  0x2d60110b5002c51e01606000596670144b3c0516360144b380511a40020608054202013440805563680a1602028,
  0x63680a160202863680a160202823680948da02703680d8e0200a1810168b700442da00b14ac0581850167e0805a,
  0x183016460805a2ee0110bb002c51f016060405964f0144b9c0516370144b980511aa00206100542040134410055,
  0x78006248e200a3000620c0018739e061880200f3800614e00184036801c6780081800168bd00442f200b1494058,
  0x1980210e001900068534e0018f1980218e0018e3800634e0018c701062ce7c18a78106248e200a700062ce7818a,
  0x7800669e001997800661e001977800659e001957810651e041937810649e041917800651e001937800649e00191,
  0x80e867be0419d7810671e0419b7810669e041997810661e041977810659e0419580e867be0019d7800671e0019b,
  0x7810699e041a579881e5e001a77800699e001a539881d801a0753800690e001a33800688e001a13800680e0019f,
  0x78006a4f2217178006a060a0583800630e0018d3800638660086380063cec214d380064066008479881e5e041a7,
  0xf8006bfe001ae78006b5e001ac78006ade001aa3800654e00196380065ce0019878106a4f2217178106a060a058,
  0x380068ce001a43b081d407a076f8106bfe041ae78106b5e041ac78106ade041aa3810654e04196381065ce04198,
  0x300061cc0018878106cde041b278106c5e041b078006cde001b278006c5e001b0380067ce001a03800684e001a2,
  0x1d080a1e881b678106d5e041b41d080a1e801b678006d5e001b419e00206020073800610e001851b6803ce78186,
  0x3810664e0419a381066ce0419cf8006e3e001b738006a8e001ab38006b0e001ad3800664e0019a380066ce0019c,
  0x38006c0e001b138006c8e001b33800694e001a6380069d07a079f8106e3e041b738106a8e041ab38106b0e041ad,
  0x380064ce00194fa206e96801ba38006d0e001b55a006d9b3a0283828028e0018979e0628c0018b38106e7e001b9,
  0x38106dce041b838106b8e041af3810677af219e38106efe001bb4388160e001a84d685c4e001a93800644e00192,
  0x3828028e0418979f0628c0418b38006e7e041b938106c0e041b138106c8e041b33810694e041a6381069d07a079,
  0x4388160e041a84d685c4e041a93810644e04192381064ce04194fa006e96881ba38106d0e041b55a206d9b3a028,
  0x1809068e004403b08640e000741868214e0008338006dce001b838006b8e001af3800677af219e38006efe041bb,
  0x3801110e6207801e910ce620777811108e0a41f74886a00d004f7801108e0a41f74886a00c804f3801104e00069,
  0x7800abde00328781112de0444a7811125e6206b780112de0044a7801125e6206b3801120e0044701e9118e00445,
  0x781073de0444e7811135e0444c7810abde04328f801147e002217801141e0044f780073de0044e7801135e0044c,
  0x34805e8d2017903680400da00e180114ce004523b005506000073b0054c600006f811147e042217811141e0444f,
  0x1e81dce6244301e81e0e004443801114e62446380111ce0044803880a5e0445436005e8d8017903880a5e00454,
  0x7801165e004583800ca0e002af3801130e0044d781115d8824307811159e04455780115d8824307801159e00455,
  0xf811177e0445c781116de0445a7811165e044583810ca0e042af3811130e0444df801177e0045c780116de0045a,
  0x781117d60445e2388024ec015b780117d60045e1800018ec0153180001cec015438011486004533808038c02010,
  0x7801189e0046155000b5e00460380020c8c208538001d001a19038011008da41a38001a4e004412388024ec415b,
  0xf80119243a4633801160e004593801168e0045b3801138e001cf380113ce004507811189e0446156800b5e04460,
  0x3c805e4f2017a380115160a029f81119243a4633811160e044593811168e0445b3811138e041cf381113ce04450,
  0x380118174002d3801184e00462232013c15a1a8638907ce004423c80602d801801801178e0045f7b0056ce0a009,
  0x3810884e04451381119be004663801154e0045639a90c0e0045741e81ace004493801128e0044b3811197e00465,
  0x3e00602d201801811178e0445f7b1056ce0a0093e005e4f8017a381115160a029fbc918ce044643811170e0445d,
  0x41e81ace044493811128e0444b3801197e0446538111817a002d3811184e04462234013c15a1a8638907ce04442,
  0x3801838e0006cfbc918ce004643801170e0045d3800884e00451380119be044663811154e0445639a90c0e04457,
  0x7810759e043bf76e01c9e043787800759e003bf75601c9e00378300045cc000982368f9001a06e38001bce00071,
  0x781184468800c700184de00612780184468000c106000ce6060f2981840a006101860004678001380183c478003,
  0x7811855e04614f801863e0061778012fde001d77801665e003793981851e006167801855e00614701184de04612,
  0x39801bce600712368f9001a06e3981838e6006cf811863e0461778112fde041d77811665e043793991851e04616,
  0x2801840a60610398183c4180037990759db00727990efde643787980759d500727980efde60378318045cc60098,
  0x3801859e60614719184de64612799184462800c718184de60612798184462000c11e000ce0060f19e0004618001,
  0x7991665e643793811850e046153811859e64614f981863e6061779812fde601d77981665e603793801850e00615,
  0x74a034cd2811c39801b0e6060e3b081b86023e439801c4e6006f3180260c60117f991863e6461779912fde641d7,
  0x38001b0e0060e38001c4e0006f3b081b86023e43000260c001177c881cd60a3e6762034cd8811c7c881cd60a3e6,
  0x398075ce604bf3800de4e00599380075ce004bf7c881cd60a3e6768034cda011c7c881cd60a3e6750034cd4011c,
  0xf81092be044cb3990de4e64599399075ce644bf3810de4e04599381075ce044bff80092be004cb3980de4e60599,
  0x3800de1f580723800efce001d63810927e002493ca0471f280d30388f9835a0733980de0e603bf7d401c8e601d6,
  0x3880030e606113981848c606133a00030e006113801848c006133990927e602493d00471f400d30388f9835a073,
  0x388f9835a0733990de0e643bf7ec01c8e641d6381132ce0424a399185ce64618381185ce046183811867e00619,
  0x3980927e642493e80471fa00d30388f9835a0733810de1fb80723810efce041d63800927e042493e20471f880d3,
  0x398185ce60618380185ce006183801867e0461938a0030e646113991848c646133a20030e046113811848c04613,
  0x7001ad00186087801acc0e000b1001ac80d86b100618080000021801ac4e006b01b60008000000380132ce0024a,
  0x7808ddde0259b23601f4018118006846001809738001f8e026b63801ad8e006b57011ad001c6087811acc0e800b,
  0x7801ae40d86b87801ae1e006b77800ef9e001d57800ddde0059b7808ef9e021d57808ddde0259b7808ef9e021d5,
  0x3b0025c0d86b5f811aefe046ba7811ae40dc6b87811ae1e046b77810ef9e041d57810ddde0459bf801aefe006ba,
  0x78401fdd2211d7600474d800d278201fdd2211d7480474d200d218001f40d807e3b084600d86b63b004600da6b6,
  0x6e04748e807f4560349f2211d05604748e007f3801ad4e006b60369ad8e0007e006025cec211800604608d807d,
  0x3810754e043bec360923e002480360ef80d837703607540d859b380166ce003773800754e003be46e0349f2211d,
  0x3809ad8ec01180361ad801a11803601f860007dc370923e042480370ef80dc37703707540dc59b381166ce04377,
  0x80186020361ac44006b2380966ce021d53808ddce023be380966ce021d53808ddce023be0361ad4ec0097,
  0x4361ae0e006b9184002cec46084371acd0dc6b4182002cec06084361acd0d86b400000006d80023801ac06006b1,
  0x4370ddd0dc3be3811adce046b84371ae0e046b9c361aeb0d86bb436166d0d81d54360ddd0d83be3801adce006b8,
  0xc368923e022480368ef80da37703687540da59b3c80349f2011d056847560807fc371aeb0dc6bb437166d0dc1d5,
  0x436966d0da37743687550da3be38c1832a4860c0361ad00d86b37b01820e0800b238002ce006b34061820c006b4,
  0x56847561007f0371aec0dc6ba38109200dc2483811ae8e046bb38189200de24803801fc35811d0d684753580d2,
  0x7b11820e1000b23a002ce046b34071820c046b4c368923e022480368ef80da37703687540da59b3e00349f8011d,
  0x38189200de24803a01fc3b811d0d684753b80d2436966d0da37743687550da3be3921832a3060c0371ad00dc6b3,
  0x701017580405c781016c5b0008700017580005c780016c5500080361aec0d86ba38009200d82483801ae8e006bb,
  0x785016c568008704017581005c784016c508008703017580c05c783016c5c8008702017580805c782016c4f0008,
  0x2080140018059380813d092058407005981c046487017d21c05e4060059818046486017d21805e705017581405c,
  0x48d017d23405e40c005983004648c017d23005ef810187e0406020a014001c059380813d092058f800187e00060,
  0xf830187e0c0602100140034059380813d092058f820187e0806020e0140030059380813d09205840d0059834046,
  0xf840187e100602140140048059380813d092058413005984c046493017d24c05e4120059848046492017d24805e,
  0x7990034e02063781018de040627980034e02063780018de00062f850187e14060216014004c059380813d092058,
  0x785018de1406279c0034e02063784018de1006279b0034e02063783018de0c06279a0034e02063782018de08062,
  0x38080ace0202a3828100e0a03f4120059848046492017d24805e40c005983004648c017d23005e79d0034e02063,
  0x493017d24c05e4060059818046486017d21805eaf200b9bd404a38080ace0202a3828100e0a03fada00b9b7404a,
  0xaec00b9bbc04a38080ace0202a3828100e0a03fac200b9b1404a38080ace0202a3828100e0a03f413005984c046,
  0xabc00b9afc04a38080ace0202a3828100e0a03f40d005983404648d017d23405e407005981c046487017d21c05e,
  0x3bc80acef202a3be8100efa03f3bc80acef202a3be8100efa03fad400b9b5c04a38080ace0202a3828100e0a03f,
  0x3bc813d142058bbc80b9efe04a3bc80b4ef202c3be8114efa044bbc80b9efe04a3bc80b4ef202c3be8114efa044,
  0x3828114e0a0446db014cb6805a38080b4e0202c3828114e0a04421401400480593bc813d14205820e0140030059,
  0x7980034ef2063780018de00062f840187e10060700017580005c780016c5500086f3014cbc805a38080b4e0202c,
  0x781018de04062f820187e08060701017580405c781016c5b00086bd014caf005ab8080b9e0e04aabc00b9afc04a,
  0x3be8100efa03f3bc80acef202a3be8100efa03f6c3014cb0805ab8080b9e0e04aac200b9b1404a7990034ef2063,
  0xbbc80b9efe04a3bc80b4ef202c3be8114efa044bbc80b9efe04a3bc80b4ef202c3be8114efa0443bc80acef202a,
  0x6c3014cb0805a38080b4e0202c3828114e0a044216014004c0593bc813d14205820801400180593bc813d142058,
  0x782018de08062f850187e14060702017580805c782016c4f00086ed014cbb005a38080b4e0202c3828114e0a044,
  0xf800187e00060703017580c05c783016c5c80086d5014cb5005ab8080b9e0e04aad400b9b5c04a79a0034ef2063,
  0x3bc80acef202a3be8100efa03f6db014cb6805ab8080b9e0e04aada00b9b7404a79b0034ef2063783018de0c062,
  0x3bc80b4ef202c3be8114efa044bbc80b9efe04a3bc80b4ef202c3be8114efa0443bc80acef202a3be8100efa03f,
  0x38080b4e0202c3828114e0a04421001400340593bc813d14205820a014001c0593bc813d142058bbc80b9efe04a,
  0xf830187e0c060704017581005c784016c5080086d5014cb5005a38080b4e0202c3828114e0a0446bd014caf005a,
  0x705017581405c785016c5680086ed014cbb005ab8080b9e0e04aaec00b9bbc04a79c0034ef2063784018de10062,
  0x3a00028e800096f3014cbc805ab8080b9e0e04aaf200b9bd404a79d0034ef2063785018de14062f810187e04060,
  0x7010705c041c078106fde041be78106f5e041bc3a20028e880097000705c001c078006fde001be78006f5e001bc,
  0x3a20030e8800bf00072be001c9f800721e8400d700071dc001c67800715e001c4780070de001c23a00030e8000b,
  0x7800739e001cd7800731e001cbf01072be041c9f810721e8c00d701071dc041c67810715e041c4781070de041c2,
  0x7800749e001d13088544c221973bc8741ef21cf7810739e041cd7810731e041cb3088544c221973bc8741ef21cf,
  0x7810751e041d37810749e041d1f800773e001dbf80076be001d93088760c221d7300075803a1d57800751e001d3,
  0x7800781660089780077de001de7800775660088f810773e041dbf81076be041d93088760c221d7301075803a1d5,
  0x3828118c221ec00e87ac03a1ea382811de001e978007a1e001e7f80079be001e5f800793e001e37800789e001e1,
  0x781077566408861587e18561f7f8007dbe001f5b0887d203a1f3f8007cbe001f1f8007c3e001eff8007bbe001ed,
  0x382811de041e978107a1e041e7f81079be041e5f810793e041e37810789e041e17810781664089781077de041de,
  0xf8107dbe041f5b0887d203a1f3f8107cbe041f1f8107c3e041eff8107bbe041ed3828118c221ec00e87ac03a1ea,
  0x78107f1e041fb78107e9e041f9598017d66005e78007f9e001fd78007f1e001fb78007e9e001f961587e18561f7,
  0xf80081be00205398813d0320587800811e002037800809e002017800801e001ff599017d66405e78107f9e041fd,
  0xd9f0183e04207f81081be04205398813d0320587810811e042037810809e042017810801e041ffd9e0183e00207,
  0x7810781664089781077de041de78107756640887800789e001e17800781660089780077de001de7800775660088,
  0xf800843e0020ff80083b2180607800835e0020c780082c12a0797800829e002097800820ef206a7810789e041e1,
  0x7800731e001cbf810843e0420ff81083b21c0607810835e0420c781082c12a0797810829e042097810820ef206a,
  0x7800851e002137800849e00211f81079be041e5f810793e041e33308544cc21973808741e021cf7800739e001cd,
  0x5848889616221f800883e0021ff80087be0021df800873e0021bf80086be002197800861e002177800859e00215,
  0xf80079be001e5f800793e001e33308544cc21973808741e021cf7810739e041cd7810731e041cb7e085d1f861af,
  0xf81087be0421df810873e0421bf81086be042197810861e042177810859e042157810851e042137810849e04211,
  0x7800861e002177800859e002157800851e002137800849e002117e085d1f861af5848889616221f810883e0421f,
  0x78008a1e002277800899e002257800891e002237810861e042177810859e042157810851e042137810849e04211,
  0x78108a9e0422978108a1e042277810899e042257810891e04223f8008bbe0022df8008b3e0022b78008a9e00229,
  0x78107a1e041e73be8118cc21ec03687ac0da1ea3be811de001e978007a1e001e7f8108bbe0422df8108b3e0422b,
  0x3be8121e0023478008cde002323be8125e0023178008c1e0022f3be8118cc21ec03687ac0da1ea3be811de041e9,
  0x58488d96122353be8121e0423478108cde042323be8125e0423178108c1e0422f3be8129e4a23758488d9612235,
  0xf8107c3e041eff8107bbe041ed7000705c001c078006fde001be78006f5e001bc3a00028e800093be8129e4a237,
  0x5d888e5762238f810873e0421bf81086be04219598017d66005e78007f9e001fd78007f1e001fb78007e9e001f9,
  0x7010705c041c078106fde041be78106f5e041bc3a20028e880097c688fdf1a23e4f688f570223c45e88efe0023a,
  0xf80086be00219599017d66405e78107f9e041fd78107f1e041fb78107e9e041f9f8007c3e001eff8007bbe001ed,
  0x7800829e002097800820e0206a7c688fdf1a23e4f688f570223c45e88efe0423a5d888e5762238f800873e0021b,
  0x78008cde002323828125e0023178008c1e0022ff810883e0421ff81087be0421d7800835e0020c780082c07a079,
  0xf80091fe00246f800917e00244f80090fe00242f800907e0024042a88efe0423a59c88e56722383828121e00234,
  0x7800891e00223b3087d20da1f3f8107cbe041f13308760cc21d730007580da1d57800751e001d37800749e001d1,
  0xf81090fe04242f810907e0424079288fde4a23e4e688f561223c78008a9e0022978008a1e002277800899e00225,
  0xf8107dbe041f5700071dc001c67800715e001c4780070de001c23a00030e8000b792892de4e24a7ad0925616248,
  0x7f085d1fc61af5c088897062213d4813d0e20587800811e002037800809e002017800801e001ff64287e190a1f7,
  0xf80076be001d9f00072be001c9f800721e8400d7c6892df1e24a7a70925706248f81091fe04246f810917e04244,
  0xf8008bbe0022df8008b3e0022bf800843e0020ff80083b218060d9e0183e00207f80081be00205f800773e001db,
  0xf80087be0021d7810835e0420c781082c07a0797810829e042097810820e0206a3828129f1a2375c088d9702235,
  0x42a88efe0023a59c88e56722383828121e0423478108cde042323828125e0423178108c1e0422ff800883e0021f,
  0x30107580da1d57810751e041d37810749e041d1f81091fe04246f810917e04244f81090fe04242f810907e04240,
  0x78108a9e0422978108a1e042277810899e042257810891e04223b3087d20da1f3f8007cbe001f13308760cc21d7,
  0x3a20030e8800b792892de4e24a7a70925616248f80090fe00242f800907e0024079288fde4a23e4e688f561223c,
  0x7810809e042017810801e041ff64287e190a1f7f8007dbe001f5701071dc041c67810715e041c4781070de041c2,
  0x7ad0925706248f80091fe00246f800917e002447f085d1fc61af5c088897062213d4813d0e20587810811e04203,
  0xd9f0183e04207f81081be04205f810773e041dbf81076be041d9f01072be041c9f810721e8c00d7c6892df1e24a,
  0x49e02212780893828129f1a2375c088d9702235f8108bbe0422df8108b3e0422bf810843e0420ff81083b21c060,
  0x78111ade0446a78111a5e04468781119ccc21e049f022127c08978011ade0046a78011a5e00468780119ccc21e0,
  0x3be81a8142079f8011cfe00472760883b0c006078011c5e0047078011bde0046e78011b5e0046c3be81a8142079,
  0x78011d501801678011d1818046f8111cfe04472760883b0c406078111c5e0447078111bde0446e78111b5e0446c,
  0x78011e801805978111e5e0447878111dde0447678111d501c01678111d181c04678011e5e0047878011dde00476,
  0x78111ec82805078111e801c059f80120be00481f801203e0006178011fde0047e78011f5e0047c78011ec820050,
  0x780121de004867801215e003147801211e00483f81120be04481f811203e0406178111fde0447e78111f5e0447c,
  0x7801234e0241d78001ade024507801230cc215078001e4cc2198f80122fe0048af800cb7e002b17801225e00488,
  0x7811211e04483f801253e00493f80124be004917849091e1645176085cdd861aef801243e0048ff80123acc21e5,
  0x7811230cc215078101e4cc2198f81122fe0448af810cb7e042b17811225e04488781121de044867811215e04314,
  0xf81124be044917849091e1645176085cdd861aef811243e0448ff81123acc21e57811234e0241d78101ade02450,
  0x7811260cc24977811258cc24953be8054efa01678012680da4997801260cc24977801258cc2495f811253e04493,
  0x6929289a4a4a13be8078efa01f7801281e0049f7801279e0049d7801271e0049b3be8054efa01678112680da499,
  0x5c180b9e124a36929289a4a4a13be8078efa01f7811281e0449f7811279e0449d7811271e0449b5c180b9e124a3,
  0x781121de044867811215e043147811211e044837801225e00488780121de004867801215e003147801211e00483,
  0xf8012abe004a9f8012a3e004a77800adc0923217800ad9e003227801299c821377801295e004a47811225e04488,
  0x78011d1818046f8112abe044a9f8112a3e044a77810adc0923217810ad9e043227811299c821377811295e044a4,
  0x78012b96004ad78012b16004abf81122fe0448af810cb7e042b178011e5e0047878011dde0047678011d5018016,
  0x7d892dbe004b57c088f51da23c6c692d1b1a4b3f8012cbe004b1f8012c3e004af3820029ec01bf3820025ec01be,
  0xf80122fe0048af800cb7e002b178111e5e0447878111dde0447678111d501c01678111d181c0467d892e157a4b7,
  0x6c692d1b1a4b3f8112cbe044b1f8112c3e044af3840029ec41bf3840025ec41be78112b96044ad78112b16044ab,
  0x3820029ec01bf3820025ec01be78012b96004ad78012b16004ab7d892e157a4b77d892dbe044b57c088f51da23c,
  0x382002dec01c478012f16004bb78012e96004b93840029ec41bf3840025ec41be78112b96044ad78112b16044ab,
  0x3840031ec41c5384002dec41c478112f16044bb78112e96044b97830037ec01c9f8012fb6004bd3820031ec01c5,
  0x78101e4c221987801234ef241d78001adef24507801230c2215078001e4c221987850037ec41c9f8112fb6044bd,
  0x7800d78ec03bf59a01fc03a3be7801304c224c07ce01ccc224bf7811234ef241d78101adef24507811230c22150,
  0x4f600bbe044c27810d78ec43bf59c01fc03a3be7811304c224c07e601ccc224bff801313e004c34de00bbe004c2,
  0xf811243e0448ff81123ac221e578011ade0046a78011a5e00468780119cc221e049e0221278089f811313e044c3,
  0xf80131ac224c5f8112cbe044b1f8112c3e044af3828054e0a016780126803a4997801260c224977801258c22495,
  0x78111ade0446a78111a5e04468781119cc221e049f022127c089f801329c564c9f801321c564c7f800d7e03a3c5,
  0xf8012c3e004af3828054e0a016781126803a4997811260c224977811258c22495f801243e0048ff80123ac221e5,
  0x7801299d221377801295e004a4f811329c564c9f811321c564c7f810d7e03a3c5f81131ac224c5f8012cbe004b1,
  0x59a01fc0da3be7801304cc24c07ce01cccc24bf78488f519a23c69292d1a4a4b37800adc1423217800ad9e00322,
  0xf800af3e00323f80133be004cd392092519e2486929331a4e4cbf810d7e0da3c5f81131acc24c57800d78ec03bf,
  0x78012e96004b97c09091f0645177085cddc61ae78011fde0047e78011f5e0047c78011ec82005078011e8018059,
  0x38c09251de2486c69331b1e4cbf811329d0a4c9f811321d0a4c73820031ec01c5382002dec01c478012f16004bb,
  0xf81124be0449178011c5e0047078011bde0046e78011b5e0046c38281a8092079f80134be004d1f801343e004cf,
  0x79c92e14aa4b779c92dbe044b53828078e0a01f7801281e0049f7801279e0049d7801271e0049bf811253e04493,
  0xf801203e00061f8011cfe00472770883b0c0060f81134be044d1f811343e044cff810af3e04323f81133be044cd,
  0x7830037ec01c9f8012fb6004bdf8012abe004a9f8012a3e004a758580b9f024a36c69289b1a4a1f80120be00481,
  0x69292d1a4a4b37810adc1423217810ad9e043227811299d221377811295e044a4f801313e004c34de00bbe004c2,
  0xf800d7e0da3c5f80131acc24c57810d78ec43bf59c01fc0da3be7811304cc24c07e601cccc24bf78488f519a23c,
  0x78111f5e0447c78111ec82805078111e801c059f810af3e04323f81133be044cd38c092519e2486929331a4e4cb,
  0x3840031ec41c5384002dec41c478112f16044bb78112e96044b97c09091f0645177085cddc61ae78111fde0447e,
  0x38281a8092079f81134be044d1f811343e044cf39209251de2486c69331b1e4cbf801329d0a4c9f801321d0a4c7,
  0x7811279e0449d7811271e0449bf801253e00493f80124be0049178111c5e0447078111bde0446e78111b5e0446c,
  0xf801343e004cff800af3e00323f80133be004cd79c92e14aa4b779c92dbe004b53828078e0a01f7811281e0449f,
  0x58580b9f024a36c69289b1a4a1f81120be04481f811203e04061f8111cfe04472770883b0c4060f80134be004d1,
  0x780186de0061af811313e044c34f600bbe044c27850037ec41c9f8112fb6044bdf8112abe044a9f8112a3e044a7,
  0x7010271c0411f78104cde7c3f35810079e04049781186de0461a7000271c0011f78004cde783f35800079e00049,
  0x7811875e0461cf000773e784c32dd012be0061e7000580c0019479e10dce784613d60114b580447801875e0061c,
  0x7801880e80005780187ce80004f010773e7c4c32f5012be0461e7010580c0419479f10dce7c4613ee0114bb8044,
  0x7801894efa0097011891e046237011889e046217811880e88005781187ce880047001891e006237001889e00621,
  0x7811898efa00a7811894efa009f0018b7e0062cf8018ade8400d70018a9e0062970018a1e006277801898efa00a,
  0x7981880e200057181889e60621798187ce20004f0118b7e0462cf8118ade8c00d70118a9e0462970118a1e04627,
  0x20e0119e0049778007b1e0049508e0179e0063378018c9e00631f8018c3e6462ff8018bfe0062e7181891e60623,
  0x799187ce28004f8018dfe00636f8018d7e006346158f358565f385f8dee7665a0f8007d3e004c5f800e77e005d5,
  0x940179e0463378118c9e04631f8118c3e6062ff8118bfe0462e7191891e646237991880e280057191889e64621,
  0xf8118d7e046346158f358565f385f8dee7665a0f8107d3e044c5f810e77e045d52140119e0449778107b1e04495,
  0x79904cde1c3f3799186de6461a7180271c6011f5980079e6004979804cde183f3798186de6061af8118dfe04636,
  0xf86130fe6061e7180580c601943d40114b5004478610dce184617981875e6061c7190271c6411f5990079e64049,
  0xf190770bcc04af87130fe6461e7190580c641943ec0114bb004478710dce1c4617991875e6461cf180770b6c04a,
  0x7991880e280057191889e64621799187ce280047181891e606237981880e200057181889e60621798187ce20004,
  0xf1818b7e6062cf9818ade2400d71818a9e606297981898efa00a71818a1e606277981894efa0097191891e64623,
  0x780187ce80004f1918b7e6462cf9918ade2c00d71918a9e646297991898efa00a71918a1e646277991894efa009,
  0x79807b1e6049579818c9e60631f8118c3e6062ff8118bfe0462e7001891e006237001889e006217801880e80005,
  0xf9818d7e606346158f3617e37b61597ce7665a0f9807d3e604c5f980e77e605d52260119e604970a60179e60633,
  0xf8018c3e6462ff8018bfe0062e7011891e046237011889e046217811880e88005781187ce88004f9818dfe60636,
  0x61597ce7665a0f9907d3e644c5f990e77e645d522c0119e644970ac0179e6463379907b1e6449579918c9e64631,
  0x2260119e604970a60179e6063379807b1e6049579818c9e60631f9918dfe64636f9918d7e646346158f3617e37b,
  0x39a80fde0063c78018ede0063a78018e5e0063822c0119e644970ac0179e6463379907b1e6449579918c9e64631,
  0x39880a9e0463d39a80fde0463c78118ede0463a78118e5e046382de012be004a2f8008dfe004a139880a9e0063d,
  0x78118c9e0463120e0119e0049778007b1e0049508e0179e0063378018c9e006312f6012be044a2f8108dfe044a1,
  0x39880a9e6063d79818ede6063a39a80fde6063c79818e5e606382140119e0449778107b1e044950940179e04633,
  0xf9908dfe644a139880a9e6463d79918ede6463a39a80fde6463c79918e5e646382df012be604a2f9808dfe604a1,
  0xf8107d3e044c5f810e77e045d57000271c0011f78004cde783f35800079e00049780186de0061a2f7012be644a2,
  0xf8004e962c3f5f9907d3e644c5f990e77e645d57180271c6011f5980079e6004979804cde183f3798186de6061a,
  0x7010271c0411f78104cde7c3f35810079e04049781186de0461afe80355fa4126f9804e968c3f5fe20355f8c126,
  0xf980e77e605d57190271c6411f5990079e6404979904cde1c3f3799186de6461af8007d3e004c5f800e77e005d5,
  0x71818a1e606277981894e0a009fd00355f44126f9904e96843f5fca0355f2c126f8104e96243f5f9807d3e604c5,
  0x79818ede6063a3d680fde6063c79818e5e606386428f360ae37b64297ce6765a071818a9e606297981898e0a00a,
  0xfca060df2c1bbd8810f5624465f800cabe642bef800afbe00528fca0355f2c126f8104e96243f53d480a9e6063d,
  0x78018e5e006386428f3590a5f382b8dee6765a070018a9e0062970018a1e006277801898e0a00a7801894e0a009,
  0xf810cabe602bef810afbe04528fd00355f44126f9904e96843f53d480a9e0063d3d680fde0063c78018ede0063a,
  0xf8118d7e046347000580c0019479e10dce784613d60114b580447801875e0061cfd0060df441bbda010f5684465,
  0xf9918dfe64636f9918d7e646347180580c601943d40114b5004478610dce184617981875e6061cf8118dfe04636,
  0xf8018ade8400df000773e784c32dd012be0061efe8060dfa41bbda210f568c465fe2060df8c1bbd8a10f562c465,
  0x2de012be004a2f8008dfe004a1f1818b7e6062cf9818ade2400df180770b6c04af86130fe6061ef0018b7e0062c,
  0x64297ce6765a071918a9e646297991898e0a00a71918a1e646277991894e0a0092df012be604a2f9808dfe604a1,
  0xfe20355f8c126f8004e962c3f53d480a9e6463d79918ede6463a3d680fde6463c79918e5e646386428f360ae37b,
  0x70118a1e046277811898e0a00a7811894e0a009fe2060df8c1bbd8a10f562c465f810cabe602bef810afbe04528,
  0x3d480a9e0463d3d680fde0463c78118ede0463a78118e5e046386428f3590a5f382b8dee6765a070118a9e04629,
  0x7811875e0461cfe8060dfa41bbda210f568c465f800cabe642bef800afbe00528fe80355fa4126f9804e968c3f5,
  0x78710dce1c4617991875e6461cf8018dfe00636f8018d7e006347010580c0419479f10dce7c4613ee0114bb8044,
  0xda010f5684465fca060df2c1bbd8810f5624465f9818dfe60636f9818d7e606347190580c641943ec0114bb0044,
  0xf190770bcc04af87130fe6461ef0118b7e0462cf8118ade8c00df010773e7c4c32f5012be0461efd0060df441bb,
  0x23800108e00052f7012be644a2f9908dfe644a12f6012be044a2f8108dfe044a1f1918b7e6462cf9918ade2c00d,
  0x7011afdc046be407188501c6237811af5e046bc23a00108e80057001afdc006be40618850186237801af5e006bc,
  0x1be80246fa00af001b1701862cf801b118e400d7001b0dc006c2406189d0186297801b05e006c01be80246fa00a,
  0x7801b25e006c87801b1de006c6f011b1701c62cf811b118ec00d7011b0dc046c2407189d01c6297811b05e046c0,
  0x7801a3de0069078104c901c09b6370fd101c1207811b25e046c87811b1de046c678004c901809b6360fd1018120,
  0x781196de0467a7811a3de04690e36130b0181dbf801b2fe006ca63610d901815f2361180018193780196de0067a,
  0x78012650300167801b39e006cd7801b3123005fe37130b01c1dbf811b2fe046ca63710d901c15f237118001c193,
  0x3820015ec06234361af10d86be3820011ec06214361af50d86bff8007cfe003c5f80175be0039c78007a9e001eb,
  0x7811b3124805f61597d18563cebd9967e57e37a79318dbe006ad79318d3e00691c371b3fe006d1f801b43e006cf,
  0x3840011ec46214371af50dc6bff8107cfe043c5f81175be0439c78107a9e041eb78112650480167811b39e046cd,
  0xbd9967e57e37a78d18dbe046ad78d18d3e04691c361b3fe046d1f811b43e046cf3840015ec46234371af10dc6be,
  0x4371b310dc4994371b390dc1ea23e017caf80164361b350d81eb4361b310d84994361b390d81ea61597d18563ce,
  0xf80128fe0023539a8100e6202b7801b5de006d67801b55e006d47801b4de006d2244017cb100164371b350dc1eb,
  0x4f700bbe04236f81128fe0423539a8100e6202b7811b5de046d67811b55e046d47811b4de046d24df00bbe00236,
  0x78112650480167811b39e046cd7811b3124805f78007a9e001eb78012650300167801b39e006cd7801b3123005f,
  0xc3608d70d8236c36128eb6802e4361b490d86d64361b50e6202b4361b4d0d86d74361b54e6a04078107a9e041eb,
  0x7801b1de006c6c3708d70dc236c37128ebc802e4371b490dc6d64371b50e6202b4371b4d0dc6d74371b54e6a040,
  0x4361b1d6003f44361b250d8132f8107cfe043c5f81175be0439c78004c901809b6360fd10181207801b25e006c8,
  0x43b0fd93bc127fe1049ef800d4d850fdbe00139c370e730dc3c5c37175b0dc1f34361b19ec01204361b21ec009b,
  0xf8007cfe003c5f80175be0039c78104c901c09b6370fd101c1207811b25e046c87811b1de046c6c3604e73b80d4,
  0xd830fdbe04139c360e730d83c5c36175b0d81f34371b19ec41204371b21ec409b4371b1d6043f44371b250dc132,
  0x4361b19ec01204361b21ec009b4361b1d6003f44361b250d8132c3704e73580d44390fd935c127fc9049ef200d4,
  0x43619e9ec015f4361a3c600460436196d6004364371b19ec41204371b21ec409b4371b1d6043f44371b250dc132,
  0x4371a40ec419343719e9ec415f4371a3c604460437196d604436c361b2bec01dbc361b2f6004c24361a40ec0193,
  0x4371af50dc6bf3820015ec06234361af10d86be3820011ec06214361af50d86bfc371b2bec41dbc371b2f6044c2,
  0x1be8029ec06294361b010d86c21be8025ec06274361b050d86c33840015ec46234371af10dc6be3840011ec4621,
  0xc371b130dc6c51be8029ec46294371b010dc6c21be8025ec46274371b050dc6c37830037ec062cc361b130d86c5,
  0xc361b3fe046d1f811b43e046cf7001afdc006be40618850186237801af5e006bc23800108e00057850037ec462c,
  0x9d9967dc565f4c360e730d83c5c36175b0d81f323e017caf80164361b350d81eb4361b310d84994361b390d81ea,
  0x7011afdc046be407188501c6237811af5e046bc23a00108e8005c361a470d86add4518d351463685f8de9c563ce,
  0xc37175b0dc1f3244017cb100164371b350dc1eb4371b310dc4994371b390dc1eac371b3fe006d1f801b43e006cf,
  0x4361b4d0d86d74361b54f5a040c371a470dc6add3f18d34fc63685f8de9c563ce9d9967dc565f4c370e730dc3c5,
  0x4361b010d86c21828025ec06274361b050d86c3fc9049ef200d4d830fdbe041394361b490d86d64361b50f5202b,
  0xc370af7e00329f80149fe002bd3c806eef20182182119660843c82b8de9d0a3ce99d967dd0a5f41828029ec0629,
  0x436196d60043678d18dbe046ad78d18d3e0469163610d901815f2361180018193780196de0067a7801a3de00690,
  0x3e006eef80182184119661043cc371a470dc6add3f18d34fc6364361a40ec019343619e9ec015f4361a3c600460,
  0xb9d967e4ae37a7001b0dc006c2406189d0186297801b05e006c0182802460a00ac3a10f33b818243a11953b81bb,
  0xc3704e73580d44390fd935c1273d68100f5202b7801b5de006d67801b55e006d47801b4de006d264297d190a3ce,
  0xf801b2fe006caf001b1701862cf801b118e400dc3810f335818243811953581bbc360af7e04329f81149fe042bd,
  0xc361b2bec01dbc361b2f6004c2c3608d70d8236c36128eb6802e4df00bbe00236f80128fe00235e36130b0181db,
  0xd850fdbe001394371b490dc6d64371b50f5202b4371b4d0dc6d74371b54f5a0407830037ec062cc361b130d86c5,
  0x82b8de9d0a3ce99d967dd0a5f41828029ec46294371b010dc6c21828025ec46274371b050dc6c3fe1049ef800d4,
  0x237118001c193781196de0467a7811a3de04690c360af7e04329f81149fe042bd3e006eef80182184119661043c,
  0x4371a40ec419343719e9ec415f4371a3c604460437196d60443679318dbe006ad79318d3e0069163710d901c15f,
  0x182802460a00ac3810f335818243811953581bb3c806eef20182182119660843cc361a470d86add4518d3514636,
  0x7811b55e046d47811b4de046d264297d190a3ceb9d967e4ae37a7011b0dc046c2407189d01c6297811b05e046c0,
  0x43a11953b81bbc370af7e00329f80149fe002bdc3604e73b80d443b0fd93bc1273d68100f5202b7811b5de046d6,
  0x4f700bbe04236f81128fe04235e37130b01c1dbf811b2fe046caf011b1701c62cf811b118ec00dc3a10f33b8182,
  0x1bc00040000007850037ec462cc371b130dc6c5c371b2bec41dbc371b2f6044c2c3708d70dc236c37128ebc802e,
  0x5001d450f07505bc1d384000034001d4000074f1bc1d340000025801d3860074d7801d3060000113c000c0f0002,
  0x7801d65e007581bc00206f20071bc001c6f0006f001d5fc00756e001d57800754f801d4fe007523c00014f00004,
  0xf801d7fe0075e3c00028f000093020175c0275d7001d75c0075c202017180275b6001d6d80075a382016de02759,
  0x3c00030f0000bf009d8fc02762e009d87802760f809d7fe0275e3c08028f02009f001d8fc00762e001d87800760,
  0x7801db90904067809db5e0276c7801db5e0076c7801dade0076af001da7c00768e001d9f800766f801d97e00764,
  0xf080517ef0412f801dc7e02770f801dc3e0076f3080280c2009f70884f1c2213b70804f1c2013b7bc1025ef0407,
  0x308066cc2019c7bc116def04597801de1e007777801dd9e007750500ff1e007747801dcde00772b08028bc22145,
  0xf809c63e026f8b0807c2c201ef7bd12c5ef44aff801df3e0077bf801debe007793080564c201583bc10acef0429,
  0xf8087e3e021f7f809327e024c7f809a87e0273df809a83e0273cf80858be02439f80867be02463f8099efe0265c,
  0x3088560c2219c3bc90adef245b3bc90a5ef24597809de01423fc7809ddde027747809dd9e027737809dd5e02772,
  0x6869851e006b87801df52300ccf80058be0019ef8010e7e00463f8019efe00718f801973e006f83088564c2219b,
  0xf801e03e0077f2861815a186162b21811aca6143081859e006b96b21851ef06b82861811a186147801df9ef077d,
  0x792182de4c61830818616146bb7921829e4c617793985d6146bab0818c20386d16b318bdef46cf68798bde066cf,
  0x7bd92c5ef64aff809df3e0277bf809debe02779f808f37e023cef8097cfe025f4f808e7fe0239ef809763e025d7,
  0x68718bfef07807811b3fef077ff8007e3e001f7f801327e004c7f801a87e0073df801a83e0073cb0887c2c221ef,
  0xf800e7be005d7f3c1d5f8f0755fbc1d4ce10005f3c1d5b8f0754fbc1d48e1000468718c1ace62f7811b45ef66cf,
  0x7850187e02784f801e13e007837850183e02782f801e0be00781f800f37e005f3f800f3be005f4f800e7fe005d8,
  0x3be016c60000873c9d758f275b7bc9d6460200773c1d758f075b7bc1d6460000773c1d718f075a7bc1d60600006,
  0x3820189e027867801e19e007857c10185f04060fbc9e13ef2782fbc1e13ef0782fbc1e0fef078133e01748f805c,
  0xf801e2be0078939a0034efa0633be018cef8062382818de027877bc1e21ef2786382018de007887801e1def0786,
  0xb9880b9e6e04af809e33e0278bf809e3be0278df809e2be02789b9800b9e6c04af801e3be0078df801e33e0078b,
  0x7bc9dddef27747bc9dd9ef27737bc9dd5ef2772799014ce6005af809e4be02791f801e4be00791f801e43e0078f,
  0xfbc9df3ef277bfbc9debef27793308564cc219b3308560cc219c38090ade0245b38090a5e024597bc9de00923fc,
  0x7809e55e027947801e5def27957801e59ef07947801e55ef27947801e51e00793b3087c2cc21ef78192c5e064af,
  0xf800cbbe002b9f800cbfe002b8f8015f7e0051ef8015fbe0051d7801e61ef27977bc1e5def07957809e5de02796,
  0x7e085f1f861b758490cd61645d58490c961645cfbc8cbbef22b9fbc8cbfef22b8fbc95f7ef251efbc95fbef251d,
  0x70804f1c2013b7bc1025ef04077801db90904067bc9db5ef276c7801db5e0076c7801dade0076a7e085f5f861b8,
  0x7bc1dd5ef0772f8007e3e001f7f801327e004c7f801a87e0073df801a83e0073c3080280c2009f73084f1cc213b,
  0x3300564cc019b7bc1de00903fc3300560cc019c7bc1dddef077438010ade0045b7bc1dd9ef077338010a5e00459,
  0x7e005f1f841b758410cd61445d58410c961445cfbc0f37ef03cefbc0e7fef039efbc17cfef05f4fbc1763ef05d7,
  0xf801dc7ef2770f801dc3e0076f7f0035dfc00d67e18511f861437f10511fc41435c1102d70440a7e005f5f841b8,
  0x78112bfef0779f80058be0019ef8010e7e00463f8019efe00718f801973e006f8b08028bcc2145f080517ef0412,
  0xf3c1d8f8f0761fbc1d7ce1000af3c1d8b8f0760fbc1d78e10009b3007c3ef077cb3007bfef077b78112c7ef077a,
  0xfbc1e33ef078a7d7012bef078dfbc1e2fef0789fbc0cbbef057dfbc0ae7ef051efbc0cbfef057efbc0ae3ef051d,
  0x3300560cc019c7bc1dddef077438010ade0045b7bc1dd9ef077338010a5e004597bc1dd5ef0772bd400bbef078e,
  0x7809db1ef076ab3007c3ef077cb3007bfef077b78112c7ef077a78112bfef07793300564cc019b7bc1de00903fc,
  0x3300281cc013c7bc1db9ef076d330027dcc013b4501019ef076c70884f1e004097809db5ef076b70884ede00407,
  0xf8087dfe0273df809327e026a0f80931fe0273cb30028bcc0145fbc1dc7ef0770f088517e00412f809dc3ef076f,
  0x6b29851e006b87801df52300ccf80858be0219ef8099efe02718f8090e7e02463f809973e026f8f8087e3e026a1,
  0x7811b3fef077f2861815a186162b21811a1a6143081859e006b96b21851ef06b82861811a186147801df9ef077d,
  0x3088560ef24297809ddde027753088671ef24597809dd1e0277268718c1a1e62f7811b45e066cf68718bfef0780,
  0xfbc19efef065cfbc067bef0463fbc1c63ef06f83088564ef242b7809de1e02776308866def245b0508ff1e02773,
  0x7c718600d86bb7c7185d7046baf808f37e0239ff808f3be0239ef8097cfe025d8f8097d3e025d7fbc058bef0439,
  0x1bc1d340000025801d3860074d7801d3060000113c000c0f00021bc0004000000731182ccc06187c61829e4e617,
  0xf3c1d5f8f0755fbc1d4ce10005f3c1d5b8f0754fbc1d48e100045001d450f07505bc1d384000034001d4000074f,
  0x3be016c6000087009d7580275b7809d646f200773c1d758f075b7bc1d6460000773c1d718f075a7bc1d60600006,
  0xf009d8b802760f809d78f02009f3c1d8f8f0761fbc1d7ce1000af3c1d8b8f0760fbc1d78e1000933e01748f805c,
  0x3c00014f00004f3c1da78f0767fbc1d94e1000cf3c1da38f0766fbc1d90e1000bf009d8f802761f809d7cf0200a,
  0xb0818c20386d16b318bdef46cf6b398bdef66cff801e03e0077ff001d5fc00756e001d57800754f801d4fe00752,
  0xfbc0e7fef039efbc17cfef05f4fbc1763ef05d77c10185f04060f809e13e02782fbc1e13ef0782fbc1e0fef0781,
  0xfbc07dfef04c7fbc1cf7ef073cb0887c1ef64b1f809df3e0277ab0887bdef64aff809defe02779fbc0f37ef03ce,
  0x7bc9e55ef27947801e5de027957801e59ef07947801e55e027947801e51e00793fbc07e3ef04c9fbc1a87ef06a0,
  0xfbc0cbbef057dfbc0ae7ef051efbc0cbfef057efbc0ae3ef051d7801e61e027977bc1e5def07957bc9e5de02796,
  0x7bc9de1ef2776330866de0245b0248ff1ef27733308560e024297bc9dddef27753308671e024597bc9dd1ef2772,
  0x7e085f16124327e186dd61645cb3087c1e064b1fbc9df3ef277ab3087bde064affbc9defef27793308564e0242b,
  0x7801dcde00772fbc8cbbef232ffbc95f7ef257efbc8ae7ef22b8fbc947bef251d7e085f56124337e186e161645d,
  0x3080564c201583bc10acef0429308066cc2019c7bc116def04597801de1e007777801dd9e007750500ff1e00774,
  0x7bc9db5ef076b73084ede004077bc9db1ef076af800f37e005f3f800f3be005f4f800e7fe005d8f800e7be005d7,
  0xfbc07dfef04c7fbc1cf7ef073c3300281cc013c7bc1db9ef076d330027dcc013b4501019ef076c73084f1e00409,
  0x5c1117570445c7e0035df841447e00359f841437e1851161440b7e1850d61440afbc07e3ef04c9fbc1a87ef06a0,
  0x382016def27597801d65e007581bc00206020071bc001c6f00067f005f5fc017c5c010cd7004327f106e1fc41b7,
  0xf801e13e007837850183ef2782f801e0be007813020175cf275d7001d75c0075c20201718f275b6001d6d80075a,
  0x3be818de027877bc1e21e02786382018de007887801e1def07863820189ef27867801e19e007857850187ef2784,
  0xf809e37e02789bd400bbef078efbc1e33ef078a7d7012bef078dfbc1e2fef078939a0034e0a0633be018cef8062,
  0x7d5014fe02792fbc1e4bef07903d4016be02791fbc1e47ef078fb9880bbe0278cf809e3be0278a79b812be0278b,
  0x7bd12c5ef44aff801df3e0077bf801debe00779f001d8fc00762e001d87800760f801d7fe0075e3c00028f00009,
  0xf8015f7e0051ef8015fbe0051db9800b9e6c04af801e3be0078df801e33e0078bf801e2be00789b0807c2c201ef,
  0xfbc1c63ef06f8b30028bcc0145fbc1dc7ef0770f308517e00412fbc9dc3ef076ff800cbbe002b9f800cbfe002b8,
  0xf808cbbe022b9f808cbfe022b8f8095f7e0251ef8095fbe0251dfbc058bef0439fbc19efef065cfbc067bef0463,
  0xfbc8f3bef239efbc97cfef25d8fbc97d3ef25d77e005f5f841b87e005f1f841b758410cd61445d58410c961445c,
  0x7f1851161440b7f1850d61440af3c9d8f8f2761fbc9d7ce1200af3c9d8b8f2760fbc9d78e12009fbc8f37ef239f,
  0xfbc9c63ef26f8bd480bbef278cfbc9e3bef278a7d7812bef278bfbc9e37ef27897e0035df841447e00359f84143,
  0x792182de4c61830818616146bb7921829e4c6177c7985d6146bafbc858bef2439fbc867bef2463fbc99efef265c,
  0xfbc1d94e1000cf3c1da38f0766fbc1d90e1000bfbc87e3ef26a1fbc87dfef273dfbc9327ef26a0fbc931fef273c,
  0x3d4016bef2791fbc1e47ef078f7f085f57024337f186e170645d7f085f17024327f186dd70645cf3c1da78f0767,
  0xfbc9763ef25d7f3c9d8fcf2762e3c9d878f2760fbc9d7fef275e3848028e120097d5014fef2792fbc1e4bef0790,
  0xbd480b9f5e04afbc9e33ef278bfbc9e3bef278dfbc9e2bef2789fbc8f37ef23cefbc97cfef25f4fbc8e7fef239e,
  0xf8095f7e0257ef808ae7e022b8f80947be0251d7f0035dfc00d67f18511fc61437f10511fc41435c1102d70440a,
  0xf801d97e007643c00030f0000b7f005f5fc017c5c010cd7004327f106e1fc41b75c1117570445cf808cbbe0232f,
  0xf801e43e0078ffbc87e3ef21f7fbc9327ef24c7fbc9a87ef273dfbc9a83ef273cf001da7c00768e001d9f800766,
  0x7f085f5fc61b87f085f1fc61b75c090cd70645d5c090c970645c799014ce6005afbc9e4bef2791f801e4be00791,
  0x7c61829f1e6177c718600d86bb7c7185d7046bafbc858bef219efbc99efef2718fbc90e7ef2463fbc9973ef26f8,
  0x180802466206633681946620641808024662066336819466206418080246620663368194662064731182ccc0618,
  0xc81ad66206a10681a401a068398819c43000800c81ad66206a00c81ad66206a10681a401a068398819c418008,
  0x601b881806d39e81b0a1800c00c81ad66206a00c81ad66206a10681a401a068398819c44800800c81ad66206a,
  0xbe01cdaf80723980030e6207139881c0e6206f01201b884806d39e81b0a4800c00c01b883006d39e81b0a3000c,
  0x39c0030e6207139881c0e6206f0dc01cdb700720d601cdb5807239a0030e6207139881c0e6206f0c401cdb10072,
  0x39880f8e6203c224811829205e224811829205e31e810887a041198812ce620570f401cdbd00720ee01cdbb8072,
  0x2d4811166201e7988124b6e04a3d48114b520445988079e620492c200a8b1003f2bc00a8af803f198807066201a,
  0x198807066201a39880f8e6203c224811829205e224811829205e31e810887a041198812ce620572db8128f52045,
  0x2db8128f520452d4811166201e7988124b6e04a3d48114b520445988079e620492da00a8b7003f2d400a8b5803f,
  0x2ec00a8bb803f198807066201a39880f8e6203c224811829205e224811829205e31e810887a041198812ce62057,
  0x3800934e0024c2db8128f520452d4811166201e7988124b6e04a3d48114b520445988079e620492f200a8bd003f,
  0x8c8179e04254781094de0425208c8179e00254780094de00252180812ce020573800944e00250380093ce0024e,
  0x7810971e0425b7800979e0025d7800971e0025b3800968e002593800960e002573800958e0025539e0028e78009,
  0x781097cb8000df80099fe002667800995e00264780098de002627800985e00260780097cb2000d7810979e0425d,
  0x38009a82da08438009a4e0026839e01304c0008f81099fe042667810995e04264781098de042627810985e04260,
  0x39889cce0027238009c4e0027078109bde0426e78109b5e7c04f78009bde0026e78009b5e7804f38009b0e0026b,
  0x78009ede0027a7ca89e5e0427878109dde042767ca89e5e0027878009dde002761b6802467804b38009d4e00274,
  0x78109f56dc0583a2013de0427c78109ede0427af800a07e0028078009fde0027e78009f56d80583a0013de0027c,
  0x7800a25e002883988108e002873800a18e00285398810ce002843800a0ce00282f810a07e0428078109fde0427e,
  0x3800a4ce002923800a44e622903800a3ce0028e3800a34e6228c7810a2de0428a7810a25e042887800a2de0028a,
  0x7800a75e0029c7800a6de0029a7800a65e002987810a5de042967810a55e042947800a5de002967800a55e00294,
  0x39b8a80e6e29f3988115e0429e7810a75e0429c7810a6de0429a7810a65e0429839b8a80e6e29f3988115e0029e,
  0x7800ab9e002ad7800ab1e002abf800aabe002a97800aa1e002a77800a99e002a57800a91e002a37800a89e002a1,
  0x7d00899f402255a00add6802b67800ad5e002b47800acde002b27cf886d66e2b13ce85adf3a1ad19a8ac166a2af,
  0x7810a99e042a57810a91e042a37810a89e042a1fd10afb35c2bdfd109076802bcf800aefe002ba6dc8ae5b722b8,
  0x7cf886d66e2b13ce85adf3a1ad19a8ac166a2af7810ab9e042ad7810ab1e042abf810aabe042a97810aa1e042a7,
  0xfe909076882bcf810aefe042ba6dc8ae5b722b87e80899fa02255a20add6882b67810ad5e042b47810acde042b2,
  0x38285a9e004d97801361e004d73988590e621683801358e004d53801350018014380134c818042fe90afb3bc2bd,
  0x780137de004de1000138e004dd1800134e004dc380136ce004da09e021c27808538285a9e044d97811361e044d7,
  0x7801399e004e57801391e08050780138de004e2780138495a04f5810141e044e0781137de044de5800141e004e0,
  0x3808a30e02290f8113a3e044e77811399e044e57811391e10050781138de044e2781138495a04ff8013a3e004e7,
  0x78113bde044ee7810c41cdc29478013bde004ee7800c41cd829438013b4e004ec38013ace004ea38013a4e002f7,
  0x78105a9e044f678013e1e004f778005a9e004f63988048e6201438093d4e004f438013cce004f238093c4e004f0,
  0x78113e9e044f959d94016764ff78013f9eda13778013f5e004fc59a80b5e004fb78013e9e004f978113e1e044f7,
  0x38001e0e005023801404c1a04238001d881a04159d94016764ff78113f9eda13778113f5e044fc59a80b5e044fb,
  0x3801428e620dc3801424e00508781141de045067811414832046780141de0050678014148320463801410e00503,
  0x780143de0050e78114344324887811431e0450b78014344324887801431e0050b180002801a2c11800024e002c2,
  0x2d48101e045103840035e042c4781143de0450ef801453e005137801449e005112d48101e005103820035e002c4,
  0x79d9229d9e2197801461e005177801459e0051539a9061e6a44d34e85a5d3a1abf811453e045137811449e04511,
  0x7800d71e003a77801481e0051f7749479dd251d7801471e0051b7801469e005193c80890f2022318212986084a5,
  0x34e85a5d3a1abf8014abe00529b8c14a26085277c909026084cef80149be005257801491e005237801489e00521,
  0x7811469e045193e00890f8022318412986104a579d9229d9e2197811461e045177811459e0451539a9061e6a44d,
  0xf81149be045257811491e045237811489e045217810d71e043a77811481e0451f7749479dd251d7811471e0451b,
  0x3801904e0064010600c001802f38018fc06000538018f8e78004f8114abe04529b9214a26105277e109026104ce,
  0x38080f0e006471800068e0003c3801918e006453c89910050034781190cd3a6423c89910038034780190cd3a642,
  0x7800b41e0056623c80fde0064921400fde045e27810e59e045c120e00fde005e27800e59e005c11808068e00648,
  0x7811931e0464b7811928b8000d7810b41e0456623c80fde046496dc9938e6e64d7801931e0064b7801928b2000d,
  0x3c89911e6064302600d0d3a6423981904e6064039818fc00000511e00c007802f39818f8e180046dc9938e6e64d,
  0x7980e59e605c11808068e606481980068e6003c38080f0e606473981918e606453c89911e6464302c00d0d3a642,
  0x7981931e6064b7981929e2000d7980b408f203f7981599e6064922c00fde645e27990e59e645c122600fde605e2,
  0x380193c61a0356dc9938e6e64d7991931e6464b7991929e2800d7990b408f203f7991599e646496dc9938e6e64d,
  0x7811955e04654781194ca500457801955e00654780194ca380453000108e006523801944e00650186012ce1a026,
  0x799194cab00457981955e60654798194ca980453180108e6065219e012ce1a0263981944e60650398193c61a035,
  0x781195de04656f80196be006593d00115e60658798195de606563ca0115e00658780195de006567991955e64654,
  0x78e187562065b7800ec1e005ea7800dd1e0059ef81196be046593e80115e64658799195de646563e20115e04658,
  0x39b90e4e6e65c7d610ddb584367a6187568065b7980ec1e6037479817a9e6059e39b90e4e6e65c7d410ddb50436,
  0xfd109176804d2fcb09176204d2f8008fbe004b33ce8320f401137ce84e166a3ed3ce8320f281137ce84e166a3ed,
  0x79917a9e6459e39b90e4e6e65c7ec10ddbb0436794187562865b7810ec1e045ea7810dd1e0459edd810f736043c,
  0x7ce84e166a3ed3ce8320f881137ce84e166a3ed39b90e4e6e65c7ee10ddbb84367ac187568865b7990ec1e64374,
  0x3801b6ce006da3801b64e006d8df010f73c043cfe909176884d2fe309176284d2f8108fbe044b33ce8320fa0113,
  0x2360010ac000541400a9e043c3781170de0439440e00a9e003c3780170de0039438080f860201c3801b74e006dc,
  0x3ce9b94d226e43ce9b8de046e23ce9b94d226e43ce9b8de006e23801b84e006e03801990e006633801b7ce006de,
  0x7811b9de046667811b9938800d7749bad6766ea7801595e002cf7801ba5e006e87801b9de006667801b9932800d,
  0x3801bc0e006ef3801bb80180143801bb4e006ec18680dc67a0097749bad6766ea7811595e042cf7811ba5e046e8,
  0x361bb00d86ef18680dc0d86ee0361bb40d86f07811bcde046f27811bc525002d7801bcde006f27801bc523802d,
  0x5ca00b5e006f67801bd5e006f424200b50dc6f24371bc50dc6f323c00b50d86f24361bc50d86f319e8024ec0014,
  0x4371bd10dc6f64371bd4bb002d5e200b5e046f67811bd5e046f4c361bdfe006f74361bd10d86f64361bd4b5002d,
  0x4361b88f226e434e9b8cd3a6e518000140d86630361b780d86e018000100d86640361b7c0d86e1c371bdfe046f7,
  0x436170caf002a0361b600d86dc0361b6860201c0361b640d86dd0361b6ce0203e4371b88f226e434e9b8cd3a6e5,
  0x38200350d86664361b990d86e74361ba10d82cf4361ba50d85654370e510dc3c3437170cb0802a4360e510d83c3,
  0x38c187060868f39b9ba9b726eb38400350dc6664371b990dc6e74371ba10dc2cf4371ba50dc56539b9ba9b726eb,
  0x59a8fb83581147c80450d3a0c679a8fb9d3a13659d918d6766f878017b1e003af7801675e003737ce1185b38460,
  0x39b9be0e6e4634381a3c74046053e18703404614360dcd0d83af43616750d85ecc3608f3e0023c7ce84d8f3a0c6,
  0x78117b1e043af7811675e043737e61185b98460392187061068fc38134335c2441d311973484657c909126084d0,
  0x43716750dc5ecc3708f3e0423c7ce84d8f3a0c659a8fb83b81147e00450d3a0c679a8fb9d3a13659d918d6766f8,
  0xc3a13433bc2441eb11973a84657e109126104d039b9be0e6e46343a1a3c7a046054418703a04614370dcd0dc3af,
  0x79a9e90e6a7a37d69e89b5a7a17d69e81b5a79f5808079e020497801e79e0079d7801e71e0079b7801e69e00799,
  0x7801eb5e007ac7801eade007aa7801ea5e007a80320014ef00042dd8128e6e7a739b9e98e6e7a53d68114b5a044,
  0x3bc0028ef0009c129ed4d9e7b4f801eced9a7b273099a5ec27077b699a9cda7067801ec5e007b07b69ebdcda7ae,
  0x7800b5de002d878015b1e0056e7801efde007be7801ef5e007bc7801eede007ba7801ee5e007b87801edde007b6,
  0xfee9f1bbba7c5f800b6be00570f801f13e007c3f801f0be007c1f801f00b8c00d3e78f446765febe68e626725c9,
  0x7801f39e007cd78c0149ef00517801f31e007cb7801f29e007c97801f21e007c778680a4e2203afee99b3bba709,
  0x7801f6de007da7801f65e007d87801f5de007d6f801f57e007d4f801f4fef00537801f49e007d17801f41e007cf,
  0xf801f9fe007e6f801f97e007e47801f8de007e27801f85e007e07801f7de007de7801f75e007dc3be0140ef804f,
  0x7801fcde007f27801fc5e007f07801fbde007ee39800b4e680457801fb5e007ec7801fade007ea7801fa5e007e8,
  0xf801ff3e007fbf801febe007f97bf014fe007f8f801fdfe007f6f800c4be0055bf800a7fe004ff7801fd5e007f4,
  0x7bc1ea0e0000473099a5ef07b17b09c1def07b07b699a9eda7af7369c19cda7aef802003e007fff801ffbe007fd,
  0x7bc15b1ef07bd7bc15b9ef07bcc0c9ed7ef07b334f9ed2d3a7b27bc1eb5ef07ab7bc1ea4e000057bc1eb1ef07aa,
  0x19b97fa66a5c97bc1eedef07b97bc1edce0000a7bc1ee9ef07b87bc1ed8e000097bc0b5def07bf7bc0b61ef07be,
  0x2d68110e6a7a36d69e85b5a79f5808079ef079e7bc1e71ef079a7808125ef079d7bc1e6def07993cf8f46f3a398,
  0xed69c27b5a7c5fbc0b6bef07c4fbc15c3ef07c32dd8128e6e7a739b9e98e6e7a53d68115e6a7a47d69e89f5a7a0,
  0x7bc1f8def07df7bc1f89ef07de7bc1f85ef07dd7bc1f81ef07dcfbc1f0bef07c1fbc1f01e1000dfd699b3f5a7c6,
  0x7bc1fc9ef07eefbc1f9fef07e5fbc1f9bef07e43820141ef07db7bc1f65ef07d7382013def07da7bc1f61ef07d6,
  0x3d400b5ef07ed7bc1fadef07e93d60115ef07ec7bc1fa9ef07e87bc1fd5ef07f17bc1fd1ef07f07bc1fcdef07ef,
  0x7bc1f35e000517bc1f31ef07ca7bc1f21e1a0297bc1f2def07c97bc1f1ce2203afbc0c4bef029ffbc156fef04ff,
  0xfbc1ff3ef07fafbc1fefef07f9fbc1f57ef07d4fbc1f4fe000537bc1f49ef07d07bc1f39e000527bc1f45ef07cf,
  0xf800e6be005da7e6130db984c279218796106cb783014fef07f8fbc1fdfef07f6fbc2003ef07fefbc1fffef07fd,
  0xbce832bf3a14a7f104c366a4107e008b1f8022b58412a96104a8f9c9326e724c7f9c9a82e7273cf800ee7e005fb,
  0x7c618797006cbf9a9327e6a6a0b9a931ee6a73cfbc0ee7ef039afbc17efef05da7cf85f0f3a1b759b90c866a45c,
  0x7f008b1fc022b5c012a97004a87e785f16764323e686dc67245cbe68329f84130fe6852b6724107f6130dbd84c2,
  0x78123282501017802331e008cb78023282381013802324e008c8380231c0183d238023186600023801800000000,
  0xbc01cde008d37802349e008d13800030e0007038081c0e008d0380233ce028ce3802338e008cd7812331e048cb,
  0xf802363e008d77802359e008d57802350e6800b0bc81cde028d3780a349e028d10c201cde048d37812349e048d1,
  0x3802370e008db3802368e008d9f812363e048d77812359e048d57812350e7000b0bc81cde028d3780a349e028d1,
  0x39e009867803502c00d1e028de7812379e048dd02600d1e028de7802379e008dd11e00c007802f380a370e028db,
  0x7810ed9e045f87810e41e045c67800ed9e005f87800e41e005c6380a390e028e3380a388e028e1380a380e028df,
  0x780a39de028e6780a394af2045f80a307e028ab780a2d5e028b3780a285e0289f780a39de028e6780a394af2045,
  0x3802390e008e0380238ce008df3802388e7a026380238467a035f80a307e028ab780a2d5e028b3780a285e0289f,
  0x3980130e028e938023ace008ea38023a4e008e8781239de048e57812398b08045780239de008e57802398af0045,
  0x7980149e028f178023c5e008f078123bde048ee78123b5e048ec78023bde008ee78023b5e008ec3180138e028eb,
  0x78123d5e048f478123cde048f27990149e028f178123c5e048f0f8023dfe008f678023d5e008f478023cde008f2,
  0x780a3b9e028ecf802307e008ab78022d5e008b37802285e0089f7808ed9e025f87808e41e025c6f8123dfe048f6,
  0x7ce84b566840e780a3d5e028f3780a3d1e028f26dc1048e6c76f7d61025b5840779a1dace6876a780a3bde028ed,
  0x7808ed9e025f87808e41e025c65d8102d36040af8088e3e024b6f80a3dfe028f6f8008e3e004b63ce030df3812d,
  0x7ee1025bb840779c1dace7076a780a3bde028ed780a3b9e028ecf812307e048ab78122d5e048b37812285e0489f,
  0xf80a3dfe028f6f8108e3e044b63e6030df9812d7ce84b567040e780a3d5e028f3780a3d1e028f26f41048e7476f,
  0x38081d024800838081a4e0206838081d023000838081a4e0206838081d02180085f0102d3c040af8088e3e024b6,
  0x38081e0e0207738081d807a07578081ade0207978081ade0207938081e0e0207738081d807a07538081a4e02068,
  0x33001eccc007a78081ade0207978081ade0207938081e0e0207738081d807a07578081ade0207978081ade02079,
  0x38001f8a1806c23601f4eda06e19c002ce0207c36001ecd8007a19a002ce0207c34801ecd2007a198002ce0207c,
  0x26601f4eda06e25201fdf3a07325001fdf3a07338201f8a3006c24e01f4eda06e23a01fdf3a07323801fdf3a073,
  0x430807d8c2048430807d8c2048030806c0c201d23080ece6003d26a01fdf3a07326801fdf3a07338401f8a4806c,
  0x2bc805937a02e2be0100af002b23c817caf20165d080b534202c5d080b534202c18600248c20563b68050ada013,
  0x3b68050ada013430807d8c2048430807d8c2048030806c0c201d23080ece6803d4de80b8b100402c200ac8f205f,
  0x2da00ac8f205f2bc805937a02e2d60100b5002b23c817caf20165d080b534202c5d080b534202c18c00248c2056,
  0x19200248c20563b68050ada013430807d8c2048430807d8c2048030806c0c201d23080ece7003d4de80b8b70040,
  0x4de80b8bd00402f200ac8f205f2bc805937a02e2ee0100bb002b23c817caf20165d080b534202c5d080b534202c,
  0x7810b0cd8000d3000984e782c47800b0cd2000d3000964c0025a39e0b08e022c13800b00e002bf19e002467800a,
  0x3000b400182cf7800b39e002cd3808b30e002cb3800b28e002c93808b20e002c73800b18e002c53010984e7c2c4,
  0x60c0b6be002d960c0b618302d77800b59e002d57800b51e002d37800b49e002d13010b4001c2cf7810b39e042cd,
  0x3800b78e002dd3800b70e002db6120b6be042d96120b618482d77810b59e042d57810b51e042d37810b49e042d1,
  0x3800b9067a0851310161e042e37810b89e042e11300161e002e37800b89e002e119e015c6780563800b80e002df,
  0x7810bb1e042eb7810ba822804f7800bb1e002eb7800ba822004f3800ba4e002e83800b9c6d80833800b98e002e5,
  0x7810bc1e042ef7810bb9e042edf800bdbe002f57800bd1e002f37800bc9e002f17800bc1e002ef7800bb9e002ed,
  0x3800bf8e002fd3800bf0e002fb3800be8e002f93800be001a2f7f810bdbe042f57810bd1e042f37810bc9e042f1,
  0x3800c1ce003062308104e003053800c10e003037810c09e043017810c01e042ff7800c09e003017800c01e002ff,
  0x7800c39e0030d7800c31e0030b2308111e0430a7810c25e043082308111e0030a7800c25e003080860028678037,
  0x7810c440ca3107810c3c3522977810c39e0430d7810c31e0430b2338c4c8ce3127800c440ca3107800c3c352297,
  0x7800c7de0031ef800c77e0031c7800c6de0031a7800c65e003187800c5de003167800c5501a3142338c4c8ce312,
  0xd485b13521ac7800c9de003267800c95e00324bd1090d6803237d008a5f4022a5a00c88e023213a00101e00320,
  0x7810c5de043167810c5501a3140de8cbc37a32e4338cb535621cf800cb3e0032b7a60ca968032978009e50ca328,
  0x7e808a5fa022a5a20c88e023213a20101e043207810c7de0431ef810c77e0431c7810c6de0431a7810c65e04318,
  0xf810cb3e0432b7ac0ca968832978109e50ca3280d485b13521ac7810c9de043267810c95e04324be9090d688323,
  0x78014c4e6a05838014c0e0052f38014b8e0052d38014b0e0052b09e02102780860de8cbc37a32e4338cb535621c,
  0x38014e4e0053838014dce0053638014d481804138014d001801378114cde0453278114c4e6a05878014cde00532,
  0x7801509e005417801501e0053f78014f9e0053d78114f1e0453b78114e9e0405978014f1e0053b78014e9e00059,
  0xf81151be045457811511e045437811509e045417811501e0453f78114f9e0453df80151be005457801511e00543,
  0x7811531e0454b43280b1e0054d7801531e0054b230804c8c20113801528e005493801520e00036380151ce00035,
  0x780155566a3217801551e00553006954007a2f800693b0e005523801544e00550380153ce0054e43280b1e0454d,
  0x43595710d655b7801569e005597801561e005570548c4415229578015588ca4ef781155566a3217811551e04553,
  0x380157460050833603608c20dc43595710d655b7811569e045597811561e045570548c4415229578115588ca4ef,
  0x38001dce0055f5840034ec4260781157860450e5820034ec0260780157860050e3800024ec02573800028ec0258,
  0x781159cec45664d080ac2dc565780159cec05664d080ac2d85653809590e0256301e01d4e005623801584e00560,
  0x78115ade0456a78115a5e04568f8015c5af057078015bdaf056e78015b5af056c78015ade0056a78015a5e00568,
  0x7800e99e0035d78015c9e0803f3c8089cf202281821290a32137f8115c5b0857078115bdb0856e78115b5b0856c,
  0x78015d5e0057438c0af86082bd7be0aa0cf02945be0a9de0057338e05a91521aa23290658ca44c3c909086084cd,
  0x5c00aabe0057f17695f85da57d46d88698d648bf8015f3e0057b78015e9e0057978015e1e005774069221e00576,
  0x39405a91521aa23290658ca44c3e109086104cd7810e99e0435d78115c9e1003f3e0089cf802281841290a32137,
  0x78115e9e0457978115e1e045774069221e0457678115d5e045743920af86102bd7c40aa0d082945c40a9de04573,
  0x3801978e024ec38000f860001c3801974e022f75c60aabe0457f17695f85da57d46d88698d648bf8115f3e0457b,
  0x180808067800438019884600053010994e7c51142680a9e046613000994e7851142680a9e006613801980e0065f,
  0x5499a1e00667301193001c6667811994d8000d30019300186667801994d2000d18600c00186643001904018663,
  0x7811709e0439705499a832a66905499a1e046670de99b08ce66b780178de003c27801709e0039705499a832a669,
  0x3861445e606613981980e6065f39800f866001c3981978e024ec3981974e022f70de99b08ce66b781178de043c2,
  0x19e00c0078664180808061800431819040786633981988400005319099509a02a3871445e64661318099509a02a,
  0x7981709e6039705499a81526680ca99a5e60667319193007c666799199462800d3181930078666798199462000d,
  0xde99b08ce66b799178de643c27991709e6439705499a81526680ca99a5e646670de99b08ce66b798178de603c2,
  0x78119c9e0467124a0111e0067378019c9e0067139e015ce006702180104e0066f38013d4e004f138019b8e0066d,
  0x2500111e6067379819c9e60671386015ce6067039813d4e604f12000104e6066f39819b8e6066d2620111e04673,
  0xf8019e7e0067879819dde6067679819d5e6067478019dde0067678019d5e006742680111e6467379919c9e64671,
  0x7800dd9e003ae78085a9e005e9f8119e7e0467879919dde6467679919d5e6467478119dde0467678119d5e04674,
  0x3d004543520c94328fb1e601377980dd9e0216a7980eb9e605e9bcb091d6204d13ca04543520c94328fb1e00137,
  0x23399ec8ce162f76060f5d8182388011568067a726058149815f3a0011562067a70e058143815fbd1091d6804d1,
  0xbe3091d6284d13e204543520c94328fb1e041377810dd9e043ae78085a9e045e9f8012d3e0023f23399ec8ce162,
  0x3a2011562867a714058145015fbe9091d6884d13e804543520c94328fb1e641377990dd9e0216a7990eb9e645e9,
  0x3b000140d8004f8112d3e0423f23399ec8ce16223399ec8ce162f5e060f57818238a011568867a72c05814b015f,
  0x3011b9c01c64b7811bed58800d3001b9c01864b7801bed52800d3001b80c006e10061900e0002f3801be8e006f9,
  0x7811c0de0470223614400182647801c0de007023809540e007013801c00e006ff3b00be0e006fe3801bf4e006fc,
  0x7810e55e045c41769c250d670804a9c1c3527067801c143527047800f11e005e17800e55e005c4237144001c264,
  0x3801c3ce0070e3801c34e0070c3801c2ce0070a1769c250d670804a9c1c3527067811c143527047810f11e045e1,
  0x361c2c0d870f0361c3441801346200b1e047127811c45e0471044a00b1e007127801c45e007102b0004c8d8056,
  0x7801c51e007134371c410dc7124371c44db002c4361c410d87124361c44d5002c0361c280d870e0361c30600056,
  0x4371c510dc7167811c59e047157811c51e04713c361c5fe007174361c4d0d87154361c510d87167801c59e00715,
  0x4361c0c6005100361bf00d86ff0361bf80d87010361bf40d87000060be0e02550c371c5fe047174371c4d0dc715,
  0x38000100d802f0361be42d86e13800014ec06400361be82d86e04371c08ec42644371c0c6045104361c08ec0264,
  0x4360e550d83c40549c101527064361c1432a7075840034ec464b4371bec2dc6e75820034ec064b4361bec2d86e7,
  0x2339c2037a70943717110dc5e14370e550dc3c40549c101527064371c1432a7072339c2037a70943617110d85e1,
  0x238011060869070c06514301933c909186084cf7800eb5e0037578017ade0059c054831df2011645484d5608321,
  0x380c843581164d484d43520c743616710d837543617ad0d83ad37506ef5d01bb3be064d0e06901be0651e08044,
  0x78117ade0459c054831df8011645484d561032123386788ce718c3608f7e0023d4359c610d619e438133e35c246,
  0x35d06ef5701bb3c4064d0e86901c40651e1004423a011061069071206514481933e109186104cf7810eb5e04375,
  0xc3708f7e0423d4359c610d619e43a133e3bc24603a0c843b81164d484d43520c743716710dc37543717ad0dc3ad,
  0x7802011e008031bc00246f000a7001eb1c007ad6001ea98007ab7802009e008011bc00104c800523386788ce718,
  0x780202de0080a7802025e00808780201de008067001f098007c1f802014d8c00d7001ee9c007bb6001ee18007b9,
  0x309099cef4513f80204be008113080974c2025e3bc142de024887802041e0080f7802039e023147802035e0080c,
  0x41899112626e4580808d07a81d7802071e0081b632a0688ca819632a0608ca8171d0a0583428151d0a050342813,
  0xc6c9ed0a567b586ca097e00824233a08c8ce822233a0848ce8209e8993a3a26eb9e8a07e3a281e18200d107a6e5,
  0x78020b5e0082c44a0160ef005978020ade0082a78020a5e00828780209de00826c3497fb3b23d1834972a3b2399,
  0x78020e1e0083778020d9e00835bbe016be00834f8020cfe0083239a0110e6002c78020c5e0083078020bde0082e,
  0xf802113e008437802109e0084178021000e032178020fde0083e78020f5cc013778020f1e0083b78020e9e00839,
  0x18200e9e0084d7802131e0084b7802129e008496329f388ca7cd7802121e008476329f488ca7d1f80211be00845,
  0xf80215be00855f8021508ce7d3f80214c8ce7d5f80214be00851e34a0028d27ff2b600a1e00850780213de0084e,
  0x3300975ef08103300979ef080f380142def080e7809221e02314f801573e00313f801403e002a0f802163e00857,
  0x4989b91ef081b331099fef0812381144fef08117bc2035ef080b7bc2025ef08077bc2031ef080a7bc2021ef0806,
  0x632a0698ca8181d0a058742814232a0648ca8170d0a0543428131be00d160202341e9b9507a81d4189911ef081c,
  0x7bc200c60000a73c1eb18f07aa7bc200860000473c1eb58f07ab7bc20046000059d0993a74281f8d09bae34281e,
  0xc549ed215282528f9ed7ef082473c1f098f07c1fbc201461000d73c1ee98f07b87bc201060000973c1eed8f07b9,
  0x7bc2105ef083e7bc2101ef083d00c0c85c20137233a08c8ce822233a0848ce820c3297fa0ca5cacd48f46352399,
  0xfbc211bef0844fbc2117ef08437bc20f1ef083a7bc20e1ef08367bc20edef08397bc20ddef08357bc2109ef083f,
  0x7bc21218ca7d27bc21248ca7cd7bc211c8ca7d128e00a063003a7bc2141ef084d7bc213def084c7bc2139ef084b,
  0x41e0161ef082b7bc20a5ef08273800165ef082a7bc20a1ef0826fbc214b8ca800fbc21468ca7ff7bc21298ca7ce,
  0xfbc215fef0855b82016bef0834fbc20cfef08323d60111ef08317bc20bdef082d3d400b1ef08307bc20b9ef082c,
  0x7e008b5f8022e584129d6104a9fbc21508ce7d3fbc214c8ce7d5fbc1573ef0500fbc0c4fef02a0fbc2163ef0856,
  0xa329cf68ca1f73c101296106ca71207714481db7e104c63b20cbc34903f3b2149f800e6fe003b8f801767e005fc,
  0x7f104c70ca40f8d4832f352149fbc0e6fef05d9fbc0ee3ef05fc43590cd3b617d03491743b21b8e329a878ca1f8,
  0x74607715181db43390cc0ca45d4d585f43521b8e349a868d273de3487e28d21f77f008b5fc022e5c0129d7004a9,
  0x75601c9e0090078023fde008fe38001bce0007138023f4e008fc38023ece008fa38023e4e008f838501297006ca,
  0x780241c66800c3802418e009053802410e009033802408660001380240446000376e01c9e0490078123fde048fe,
  0x7802445e00910780243de0090e7802435e0090c780242de0090a7812425e04908781241c67000c7802425e00908,
  0x19e00dc618009f81244fe049127812445e04910781243de0490e7812435e0490c781242de0490af80244fe00912,
  0x781246de0491a781246529a02d780246de0091a780246529a02d3802460e009173802458e009153802450e00416,
  0x1d0a2883428a01d0a2d83428b41d0a2883428a019800cce009213b600c4e00920380247ce0091e3802474e0091c,
  0x781248de049220dea3088ce8ad78017e5e003b77801721e003917802495e00924780248de009221d0a2d83428b4,
  0x2180134e0092a38024a4e00928380249ce009260dea3088ce8ad78117e5e043b77811721e043917812495e04924,
  0x38024bce0092e01e0b04e000dc6600145e0492d78124b1e0492b6480145e0092d78024b1e0092b1860020e00428,
  0x78024e5e0093878124dde0493678124d5e0493478024dde0093678024d5e0093438024cce0093238024c4e00930,
  0x78124f5e0493c78124ede0493a78124e5e04938f802507e0094078024fde0093e78024f5e0093c78024ede0093a,
  0xf802527e00948780251de009467802515e004305a60505e00944780250de00942f812507e0494078124fde0493e,
  0x39a0125e008a378022c5e008af3ce08e86684b57ce04bc3520c4432903535212c7800e49e005c57800ed0490488,
  0x781250de04942f8012e3e0023939b1dc14a0145f8022b3e008bf77605115d814379a1db4e6876c72604f149813b,
  0x432903535212c7810e49e045c57810ed04a8488f812527e04948781251de049467812515e044305ac0505e04944,
  0x75e051157814379c1db4e7076c72c04f14b013b39c0125e048a378122c5e048af3e608e86704b57e604bc3520c4,
  0x20623248188c70062320e003d238026f0e009bb1b00008000000f8112e3e0423939d1dc14b8145f8122b3e048bf,
  0x3802708e009c13802700e029bf38026fce009be207235801c8d578126f40d000b20623580188d578026f40c800b,
  0x780271de009c67802715e009c4780a71de029c6780a715e029c4780a71de029c6780a715e029c4380270ce029c2,
  0xa23300288cb7812725e049c8781271de049c67812715e049c40092363e009ca00823300208cb7802725e009c8,
  0x1980145e029d07802741e009cf03001540c0054380a738e029cd3802738e009cd3802730e009cb00b2363e049ca,
  0x780275d8224303802758e009d53802750e02443380274ce009d23802744e024461990145e029d07812741e049cf,
  0x7802785e009e0780277de009de7802775e009dc780276de009da7812765e049d8781275d8224307802765e009d8,
  0x380110ce00446f81278fe049e27812785e049e0781277de049de7812775e049dc781276de049daf80278fe009e2,
  0x780a775e029db780a771e029da780a775e029db780a771e029da380a758e029d3380a754e029d2380a750e029d1,
  0x780a291e028b02328121e028b2780a291e028b038000140c0032380279ce029e503080c8e009e63802794e009e4,
  0x78127a5e049e8f80a2bbe028c0780171de005fa7800e4de003b578027a9e029e978027a5e009e82328121e028b2,
  0x780a77de029de780a765e029d8780a75d820430f80a2bbe028c0781171de045fa7810e4de043b578127a9e029e9,
  0xb75035e5d40d67be02818c876e5be027de004062320121e008a478022c9e008b0f80a78fe029e2780a785e029e0,
  0xf8012dfe0023bf8022bbe008c0f8092dfe0223b432103135012e4d484b83500c5780971de0239378097e9e023b5,
  0x78122c9e048b0f80a78fe029e2780a785e029e0780a77de029de780a765e029d8780a75d8284305c002888cc771,
  0x4d484b83b00c5780971de0239378097e9e023b5b5d035e5740d67c402818d076e5c4027de044062340121e048a4,
  0x3980028e000823300204cc00805c602888d4771f8112dfe0423bf8122bbe048c0f8092dfe0223b43410313b012e,
  0x59e8055e7a04719e804867a01139e810c2c000a39c0028e100823600204d8008039a0028e080823480204d20080,
  0x19e804867a01139e810c38000a59e8055e7a04759e8055e7a04719e804867a01139e810c32000a59e8055e7a047,
  0x130820c5800082480214120084130820c52000823002140c0084130820c4c000859e8055e7a04759e8055e7a047,
  0x1c8002467a05619e812c67a0573a0813d4c20583a0813d4c20581b0002467a05619e812c67a0572600214180084,
  0x330021ccc00863a0813d4c20583a0813d4c20581e0002467a05619e812c67a0573a0813d4c20583a0813d4c2058,
  0x41f01e5e0406a41e01e5e0006a3b001d4ec006501e01d8e000640620225cc408804a0225cc00883808214e02084,
  0x3808214e02084348021cd200866f00180bb004f4ba016166205f5988179b600602d4013d2e0058598817d66205e,
  0x598817d66205e42501e5e0c06a42401e5e0806a3c801d4f2006502401d8e080640640225d240880320225d20088,
  0x340225d800883808214e02084360021cd800866f60180bc804f4d2016166205f5988179b000602bc013d340058,
  0x2c2013d3a0058598817d66205e42b01e5e1406a42a01e5e1006a3e001d4f8006502a01d8e1006404c0225d84088,
  0x19e00486780113800cd4e003343800ccce003323800cc4e003306de0180b6804f4ea016166205f5988179b18060,
  0x3800cf0e0033b3800ce8e0033939e0074e7801c59f0055e043387810cdde0433659e0055e003387800cdde00336,
  0x7800d15e003447800d0de8002b7810d09e043417810d01e0433f7800d09e003417800d01e0033f3800cf8e0033d,
  0x7810d25e043487810d1de043467810d15e043447810d0de8802bf800d2fe0034a7800d25e003487800d1de00346,
  0x7800d4de003527800d44a3000d3800d40e0034f3800d386d807d3800d34e0034c3860030a1800bf810d2fe0434a,
  0x7800d69e0035928600f4e7803e3800d60e0035739e80f8e003563800d54e003547810d4de043527810d44a4800d,
  0x7d00751f401d35a00d786d807f39e010168035d7d00a8968035c39e8101e0435b7810d69e0435939e8101e0035b,
  0x3800d84e00360fe907cb68c35f7e80751fa01d35a20d786dc07f39f010168835d7e80a8968835cfd107cb68435f,
  0x3c88da4b223687810d9de043663c88da4b223687800d9de0036619881b8e003653800d90e00363198846ce00362,
  0x7810dc1a1c0477800dc9e003717800dc1a180473800dbce0036e3800db4e020813800db0e0036b3800da8e02080,
  0x7e80dd13b83739e58dee39637a19881cce9a3793d00de06823777a60dd96803757d00dd13583737810dc9e04371,
  0x7800e05e003807800dfde0037e7800df5e0037c9e58dee39637a19881cce9a3793e80de06823777ac0dd9688375,
  0xf800e3fe0038e7800e35e0038c7800e2de0038a7800e25e003887800e1de003862dd8e17e003843d68e0cb5a382,
  0xba68e7668239cba30e6fbd439af800e67e003983a68e5ce9a3961a08e5468239403e8e4d6e03921b88e446e2390,
  0x7810e1de043862dd8e17e043843d68e0cb5a3827810e05e043807810dfde0437e7810df5e0437c3a18e7ce8639e,
  0x1a08e5468239403e8e4d6e83921b88e446e2390f810e3fe0438e7810e35e0438c7810e2de0438a7810e25e04388,
  0x380160460003b380160060003c3a18e7ce8639eba68e7668239cba10e6fb7439af810e67e043983a68e5ce9a396,
  0x336046ccd806e5a080ade045867811615e045845a080ade005867801615e0058439e8070e7a01d380160ce00582,
  0x5810035e043c07811629e045895800035e003c07801629e005891800030e003bb180002ce003ba3801620e00587,
  0x3e00748f801d11841304cdc0737c907c560c4c63c80a84f20320182148060003f3c80748f201d11821304cd8073,
  0x3801638e005633801634e0058c380162ce005643808194e020757e107c56144c63e00a84f80320184148060403f,
  0x3001f8e005953801650e0059329881b0e005927811645e04590781163dcdc05f7801645e00590780163dcd805f,
  0x73601c8e8259b2a69668a9a5997811660b3a597242017c33a5967801660b3a59723c017c33a5963360258cd806d,
  0x3e016784fa16a0e6167461059c73701c8e8259b2a69668a9a599adb968236e59f3c816784fa16a0ce167460859c,
  0x780169de005a67801695e000163801690e005a33800b30e005a23801684e000143800b20e00013adb968236e59f,
  0x78016b5e005ac180006ce022f81800068e005ab38016a80182f738016a4e005a8781169de045a67811695e04016,
  0x78016d1e005b359889e5e005b238200a9e005b178016c1e005af78116b901c31478116b5e045ac78016b9018314,
  0x78016e1e005b7f8116dbe045b578116d1e045b359889e5e045b238400a9e045b178116c1e045aff8016dbe005b5,
  0x3b897186685c53a09710e825c32a69708a9a5c1f801703e005bf78016f9e005bd78016f1e005bb78016e9e005b9,
  0xf80175034e5d37801748b425d178017403425cf7801739e005cd7801731e005cbf80172be005c93b897204fa5c7,
  0x78116f9e045bd78116f1e045bb78116e9e045b978116e1e045b76f21768e145d95a3976168e5d7ba2975aab25d5,
  0x7811731e045cbf81172be045c93b897204fa5c73b897186705c53a09710e825c32a69708a9a5c1f811703e045bf,
  0x6da1768e0c5d95a3976168e5d7ba2975aab25d5f81175034e5d37811748b425d178117403425cf7811739e045cd,
  0x78117c5e046807800f1829005e78017c5e0068038019fce0067e198012ce6005738019f4e7801438019f0e78012,
  0x59e0079e006877801a19e0068519e0070e0068419e0068e006833800a40e0028c3801a08e006817810f182a805e,
  0xfcb07db6244ca7ca0578f2819158810e1e8002d7ca0c9df282a63ce0a5162052459f0079e046877811a19e04685,
  0x180012ce0005739819f0e18012fe307db62c4ca7e20578f8819158a10e1e8802d7e20c9df882a63e60a51628524,
  0x3981a08e606817990f19e645f10920179e646807980f19e605f108c0179e6068039819fce6067e39819f4e18014,
  0x5870079e646877991a19e646855860079e606877981a19e606851860070e606843980a40e6028c1860068e60683,
  0x7e80c9cf802947e80a99688524fd107db6844ca7d00578f401915a010e1e2002d7d00c9cf202947d00a99680524,
  0x3860108e0068b3801a28e00689386010ce7a00a3801a20e7a009fe907db68c4ca7e80578fa01915a210e1e2802d,
  0x39e010ce7a00a3981a28e606893981a20e7a0097811a39e0468d7811a30a4800d7801a39e0068d7801a30a3000d,
  0x39e01153506907ca187535068f7991a39e6468d7991a31e1c00d7981a39e6068d7981a31e1800d39e0108e6068b,
  0x38701153b86907e818753b868f39f01153b06907e218753b068ffcb18d735469138601153586907d0187535868f,
  0x1b89a506e2692f801a67e006983269a3849a68d7801a5de0069603e9a546e269403e9a4c6e2692fe318d73b4691,
  0x7981a6de6069a7801a75e0069c7801a6de0069af981a67e606983269a3849a68d7981a5de6069603e9a540fa693,
  0x3e9a546e269403e9a4c6e2692ba698d66826913a19a84e866a03a19a84e866a0f801a7fe0069e7981a75e6069c,
  0x3269a3849a68d7991a5de6469603e9a540fa6931b89a506e2692f811a67e046983269a3849a68d7811a5de04696,
  0x3a19a84e866a0f811a7fe0469e7991a75e6469c7991a6de6469a7811a75e0469c7811a6de0469af991a67e64698,
  0x7801c81e0071f036006c0d801d3801c78e0071d3801c70e0071b3801c68e00719ba698d66826913a19a84e866a0,
  0x3801c9ce007263801c94e007243801c8ce0072223600448d8013437007de047217811c81e0471f436007de00721,
  0x18214886085737c80648f2015d58211898e002c7811ca5e043c77811ca1e045f27801ca5e003c77801ca1e005f2,
  0x7e107d56144c83e00a94f8032618414886105737e00648f8015d58411898e802c7c907d560c4c83c80a94f20326,
  0x7811cb925000d7801cbde006ab7801cb923800d3801cb4e0072c3801a986000413801cace0072a19e802467a00a,
  0x58000350d86ab4361cb90d872f19e80288d80410361ca80d872c19e80240d86a60361cac0d872d7811cbde046ab,
  0x7c918d335c6347d0196df4067a4d61870600044236011033867a3c8187033865b58100350dc6ab4371cb90dc72f,
  0x18000440d87250361c8c0d87277e118d33bc6347e8196dfa067a4ee1870604044237011039867a3e0187039865b,
  0x361c70e0001b43717c90dc3c74371ca10dc72943617c90d83c74361ca10d8729180004c0d87240361c880d8726,
  0x4371c7d0dc7214371c81e0401f4361c7d0d87214361c81e0001f0361c640d871d0361c6ce0001d0361c680d871e,
  0x43a15cd3b832643a14893b82a5c39132335c1f538200b135815d038118835819243815cd35832643814893582a5,
  0x3b89cd04fa7333b89cc84fa7313209cbc8826ab7801cc0a9a696c3b13233bc1f538400b13b815d03a11883b8192,
  0x1b89cc86e2734c361cefe0073b4361cdd0d87394361ce10d873a7801ce9e007397801ce1e00737f801cdbe00735,
  0x3a19cf0e8673d3a698d2ab26345a39cf568e73cc361cd70d87363a69a580826ab4361cc048272f03e9cc40fa733,
  0x7811ce9e047397811ce1e04737f811cdbe047353b89cd04fa7333b89cc84fa7313209cbc8826ab7811cc0a9a696,
  0x3a69a580826ab4371cc048272f03e9cc40fa7331b89cc86e2734c371cefe0473b4371cdd0dc7394371ce10dc73a,
  0x7802179e0085d7802171e0085b7802169e008593a19cf0e8673d3a698d2ab26345a39cf568e73cc371cd70dc736,
  0xbbe00bbe00867f80219be008653be00b4ef802c7802191e008637802189e008617802181e0085f3be00acef802a,
  0x78021c1e0086f78021b9e0086d78021b1e0086b7800f21e0086a7800f25e0086978017c1e008683bc0058ef0015,
  0x78021e9e0087978021e1e0087778021d9e008753bc007cef001ef800f3fe00874f8017ffe0087378021c9e00871,
  0x5841311f0002ef80221be00885f802213e008837802209e008817802201e0087f78021f9e0087d78021f1e0087b,
  0x7802221e008873a08028e820097e00585f8419d58410e96144647e00cb1f802a958415fd6105267e00769f801d9,
  0xf80224ca5400d7802249e008917802241e0088f7802239e0088d38e0030a3800b7802231e0088b7802229e00889,
  0x320a24488288f7802269e008993bc0118ef00474309d1d0c28987b69a9deda8975b69d216da896f802257e00894,
  0x45022917588a37802289f588a1780228175889ff801abbe0089ef801d2be0089d720a2498828907802271e0089b,
  0xf80207fe007c6f80207be007c57802051e007a27802059e007a0780204de007a17802055e0079f3bc0120ef0049,
  0x7bc21bdef086b7e01829f846173ac985d39c6bafa099efe8265cba09c62e826f83bc01293986ca7e018793986cb,
  0x7bc0f21ef03c97bc17c0e000167bc21a9ef08697bc21a0e000157bc21c9ef086e7bc21c5ef086d7bc21c1ef086c,
  0x7bc21d4e0001e7bc2209ef087e7bc2205ef087d7bc2201ef087c7bc21fdef087bfbc0f3fef05fffbc21d3ef0873,
  0x38200a9ef085d7bc216def0859fbc221bef0884fbc2217ef08837bc21e9ef08787bc21d8e0001f7bc21e5ef0877,
  0xfbc219bef086538200b5ef08647bc2189ef086038200b1ef08637bc2185ef085f38200adef085e7bc2171ef085a,
  0x7f00769fc01d95c01311e1002e7f0058570043a7f106757044647f00cb170057f7f00aa5700526b8200bbef0867,
  0x7b69a9d6da748380011d0c28987b6a25d6da896720a248c82891620a24088288f7bc2271ef089a7bc226def0899,
  0x7bc2051ef08137bc1e89ef07a17bc2059ef08157bc1e81ef079ffbc1abbef074afbc227bef089d38001190c2747,
  0x7bc221ce82009fbc207fef081efbc1f1bef07c538001210908a47bc2289ef08a038001256688a379a228566889f,
  0x7bc2249ef08907bc2238e0000c7bc2245ef088f7bc2234e0000b7bc2231ef088a7bc2220e8200a7bc222def0889,
  0x7f018793d86cb7f01828e9a6177f1185d3dc6bafa299eee8a718fa29972e8a6f8fbc2257ef0894fbc224de0400d,
  0x1ef9ab83be74abac9a6268a735c44a2a86ee8a9844a2a26ea8a7321a254886894f80229be008a538001293d86ca,
  0x1b9a2a66e28a7f8019afe00708f801937e006ea42a22bbe008ad59c22b16708abf802083e007a6f802087e007a5,
  0x45e22b97608acfbc22b57608ab321a254886894fbc229bef08a51d79abae9a6980d79d2a682735c3ea2aa0fa8a8,
  0x3802530e0094b380252866000f39e01306c0008fbc2083ef07a6fbc2087ef07a5fbc19afef064dfbc1c23ef06ea,
  0x3802554e00954380254ce009527812545e04950781253de7a04f7802545e00950780253de7a04f3802538e0094d,
  0x780256de0095a79900a5e049597812561e0495779800a5e009597802561e009571b00024e002733980098e00956,
  0x7812574e700287e809e5e0495c781256de0495af802587e00960780257de0095e7802574e680287d009e5e0095c,
  0x78025a5e0096811e01a4078068380259ce009663802594e00964380258ce00962f812587e04960781257de0495e,
  0x38025c0e0096f38025b8e0096d38025b0e0096b38005a0e0016402a01ade0496a78125a5e0496802401ade0096a,
  0x19a10a86684583ce0c346685573ce0a2066816a78125d1e0497378125c9e0497178025d1e0097378025c9e00971,
  0x7e707b66704b03e60559f9819a19c10a86704583e60c346705573e60a2067016a7cf07b66684b03ce0559f3819a,
  0x78125ece7000978025f5e0097c78025ece6800938025e8e0097938025e0e0097738025d867a00738025d4660006,
  0x7801745e005cf780225de0089611800e0e0098319800e4e009823802604e0098038025fce0097e78125f5e0497c,
  0xfd61763b585d77d61dddb587747d61dd5b5877219800e8e6884d79a1f74e687dc7811745e045cf781225de04896,
  0x780261de009867802615e00984fee1763bb85d77ee1dddbb87747ee1dd5bb877219900e8e7084d79c1f74e707dc,
  0x780165de005967801a49e007327802645e00990780263de0098ef802637e0098c780262de0098a7802625e00988,
  0x39d2158e747e4f80266fe0099a7802665e00998780265de009967802655e00994780264de00992f80174fe008a7,
  0xf812637e0498c781262de0498a7812625e04988781261de049867812615e04984f801683e0059f6f41dedbd0779,
  0x7812655e04994781264de04992f81174fe048a7781165de045967811a49e047327812645e04990781263de0498e,
  0x38027b0e009ebf811683e0459f6dc1dedb7077939b2158e6c7e4f81266fe0499a7812665e04998781265de04996,
  0x63100a1e049f378127c9e049f163000a1e009f378027c9e009f123000948c002738027c0e009ef38027b8e009ed,
  0x78127ede049fa78027f5e009fc78027ede009fa38027e4e009f838027dce009f638027d4e009f403000380c0010,
  0x78127f88d0029f80281be00a057802811e00a037802809e00a017802801e009ff78027f88c802978127f5e049fc,
  0x38026b4e003f83802820e00a07030001c0c0008f81281be04a057812811e04a037812809e04a017812801e049ff,
  0x19e80e4e009a31b6a608e009a278126d9e049b778128248d000a78026d9e009b778028248c800a38026b8e009ac,
  0x6321f848c87e03a0811de043837812261e043823a0811de003837802261e0038219800206c000f380282ce00a0a,
  0xe81dcce043fc1e200a08d08506341f848d07e09d00e7e34039e1d01dd87407780d01dcce003fc1ca00a08c8850,
  0x780284de00a123800394e00a113802840e00a0f3800384e00a0e3802834e00a0c9e80e7e3a039e1e81dd87a0778,
  0x380286ce00a1a3802864e001113802860e00a173802858e001107812855e04a14781284de04a127802855e00a14,
  0x321169350199032156435030e03213e03502897812879e04a1d781287101c12a7802879e00a1d780287101812a,
  0x83412c93b41ee59885043b015703411693b019903415643b030e03413e03b028983212c93541ee5988504350157,
  0x78028a5e00a28780289de00a26f8026e7e00a2578026c5e009b07802891e00a237802889e00a217802881e00a1f,
  0x7801a4de003697801cc5e0036878028c5e00a301b8a641e009a6f8028bfe00a2e78028b5e00a2c78028ade00a2a,
  0x7812891e04a237812889e04a217812881e04a1f0f61de83d877cf800defe0037a23521608d47e6f8022a3e00385,
  0xf8128bfe04a2e78128b5e04a2c78128ade04a2a78128a5e04a28781289de04a26f8126e7e04a2578126c5e049b0,
  0xf810defe0437a23321608cc7e6f8122a3e043857811a4de043697811cc5e0436878128c5e04a301b8a641e049a6,
  0x7802931e00a4b7802928e8000438029248d8a463802920e00a47380291866008d19e00040000000de1de837877c,
  0x7802075e007ae1300014e0003138080c4ed88da030279c6d89201b6a4806d88d97812931e04a4b7812928e88004,
  0x7a01df9e8077d6c81df56600cc730808de027af780a075e027ae731008de047af7812075e047ae730008de007af,
  0x3802938e00a4dfa21e02e8877f7a21df9e8877d6e01df56640cc730808de027af780a075e027aefa01e02e8077f,
  0x79f0091e02a527812949e04a5179e0091e02a527802949e00a5139e0088e78021380a940e02a4f3802940e00a4f,
  0x7812969e04a597802971e00a5b7802969e00a593802960e00a573802958e00a553802950e00a5319e0060678017,
  0x780a974e88023f80a997e02a64780a98de02a62780a985e02a60780a97de02a5e780a974e800237812971e04a5b,
  0x380a95ce02a53380a95867a018380a95467a017f80a997e02a64780a98de02a62780a985e02a60780a97de02a5e,
  0x20029a4000a68380299ce00a66781297de04a5d7812978e82023780297de00a5d7802978e82023380a960e02a54,
  0x3a618546806b778129b5e04a6c78129ade04a6a78029b5e00a6c78029ade00a6a11803ec802a6919803fce02a67,
  0x7809909e026e31990404e9a6153ac18546886b7ba618ba6806d078099a1e027047809909e026e31980404e9a615,
  0xf802997e00a64780298de00a627802985e00a60780a971e02a5b780a969e02a59bac18ba6886d078099a1e02704,
  0x78019a1e006427801c11e006e3f8029c7e00a700b829300e0a4a78029bde00a6e780a9b5e02a6b780a9b1e02a6a,
  0x780a969e02a596f51e01bd477ff80a097e027b2ba698ba6826d0f802097e007b203e27a86e09241b8a4906e08dd,
  0x78129bde04a6e780a9b5e02a6b780a9b1e02a6af812997e04a64781298de04a627812985e04a60780a971e02a5b,
  0xf812097e047b204427a86e89241b8a4906e88dd78119a1e046427811c11e046e3f8129c7e04a700ba29300e8a4a,
  0x1b681086da0413b68050eda0131b681086da0413b68050eda0136dd1e01b7477ff80a097e027b2ba698ba6826d0,
  0x2401dce680095b68119eda0165b68119eda01601e01e0e0006601e01dce600091b681086da0413b68050eda013,
  0x5b68119eda0165b68119eda01602a01e0e1006602a01dce700095b68119eda0165b68119eda01602401e0e08066,
  0x3300210cc0085030804c0c201423081048c2042030804c0c201423081048c2042030804c0c201423081048c2042,
  0x2f40164bc80502be0164af00500480020e0808a3480210d200852ee0164bb00502d60164b500500300020e0008a,
  0x43080598c2046198002447807718001984780782dc0164b680502c40164b080500600020e1008a3600210d80085,
  0x2401ad47806b7b00224d2008936c0140db80593540140d580593b00214ec008418002282c000843080598c2046,
  0x43080598c204643080598c204619a0024490077182019849007875801840a806b51f01adec40893600225dc0061,
  0x36102253c006101e01ad49006b7c80224cc00893720140dd005933c0140cf80593c80214f200841820228320008,
  0x184022838000843080598c204643080598c204619c00244a807718401984a807874001840ac06b52501adf24089,
  0x52b01adf84089349022536006101f01ad4a806b7e00224cc408935a0140d700593420140d100593e00214f80084,
  0x7d00a916803a77d00c7d6803a623080f0e003a53800e90e003a323080ece003a23800e84e003a04c0018409406b,
  0x7a60eb96803ad3800eb0e003ab3800ea80c20823800ea4e003a839e010c01a00a7e80a916883a77e80c7d6883a6,
  0x88edc0223b628e8ed56e03b47800ecde003b27800ec5e780477e80ec13b83af7ac0eb96883ad7d00ec13583af,
  0x3800e946da03cedd0ee6e843b80088edc0223b628e8ed56e83b47810ecde043b27810ec5e7c047ef50ee6e8c3b8,
  0x7a20e99da031f7a20e9dda02a47a00e99d4031f7a00e9dd402a43800e80e003a13800e886da03b3800e8ce003a4,
  0x13c87604f21d73d00efc0ca3be13c87604f21d7306003081800b3800ef4e003bc39e0eece783ba3000d40c0034f,
  0x79f0f01c043538328f164f21f40328f100ca3c313c8f086da03f20c0035e003c179e0f01c003533e80efc0ca3be,
  0x3800ea0e003a93b68208e003aa3800eace003ac8328f164f21f40328f100ca3c313c8f086da03f2120035e043c1,
  0x3800ef0e003bd206002cc1800c7a20eb5ab03ae46e0ebdda03b07a00eb5a983ae4560ebdd403b039e8028e78043,
  0x79e0f1da603c67be875defa1d85b88ef8da03bf7be875defa1d85b88ef8d403bf3000d3cc0035039e0ee8e783bb,
  0x7810f2de043ca19f0f2467c3c879f0f1da643c62338f388ce3cd4860055e003cc7800f2de003ca19e0f246783c8,
  0xda30ee3dd43b97b80ed109a3b55a08ed96823b739e011ce003b13800ec8e003b32338f388ce3cd4870055e043cc,
  0x2980f18e783c759e0f216783c9fbe87d36e23c523080fdefa3c25b88f0d6e23c43000d4ce783c03800f04c3000d,
  0x3810ec8e043b33810f47e003d13810f43e003d019f0f3f6783cfbb98f36ee63ce3800f28e003cb3800f30218015,
  0x5b88f0d6e23c43010d4ce7c3c03810f04c4800dda10ee3d743b97ba0ed109a3b55a08ed96823b739f011ce043b1,
  0xbb98f36ee63ce3810f28e043cb3810f3021c0152990f18e7c3c759f0f2167c3c9fbe87d36e23c523080fdefa3c2,
  0x180161ce005dc3b601b8e005db3b00d38e0000c19801f4e0000b3800f47e043d13800f43e043d019e0f3f67c3cf,
  0x380177ce005de38017740185501b680686da01b03c93000f24bf7e007588ca1d503c93000f24bf7c807588ca1d5,
  0x3c978c0f25e223297846e202a384147ce105723600a8cd8031e382147ce085723480a8cd2031e38017800184ec,
  0x5811625e045e47b10d49e0400d03c978c0f25e223297846e202a84293168d21f35801625e005e47b00d49e0000d,
  0x7b88755d201d66be92fdafa4c0380002c66007d3800030ec034e380176ced806e380177060058784293168d21f3,
  0x34817a8a305e91b6819046207638017a0e005e7380179860004138017946000427b88755d801d66be92fdafa4c0,
  0x58017c8af001678617c4e005f07360179e005ef78017b9e005ed06617b0e105eb36017a8a485e904e17b0e085eb,
  0x613b0e005e043597d10d65f358117c8b0801678717c4e045f07370179e045ef78117b9e045ed43597d10d65f3,
  0x3e00c78f802a318415c861051f3c80c78f202a318215c860851f230806c8c201a0061540e005dd3801778e005df,
  0x18417ac3985ec38c17a4f205ea18217ac3385ec1800108e005e51800104e005e6380179ce005e828081d88c2064,
  0x78117d9e045f538517f1bc85fb38e97e88225f940612208225f85800119e005f778017d9e005f539217a4f805ea,
  0x380179060058943280a9ee25e16be9789afa5e338317f1b685fb38e97e88225f940712208225f85810119e045f7,
  0xdbb97cf6ee5f478017c0e185f13bc00586005f238017b4e005ee38017bccd805efba87cfb124c53800034ec0352,
  0x38117fbe005fe38117f7e005fd77217ed6145fc7a097e00184887a097e549a5fa38017d4e005f638017dc600046,
  0x38117bccdc05efba87cfb124c53810034ec4352381179060458943280a9ee25e16be9789afa5e3f8017fce045ff,
  0x7a097e549a5fa38117d4e045f638117dc604046dbb97cf6ee5f478117c0e1c5f13c200586045f238117b4e045ee,
  0x38600f8e7803e3801a88e7803cf8117fce005ff38017fbe045fe38017f7e045fd75a17ed60c5fc7a097e001c488,
  0x3801a908c200a7e80aa1e285237620c95d882a87d00aa1e2052374a0c95d282a838600f0e606a23981a8ce006a3,
  0x78a10dce284607620580d8819378810dce2046074a0580d281933181a280786a63801a948c200931e0108878041,
  0x89a9c02259722a0118a3a36923393248ce1f87801aa9e006a97801aa1e780490089a9c0225972240118a3a369,
  0x39e00f0e006a239e00f8e1803e3801a8ce606a33981a88e1803c23393248ce1f87811aa9e046a97811aa1e7c049,
  0x30601088180413981a948c20093981a908c200a7e20aa1f8832558a148dda02a87ca0aa1f28325588148dd402a8,
  0x89a9c830046008965ca3a3697a210dce884607680580da01937a010dce804607500580d401933001a280186a6,
  0x7991aa9e646a97991aa1e1c0490089a9c848046008965ca3a36923393248ce1f87981aa9e606a97981aa1e18049,
  0x3ca064df2816018811816204371b68028e006a421e0104c780421b68024e006a501e1a98c6068a23393248ce1f8,
  0x1a011816804371b68028e606a41b68024e606a52060104c180420061a98c0068a3e2064df8816018a1181628437,
  0x5860035e606ac41e1aadc6068e20c0035e006ac4061aadc0068e3e8064dfa01601a211816884373d0064df40160,
  0x5a0965d6826a7c551ab7d2c6375870035e646ac41f1aadc6468e2120035e046ac4071aadc0468ec6d1ab7d8c637,
  0x3981aa4e606aa4268da568259730c01196826a7bb987e2ee64c939e0124e006a83801aa4e006aa4268da4c90046,
  0xbe318de3b46ad3181a380786ab3981ab061800d3001a380186ab3801ab0c3000dbb987e2ee64c93860124e606a8,
  0x39f0124e046a83811aa4e046aa4268da4ca80465a0965d6826a73811abfe006af1871abb6186ae19f1abb6786ae,
  0x3811ab0c4800dbb987e2ee64c93870124e646a83991aa4e646aa4268da568259731201196826a7bb987e2ee64c9,
  0x3801abfe046af1861abb61c6ae19e1abb67c6aebcb18de3546ad3191a3807c6ab3991ab061c00d3011a3801c6ab,
  0x7600650d8015f7821184e084367480650d2015f0308024ec06893801cfc2d872d0308028ec068b3801cf82d872c,
  0x38214853582a73480a9cd203243801d0c0d87413801d0860003b3801d04e0074023600ec60003d7841184e10436,
  0x435931d0d61f7008965802274828e8da0a3a7477801d19e007457801d118d804838414853b82a73600a9cd80324,
  0xb61cb4e0073f3b01a24eda009435931d0d61f7008965802274828e8da0a3a7477811d19e047457811d118dc048,
  0x3001cb4c0072c3e0057df8019418410d96104613c8057df2019418210d96084610b61cb0e0073e3b01a2ceda00a,
  0x3a11843b819443a10d93b815f038118435819443810d935815f3b68024eda00a0361cfc0d873e0061a2401868b,
  0x4140035e047494071a35c0472fc6f18d9d846364b61cbd0d87497b01a35e0000d40e0035e007494061a35c0072f,
  0x18000f48d803b3801d00e0074118000ece007420361d04e00743c5718d9d246364b71cbd0dc7497b11a35e0400d,
  0x61a2c0186890361cf80d873f03080280c20093e00c90f802a746e0a9c6105213c80c90f202a74560a9c608521,
  0x38e9d1c82274838e8da082259646e057d8e843606e06508e8461456057d8e043605606508e04613001cb0c0072d,
  0x58101210dc7454371d110dc74638e9d1c82274838e8da082259623387dc8ce4c758001210d87454361d110d8746,
  0x3801d2543800ddbb87df6ee4c74269d1d09a3685a09d216825962360120e007443801d14e0074623387dc8ce4c7,
  0x361d146000487a0965949a3687a09d2149a7473e118da3bc6363800034ec068d0361d242d872f3001cbc01868d,
  0x2370120e047443811d14e04746f801d28e0474a3811d2fe0074b0371d2b0d874abb9931eee61f70361d180d8744,
  0x3810034ec468d0371d242dc72f3011cbc01c68d3811d2545000ddbb87df6ee4c74269d1d09a3685a09d21682596,
  0x361d2b0dc74abb9931eee61f70371d180dc7440371d146040487a0965949a3687a09d2149a7473c918da35c636,
  0x45022c17588af6069a5181a5d14069cd101a5cf7809a55e023836809ccda02382f811d28e0074a3801d2fe0474b,
  0x78022e1e008b73bc0100ef003f784130de104c27600771d801db78022d9f588b578022d17588b355022c9f588b1,
  0x7600cadd802aa38000fdef08b77bc22e5ef08bb3800101ef08b87bc22e9ef08bc78022f1e008bb78022e9e008b9,
  0x73c22318f088a78022f48ca00a7802069e008197801e91e007a37802061e008173bc0114ef00447f00aa9e10525,
  0x28fa2aaa3a385f80208fe007a7f802089ef404ae3490e68d2463e34858a8d219e73c222d8f088978022f88ca009,
  0x5188e094627334188e0d06269579e973de7a73459e974567a694f8023097608c145e23017608bfc08a2a60225d3,
  0x7002231c0088b7e0076df801dc58413096104c35d622bd1408b07d622c55408b25d622cde008b47d622d5e008b6,
  0x3800111ef08177bc1e8def08193800115ef08187bc1e91ef081a3b88028ee20097bc22f5ef08be6002229800889,
  0x7bc231060000c30e003083800b7802311e008c3600224180088f7002249c00891fb8867bee2463bb8858aee2439,
  0x2150037e008c5e002253c008957f1186119c6bb760182dd8461873c22458f088f7bc230c60000b73c22498f0890,
  0x78022dde008b878022e5e008ba78022ede008bcf801c27e006ebf8019b3e0064efca9d2a0d8736eca9abacc0699,
  0x7e00aa9f8032b5841495dc02aa7bc22f1ef08ba7bc22e0e000407bc22edef08b97bc22dce0003f3bc00fcef0040,
  0x7bc2060e000457bc2065ef07a37bc205ce00044700222dc0088c600222580088a7bc22f9ef08bd23280248ca00a,
  0x6069a5101a7347809a55a02733606974501a5cf7808e0da02382e3290e78ca162a32918e8ca19e7bc2069ef07a4,
  0x80a974ea523857c0130df004c27700771dc01db7bc22d9ef08b452422c90908b079a22d56688b379a22c56688af,
  0x7801e8de007a47802065e0081afbc208fef07a7fbc2089e0404afbc23090a88c059c23056708bfc0aa2a4a568aa,
  0xfba918eeea4393b88029e008bd63c2229cf088c3b88025e008be63c2225cf088b3bc0110ef0045780205de00818,
  0x180002def08c363c223dcf08917002245c00892600223d800890780230de008c420e002cc3800cfba867aeea162,
  0x79e973d67a5d15189ccd06269579e9cd167a6947e11861f8060b4e71aeddc46181800031ef08c463c2241cf0892,
  0x7f0076dfc01dc5c013097004c359a22bde688b159a22cde688b542422c14908b27bc22d1ef08b65188e09062383,
  0x7801e9de008235810037ef08c5e3c2253cf0895fbc1c27ef066cfbc1bafef064efe29d2bb8a6ae80e1cdac20699,
  0x70022558008947802314c5400d7d822fd5788c07d82305e008c2c268e1609e8aada0974e6828a93bd0129e00822,
  0x52a2301ef08c2c2c8e1768a5d382da2aa68a8a97801939e0066c7801bade007093301a667426ae0361cda34274a,
  0x7bc1939ef06eb7bc19b1ef07093081a640387369e89aba3a274a3810129ef08227bc1e9def082379c22fde708c1,
  0x3ce0c2c6685583802684e009a0380267ce0099e3802674660037380267066003573c22558f08947bc231460400d,
  0x31e013887804d206a60401a9803802694e009a4380a68ca029a23e60a286704f63e60c2c6705583ce0a286684f6,
  0x78026a0e6803a224014002298f780269ca3a9a679c1f7ce707de79c2130e7084b79a1f7ce687de79a2130e6884b,
  0x39b1f94e6c85578126a9e049a978126a0e7003a22a014002298f781269ca3a9a639d1f94e7485578026a9e009a9,
  0x39c13d8d9828a39a1560d3830b39a13d8d3828a19800d4e0099c19800dce0099d3802678e0099f3802680e009a1,
  0x39a10a4e6845934e0561d3819c10626b80189ad10626b00183f838026ac660007380019c66000839c1560d9830b,
  0xb9c12bdd9c1ef78026d5e009b478026cde009b200c26c40309b078026bd60006a39c10a4e704593660561d9819c,
  0x39ea60067a98121e0134c7804eb9a12bdd3c1ef78126d5e049b478126cde049b201226c40489b078126bd60406a,
  0x626b44189ae19c212d67084c19c1f796707df19a212d66884c19a1f796687df118a6880629a33802690e009a5,
  0x7e60670f9815819c11646704297ce0670f3815819a11646684291980020e00067198001ce009ab0060fe04189ac,
  0x39c0029e049b840726dd41c9b6e6e17d3db85f37801d21e006a77801cd1e0069439a0029e009b840626dd4189b6,
  0x19a00e8e009a838026a4e009aa426a698e009a75a0a63cc90050e5617d3d585f37811d21e046a77811cd1e04694,
  0x38026e066800a3e707bc6704af38026c8e009b338026d0e009b518001a8e009af10c26c04309b159d21556747e5,
  0x38126ebe009ba38122a7e008a901226e64309b97ee17cdbb85f43801a50e007343801a9ce0074810626d80189b7,
  0x18101a8e049af11226c04489b159b215566c7e519c00e8e049a838126a4e049aa426a698e049a75a0a63cca8050,
  0x3811a50e047343811a9ce0474810726d801c9b738126e067000a3cf07bc6684af38126c8e049b338126d0e049b5,
  0x6a60c01a9a41b0803ce00a33280a828e00a3238026ebe049ba38022a7e048a900c26e64489b97d617cdb585f4,
  0x38028d4e00a3403000d8e6000a6341f8c8d07e2634213c8d084e6321f8c8c87e2632213c8c884e03080e081a9a5,
  0x78028e566002803413dc3b028b03415683b030c03213dc35028b032156835030c38028e0e00a3738028d8e003ea,
  0x28ea8c1e04a3c78128ede04a3a78128e56640282351f9c8d4857008a6440229a728ea8c1e00a3c78028ede00a3a,
  0x321f890c87e338028c8462a0a38028cc8da00f39ea690e7a98319ea694cda0382331f9c8cc857008a6440229a7,
  0x3000186da00738028f8e00a3d00625dc01897920625e081897a03421390d084f0341f890d07e303221390c884f,
  0x7801a55ee20462320025e00a3f40625f181897d034116d3b019b03410ac3b0159032116d35019b03210ac350159,
  0x8500f3a5403cd7811ccde047477811a55ee20462340025e04a3f40725f181c97d8680f3a5a03cd7801ccde00747,
  0x6c0a2c8d04f70540c308c855a0540a2c8c84f739800280c003638028d0e00a353800fa8e00a3638028dce00a38,
  0x5405648c842b454066c8c845b20625e881897800625e401897738028f4e00a3e030801c0c000606c0c308d055a,
  0x46d07c28d04b178004a9e00a44780290de00a42008261c0209867802905e00a4006c05648d042b46c066c8d045b,
  0x19800a0e00a3938028e8e00a3b45507c28c84b178104a9e04a44781290de04a4200a261c0289867812905e04a40,
  0x2328118e006953801d1ce0073320625f401897c38028fc0c8009435215d0d47e738028f109aa305a0a69d682991,
  0xa263682098d03412c43b41f03802908e00a433802910e0012a3802900e00a4120826188209871e80f343a03ce,
  0x433215d0cc7e738128f109aa305a0a69d68299119900a0e04a3938128e8e04a3b38122abe008aa3812917e00a45,
  0x3812900e04a4120a26188289871d00f343403ce2328118e046953811d1ce0473320725f401c97c38128fc0d0009,
  0x19ea370eda03338022abe048aa3802917e04a45008263682898d03212c43541f03812908e04a433812910e0412a,
  0x1a2206c6887b05a220716887b11a0206c6807b05a020716807b11b624700c09e539ea36ce7a9213b62474eda032,
  0x3ac18113526143a618506806b83a6181135261411e000c07800238029dce00a7638029d4e00a7438029cce00a72,
  0x78129e5e04a787cb9b3d35662f7801c19e006e578019a8cc80343a00015e00a7a78029e5e00a783ac18506886b8,
  0x3080c8ed891d006a48401a8db03027946d891c7cb9b3d35662f7811c19e046e578119a8cd00343a20015e04a7a,
  0x38029ec0c20191b680802180047a21ec5e8881c3a21ec0e8881b7a01ec5e8081c3a01ec0e8081b03080cc81a8dc,
  0x7802a016da0233ac190c6886e23ac199c6887053a6190c6806e23a6199c68070538029fce00a7e38029f4e00a7c,
  0x4427a46e89227812a09e04a817812a016da0233a31ecce8c824008a4940228de03e27a46e09227802a09e00a81,
  0x3a01ae0a9861438029c8e00a7338029d0e00a7538029d8e00a7701e00084780033a11ecce84824008a4940228de,
  0x8600108c20203b68064e00a7b38029f0e00a7d38029f8e00a7f3d69850ab06043a21ae0ab06143d69850a98604,
  0x7802a1de00a866860091e00a857802a11e00a833a21c14ab06673a21b88ab06433a01c14a986673a01b88a98643,
  0xba01b3ea9862f7812a25e04a887812a1de04a866870091e04a857812a11e04a83ba21b3eab062f7802a25e00a88,
  0x630808ce00a803802a04e00a82fd798bf3466cf13200d0e0066a3801b94e0070638029e0e00a7938029e8680005,
  0x3802a18e00a873802a20e00a893802a0ce00a843802a14a180245a3209168c7b33b824884f89e95a0a379682925,
  0x3811b94e0470638129e0e04a7938129e86880053811ed3e007b43812a2fe00a8b3812a2be00a8a3ac18bc6886cf,
  0x5a120916847b33ba24885109e95a0a379682925630808ce04a803812a04e04a82fd798bf3466cf13400d0e0466a,
  0x3802a2fe04a8b3802a2be04a8a3a618bc6806cf3812a18e04a873812a20e04a893812a0ce04a843812a14a1c024,
  0x3c18140f06167be18588c86b93062924e00a8c01e29180c000138629186d80011b002340000003801ed3e047b4,
  0x7809c1de026e403000c067891f19ea47c0609e603000bce7891e39ea4784609e404218141086167c418588d06b9,
  0x7062931e00a8d7862928ee000478019a5e006447801c1de006e478099a5e026447809c1de026e478099a5e02644,
  0x3802a30c18a4983c18c28c86d17072931e04a8d7872928ee800478119a5e046447811c1de046e484218c28d06d1,
  0x341ae5b1061614218585086050321ae5af861613c18584f060500000006c008d1b60004e18a460300004078a46,
  0x3809910e026693809b90e027073809910e026692802790e7a91e380279867a91f0062478ed802f206247ced8030,
  0x4191c1d064669fba1b47b106302320011078a4a4182a35278a4c4181b910606444181c1d0606693809b90e02707,
  0x39e24780c002f018279881a91f19e247c0c0030fb81b47af8630234001107ca4a4192a3527ca4c4191b91064644,
  0x206a47ce009e6006a478a009e44189b9106270741899110626694189b910627074189911062669118279001a91e,
  0x8a48ca389e801899a40626440189c1c0626e401899a40626440189c1c0626e43b600c081891f3b600bc01891e,
  0x5a2248c8d00347ba00d0028923008a48ca509e83819ed7e027b542627a08229235a0248c8c80347b800d0020923,
  0x341b445086301b80010e18a4a3802a34c18a4c3801b90e007073801910e006693819ed7e027b542c27a0822923,
  0x38e27a1682923208248d6e00347c418c16e86d109e2930060a8d01e29280c800401819a406070701819100606e4,
  0x3811910e0466906c29c6350a71c181ed40647b53811ed7e007b5c189ed40667b503200d1e809237a0a48d4989e8,
  0x1f29280d000401919a406470701919100646e40321b444f06301ba0010e1ca4a3812a34c1ca4c3811b90e04707,
  0xc189ed40667b503400d1e889237a0a48d4b09e839427a168292320a248d6e80347be18c16e06d109f2930064a8d,
  0x5429c63b0a71c191ed40607b53801ed7e047b5]

/-- packed form of `ceL5` -/
private noncomputable def ceT5 : ℕ := jn 364 ceL5

/-- a pair of orbits, a permutation and signs for each class -/
private def clL5 : Blocks := [
  0x800804002003c0004d8000360002780001e0006600009800006000086000018001800002000010000000000,
  0xa00800802029e0808782009e080078201180802602001808022020008080a18200860808182000608060020,
  0x801001002023e0800f82023c0800f0201380800e0202360804d8200360804c820032080cc0201300808c020,
  0x32100cc0401301008c0400301000804021e1000784011810026040018100220402861002184033608460040,
  0x8180a1860086180818600001801004023e1000f84023c1000f0401381000e0403361004d8400361004c840,
  0x20084af841180280200a0100280100800882000306220620001880180200400800401808f86003e18022060,
  0x30020c6d8413860840008328e2880e1001802086186211e498219200300840d900098280060a0089280024a0,
  0x19a108c1884398108260422b61048d84120e2886c0c20b63882c0c20b0084400821b8104d582110020c81863,
  0x180084a0021080084c0021100084ed84200c104668213980846602110610401841000208ec04200010480041,
  0x8e0848382100e084620210880844202100808461821086084c18211060840182118208420821102084e0021,
  0x120084e782129e084c782119e0842782111e0842682101a084a60210980848602101808424021010084a3821,
  0x2b60844d8210b60840d8210a80840a0212a608429821226084098212a4084890210a4084090211a008428021,
  0x35008454021250084140210c0084100212be0848f8210be0840f8212bc0842f02103c0844e0210b80840e021,
  0x82104408413801040d8e6280104200413001044004125e08417821158084160211560841582115208414821,
  0x20e1040384128c1042304120c1046204108810442041008104e18413b041c61841086104c18412b041c60841,
  0x21e1046784109e1044784101e1044684109a10406841318104a6041098104860410901040404128e10423841,
  0x2301042c0410301042a041028104a98410a61048984122410429041024104680410a010448041020104c7841,
  0x3c1044e0410b81040e0413b6104cd8411361042d8410361046c8411321042c841032104cc04123641c0d907,
  0x34a1045284124a104128413481042f842248104120410c01041004123e1042f84103e104af04123c1042f041,
  0x56104d504125410455041054104300a3028290d404104a38c94041050104d384128028ce18a414c10413041,
  0x2184e0061180184a00612001849784105e1049704105c1049684105a10456041058104d584125610455841,
  0x8e1848386100e184a306108c184830611881842206110818402061286184618610861848186118218420861,
  0x22418429061024184680610a0184480c20201844790621e1846786109e1840790601e184e34a5010184a3861,
  0x25a184168610c01841006123e1842f86103e184af06123c1842f06103c1842a061028184a98610a618489861,
  0x8620481881106204018811822048f062102204e0081180204878623002044008125e1841786125c18417061,
  0x18204a34a5010204a388108e2048388100e204a308108c2048308100c2046208108820442081008204a1881,
  0xa82040a0812a620429881226204098811a02044808111a2042688101a204c6081118204a608109820486081,
  0x280284200a1300284400a10582049686204c20430081040204890620b82040e0811b22044c8810b22040c881,
  0x20e208c18a1206284418a100628460ca108328440ca1582284608a1482284208a1502284408a1380284600a1,
  0x60c284830a140c284624a1089284424a10092846206308e20c6088308c211420a1408284420a100828402062,
  0x8f28483ca100f284a38a328c291a30a440e284838a100e284a34a108d284834a100d285a30a128c285230a1,
  0x1a284c60a1118284a60a1098284860a1018285a4ca5293295044a1011284a3ca328d291040a1010284a3ca1,
  0xa1284484a15a0285280a1520284680a10a0284480a111b28426ca101b285468a111a285268a109a285068a1,
  0x4282842a0a1028284a9ca10a728489ca1027285a98a14a6285898a1426284a98a10a6284898a1026284684a1,
  0x382846cca11332842cca10332856c8a15322846c8a11322852c8a14322842c8a1032284040620102092a0a1,
  0x5e38c560c305c390148c405c39d100a105e398560c60b328c46ca401b2914e0a14b82850e0a11382842e0a1,
  0x300304400c1200304000c10c018c3008304c20c0a08454d284534a144d284134a154c284530a144c284130a1,
  0x20c304620c1088304420c1008304e18c1286304618c1086304c18c1206304208c1102304008c1280304200c1,
  0x19a304468c109a304e60c1198304c60c1298304260c1090304040c128e304238c120e304038c128c304230c1,
  0x2a6304298c1226304890c10a4304090c1356384280c1120304080c131e304878c1286418278c111e304078c1,
  0x1b63044d8c10b6304819031b23044c8c10b23040c8c13303046c0c11303048c0c10b03040c0c10a83040a0c1,
  0x1283148f8c10be3040f8c12bc3048f0c10bc3040f0c11b83044e0c10b83040e0c13b6304cd8c12b6304c1903,
  0x20c208d38c124e304538c104e304530c104c304d28c114a304928c104a304d20c1148304920c10483040b8e5,
  0x100385130a304d291534a225a304168c11a1294284a55a0289480a2354304950c1154304150c100d28800862,
  0x8e310420e10083846c102286384618e10863842c102206384418e10063848f0c21023848d8c209e108c00e1,
  0x118384a60e1098384860e1018384a50c5010384a38c538e314838e100e384a30e108c384830e100c384a30c3,
  0x224384290e1024384680e10a0384480e139e384a78e131e384678e109e384478e111a384268e101a384c60e1,
  0x32384ec0e13303846c0e1130384ac0e12303842c0e10983082a0e1028384a98e10a6384898e1026384a90e1,
  0xbe384af0e123c3842f0e103c3844e0e10b83840e0e12b63848d8e11363842d8e10363846c8e11323842c8e1,
  0x14e384138e114c384130e134a384528e124a384128e1348384520e1248384830a20ae3946a0c52be384268c2,
  0x2a1294e84a520d288968e105a385530a314d29003082354384950e1154384150e114d289080a20a0108938e1,
  0x8404e190128640461901086404c19012064042090110240400901280404201013004044010120040400101,
  0x198404c6101298404261010904040410128e4042390120e4040390128c4042310120c4046210108840442101,
  0x4c02896e0a214a388d50c20a040448101020404c790121e4042790111e4040790119a4044690109a404e6101,
  0x3b6404cd9012b64046d9011364042d90125641c159070b24040c9013304046c1011304048c1010b04040c101,
  0x348404521012484041210125c41c1710700e20c0088320c210d20e314a390920c304a3106e1011384042e101,
  0x15240414901350404541012504041410134e4049390114e4041390105841c131010a041c0810724a40412901,
  0x616294858a520f28c034a4362394988c51584041610100e38c420c320c390008c40be39cd38e6026398480c6,
  0x14a310520e334a390e19212864846192130648481921254308d28e2180484a01210804844012120048400121,
  0x8220ca308431e4848792128640821902362314588e50a6398680c603e39c538e628c4842312120c484d20c3,
  0x18a414a58a56962948f9210be4840f921186414e19050884106090308d290a30e4082310238e322448422102,
  0x8e108a304208c1088304238610861842086108c184218210820842380108600422801082004205e48417121,
  0x24108d20422481081204231e1082c04219e1084784201e1082684201a108a604221810806042090108a3842,
  0x3c108d384214e1082e04204e1086d8421361082d8420361082a042028108a98422261080984222410829042,
  0x5c108d58421561081584215210814842350108540422501081404225a108168422be1088f84203e1082f042,
  0x8c18862062088188e18622861882186218218820862380188260e6280188200622001889784205e10897042,
  0x226188098620a4188090620a018848062020188cc0e609e1884786201e1882406228e1882386220e188a3062,
  0x25e1881786225c1881706205a1883006218d294af86223e1880f8620bc1880f0620a81880a0622a6188128e6,
  0x8e2080388228c2082308218820822082108208e18822862080c0e7086208c18820b039c6088238020820082,
  0xb22080c8820a82080a0822a620829882226208098821a0208480820202084688231820846082090208a3882,
  0x482288208a2502288408a2380288600a2280288200a2300288160820522083008208d2946e0821382080e082,
  0x588289220a2188288220a2508288420a2386288a18a2186288218a2306288418a218328820ca2582288608a2,
  0x8f28883ca268e289838a228d288234a268c288a30a248c288230a260c289030a200c288624a2089288424a2,
  0x11a289268a209a289068a201a288c60a248c290a60a248e28c860a208e28d244a2091289044a2011288a3ca2,
  0x27288a98a20a6288898a2026288684a20a1288484a2021288680a2120288080a209b2904cca303328d468a2,
  0x28e20c2cca20332892c8a24322882c8a2032288978e625c39c160c6029288978e305830ca9ca20a728889ca2,
  0x53289134a204d2881006304020d304a2493294304a2093294300a208f28c6e4a21392880e4a21b828822063,
  0x108308020c2286308218c2306308818c2082308408c2002308a00c2080308c00c220030954ca215328914ca2,
  0x19a308468c2398308660c2318308460c2298308240c2010308a38c208e308838c228c308230c220c308220c2,
  0x28314a98c2226308098c2224308290c2024308680c20a0308080c22b038c878c219e308278c223038c078c2,
  0xbc3080f0c21b83082e0c20383086d8c20b63080d8c21b23084c8c20b2308ec0c23303084c0c22b03088b8e5,
  0x54308484a5021294d40c2150308940c2050308d28c214a308928c204a308300c2040308af8c223e3080f8c2,
  0x180388a00e2080388c00e2100388978c205e308130a344d290560c2058308d58c2256308558c2056308550c2,
  0x8c388830e200c388620e2088388420e2386388a18e2186388218e2306388418e2182388208e2102388e00e2,
  0x11e388078e211a388268e201a388c60e2118388a60e2218388240e2010388a38e208e388838e200e388a30e2,
  0x363882c8e22b0388ab8e50a8314a98e20a6388898e2026388290e21a0388480e2020388878e219e388278e2,
  0x2be388238c50be388638c52bc3888f0e20bc3880f0e21b8388230c328e310261021984088d8e21b63884d8e2,
  0x5e388884a5321294560e2058388d58e2256388558e2056388950e2154388150e2050388928e20c0388250c5,
  0x9a408e61023184084610229840842102008408c190220640820902102408009022804082010230040880102,
  0x5e418120c324a310128e400c2100206320e20c681023504185410621e4086790209e4080790219a40846902,
  0x3c4086e1020b84080e1022364086d9020b64080d9021b24084c9020b2408ec1023304084c1022b040897906,
  0x4c408d290214a4089290204a408d21021484089210204840830102040408af90223e4080f90223c4082f102,
  0x138418d51022544085510205440854902052408898e62be39c080c624e398030e4102310838e300830c53102,
  0x1864882192230648860122080488188c5262395058a5016294834a400f28c56102152418d59021b841855902,
  0x22448829122024488d28c424a390520c304838cc792221e4886792211e4882392228e38c220c308c390e1922,
  0x10a4141712205a488188e51623148f8e72a6398280c623c4882f12203c488258a54962940210410240cc1905,
  0x10620c8008325e18c1786309018c0406328e18c2386320e18c0186318218c4086338018c6006330018c80063,
  0x10628c00ca340228c008a320028c000a305820c2408301020c2308320c20c0308318820c2208310820c21883,
  0x20d28c034a318928c224a310928d620a348828c620a308828d420a310828ce18a328628c618a308628cc18a3,
  0x30030c800c353228c4c8a34b228d0c8a30b228c0c8a349128c244a341128c044a340e28c838a300e28ca34a3,
  0xb030c0b92526a414a38c308e30c838c300c30ca18c308630c418c300630c2312910230c9510838030c600c3,
  0x18038ca00e320038c434a5508290300c304030c8f0c30bc30c0f0c31b230c4c8c30b230ccc0c31b030c4c0c3,
  0x13038c2c0e303038c8b92536a4148392828c4a4d510800c38c230c410838c618c4086310418e300238ce00e3,
  0x38040c6010330040c8010330d295020a40c038c100e32bc38c8f0e30bc38c0f0e313238c2c8e303238ccc0e3,
  0x1082906c90313240c2c90333040c6c10313040c2c10308840c4210300840ca190308640c4190300640c00903,
  0x15840c1610335440c9510315440c1510314c40c1310324a40c1290322649c0f92635641c94106010290020a4,
  0x5e48c689050902908f12311a410a392308e48c8392323e498c610418648c4192308048c8012361329504ca5,
  0x380290600a4300290400a40902100408428e2108388400e2104188400621060884102210e008430021040084,
  0xf291830a420c291030a4109290024a4306290818a4106290018a418329040ca4582290608a4502290408a4,
  0x306310818c4280310200c4300310400c4200310000c451a290468a449a290268a441a290068a408f29083ca4,
  0x198310c60c4298310260c40ae4941a90520e310038c428c310830c408e4a003129054420020c4386310a18c4,
  0x86390818e4106390018e4102390c00e4100390034a5028310890c40a4310090c419a310468c409a310e60c4,
  0x318390460e4298390260e4218390060e42ae4945a90520c4a4a392820e39055108108390020e4286390618e4,
  0x2410a0104080410c010410041080104000410834a5028390a90e4224390290e4024390468e409a390068e4,
  0x19a41026904398410661042984102610418841042104386410a1904186410219043064108190408241040904,
  0x2804908012421329404ca5052410d390424e4105390404e4105310404c4102f9262a649c1410615641c92104,
  0x280295c00a5300295400a505c49048905224490af9260a649ca312408c490831243864906192430649081924,
  0x30329440ca5382294608a5282294208a5302294408a5381294604a5281294204a5301294404a5780295a00a5,
  0x7295c18a5506294418a5406294018a5585294614a5485294214a5505294414a538329460ca528329420ca5,
  0xf295438a510e294c24a5109294824a5009295c20a5508295820a5408294420a5208294020a530729441ca5,
  0x1d294c6ca511b294a6ca509b29486ca501b295268a529a294868a501a294a5ca509729485ca501729443ca5,
  0x26414a00c5080314c00c5100314800c5000315e80a53a0294a80a5320294880a5020295274a509d295074a5,
  0x8842002108386314a18c5186314218c5306314818c5092494999050664146312508c494a990522641429905,
  0x30e314838c510e314038c538c314a30c518c314230c530c314830c505a4a41792810a31416108308314420c5,
  0x11a314a68c509a314e60c5198314c60c5118314a60c50983142a105028414850c5014314a48c5092314848c5,
  0x320314480c5220314080c531e314878c519e314278c511e314078c519c314470c509c314e68c519a314c68c5,
  0x126314098c5324314890c51a4314290c5124314090c51a2314288c5122314088c53a0314680c52a0314280c5,
  0xae3148b8c502e314ab0c50ac3148b0c502c3148a8c50aa3140a8c53a6314a98c51a6314298c5326314898c5,
  0x108394820e5386394a18e5186394218e5306394818e5106394018e5104394c08e5102394c00e5100394ab8c5,
  0x1a84144a105108420438e500e394e312528c494c312520c49469905126414e9905326414428e500a394c20e5,
  0x29a394268e521a394068e5318394460e5298394260e5218394060e5158420050e529249484925166414d9905,
  0x320394480e5220394e78e529e394c78e521e394678e509e394478e501e394470e509c394070e531a394468e5,
  0x1a6394298e5226394498e5026394e90e52a4394690e50a4394688e50a2394488e5022394e80e51a0394a80e5,
  0x2414a0105080414c010510041480105000414ab0e50ac3948b0e502c394aa8e50aa3946a0e50a8394a98e5,
  0x88414c210510841482105008414a19050864148190508441441105004414a0905082414c090510241480905,
  0x8e414c390520e4144390500e414e310528c4146310508c414c310520c4142290500a414e2105188414a2105,
  0x11a414a690509a414e6105198414c6105118414a61050984146410509041444105010414e390528e41463905,
  0x4a31828905022414a81050a041488105020414481070b84180e10619c4144710509c414e690519a414c6905,
  0x54398968e7168414968e604c3181792705c4985610705241898105060414938e72543986910524a31849105,
  0x5a3986392510e494e192528649461925086494c1925206494e092534a318a092514a318538e7154398138e7,
  0x306318418c6006318608c6082318408c6380318600c6280318c00c622a494c9125224494a592514c318168e7,
  0x130318268c601a318a60c6098318860c6018318240c6010318a38c608e318838c6088318420c6008318218c6,
  0x1b83184e0c60b83180e0c61b63184d8c60b63180d8c61b23182c8c6132318ec0c61b0318ac0c60b0318cc0c6,
  0x102398008e6280398200e6300398400e6200398000e60c0318100c62be3188f8c60be3180f8c60bc3180f0c6,
  0x20e398038e628c398230e620c398030e6188398220e6108398e18e6286398618e6086398c18e6106398208e6,
  0x19e398278e611e398078e619a398468e609a398e60e6198398c60e6118398a60e6090398040e628e398238e6,
  0x1b63984d8e61323982c8e60323984c0e62b03988c0e60b03980c0e62a4398890e60a4398090e629e398878e6,
  0x2be3988f8e60be3980f8e62bc3988f0e60bc3980f0e61b83984e0e60b83980e0e63b6398cd8e62b63988d8e6,
  0x102418e0106180418a0106080418c010614c398130e634a398528e624a398520e6248398120e60c0398100e6,
  0x28e4182390620e4182310620c418031060884184210600841821906306418819061064180190618241820906,
  0x29e418c790621e4186790609e4184690609a4180690631841846106298418261062184180610609041804106,
  0xb64180d9061b24184c9060b2418ec1063304186c106130418ac1060b0418681060a041848106020418e7906,
  0x14e4181390614c4181310634a4185290624a4181290634841852106248418121063364188d9061b64184d906,
  0x2804982012630049880126158418161063564189590615641815906354418951061544181510634e41893906,
  0xa4498e610731841c6610719e498a392608e4988392620c498151073064988192609e41c0790738049860126,
  0x10639c018e710239cc00e710039c1792614c41c8f12611a41c669072a6498299262264980992634a41c52907,
  0x1a39ca60e709839c860e701839c040e720e39c038e728c39c230e720c39c030e738639c618e708639cc18e7,
  0x22639c098e72a439c890e70a439c090e71a039c280e712039ce78e729e39cc78e719e39c278e711e39c268e7,
  0x8041cc010710041c8010700041caf0e70bc39c0f0e72b639c4d8e70b639c0d8e70a839c0a0e72a639c298e7,
  0x8c41c8310718841c2210710841c0210738641ca190718641c2190730641c8190708241c4090700241ca0107,
  0x13041c8c1070b041c0c10731e41c8790709a41ca610709841c2410701041ca390708e41c8390700e41ca3107,
  0x4841c6e10713841c2e1073b641ccd9072b641c6d90713641c2d9071b241c4c9070b241c0c90733041c6c107,
  0x15241c1490735041c5410725041c1410734e41c9390714e41c1390704c41c9290704a41cd210714841c92107,
  0x22449cc792721e49c0392728c49c2312720c49ce192728649c6192730649c8192710049c0012735441c95107,
  0x98420861080184206090808242040908380420a0108080420c010805c49c8f9270be49c0f9270bc49c0f127,
  0x1b24202c908132420681080a042048108020420e790829e420c790821e4206790809e4202690801a420a6108,
  0x250420141081b84204e1080b84200e1081b64204d9080b64200d90814c4201310834a4205290824a42012908,
  0x39e4a0a792831e4a08792819e4a02312820c4a0031281864a0219283064a0819281064a00192815242014908,
  0x8e4a46012905c4a0169282be4a08f9280be4a00f92823c4a02f12803c4a0a91282244a029128]

/-- packed form of `clL5` -/
private noncomputable def clT5 : ℕ := jn 352 clL5

/-- the entries of a row, from blocks of 12 entries -/
private noncomputable def u5 (k : ℕ) (l : List ℕ) : List ℕ := unp 28 k (jn 336 l)

/-- pairs of orbits: indices, first cell, number of cells -/
private def prs5 : OrbitPairs := [
  (0, 0, 0, 38), (0, 1, 38, 150), (1, 1, 188, 228), (0, 2, 416, 150), (1, 2, 566, 228),
  (2, 2, 794, 228), (0, 3, 1022, 150), (1, 3, 1172, 228), (2, 3, 1400, 228), (3, 3, 1628, 228),
  (0, 4, 1856, 150), (1, 4, 2006, 228), (2, 4, 2234, 228), (3, 4, 2462, 228), (4, 4, 2690, 228),
  (0, 5, 2918, 384), (1, 5, 3302, 672), (2, 5, 3974, 672), (3, 5, 4646, 672), (4, 5, 5318, 672),
  (5, 5, 5990, 1152), (0, 6, 7142, 150), (1, 6, 7292, 228), (2, 6, 7520, 228), (3, 6, 7748, 228),
  (4, 6, 7976, 228), (5, 6, 8204, 336), (6, 6, 8540, 228), (0, 7, 8768, 150), (1, 7, 8918, 228),
  (2, 7, 9146, 228), (3, 7, 9374, 228), (4, 7, 9602, 228), (5, 7, 9830, 336), (6, 7, 10166, 228),
  (7, 7, 10394, 228), (0, 8, 10622, 150), (1, 8, 10772, 228), (2, 8, 11000, 228),
  (3, 8, 11228, 228), (4, 8, 11456, 228), (5, 8, 11684, 336), (6, 8, 12020, 228),
  (7, 8, 12248, 228), (8, 8, 12476, 228), (0, 9, 12704, 150), (1, 9, 12854, 228),
  (2, 9, 13082, 228), (3, 9, 13310, 228), (4, 9, 13538, 228), (5, 9, 13766, 336),
  (6, 9, 14102, 228), (7, 9, 14330, 228), (8, 9, 14558, 228), (9, 9, 14786, 228)]

/-- block 0 of the certificate -/
private noncomputable def bl5_0 : Blk := ⟨0,
    [(0, 0), (0, 24), (0, 30), (0, 1), (0, 54), (0, 25), (0, 6), (0, 48), (0, 31), (0, 55),
    (0, 7), (0, 49)], 384, 768,
    [[⟨0, 0, u5 1 [0x8b2658a]⟩, ⟨12, 0, u5 2 [0x8cdaf0b9a95494]⟩, ⟨72, 0, u5 3
    [0x8bd9afb821b339941d7dc]⟩, ⟨90, 0, u5 4 [0x8f0f4679057fe789b1f4bc1a61d4]⟩], [⟨0, 0, u5 5
    [0x88b088a81b63b0818f6ec812105683533ce]⟩, ⟨2, 0, u5 6
    [0x8529ba37afb3048098c90819006b83ea72c83bdc7a]⟩, ⟨12, 0, u5 7
    [0x849453283ef11f7f052917ff3b698013df47d30b687fd156a]⟩, ⟨16, 0, u5 8
    [0x872aae37c730c375473f3845d5f8827479281737ec7a704677a678a7]⟩, ⟨72, 0, u5 9
    [0x866635c7f06dbd7d2acb17ffc984810c1577a5fb957f1d04e7dab5837a07372]⟩, ⟨76, 0, u5 10
    [0x8303dc17ecda1f7f416fb83c26778354af881b5f047fe870a8135d137ce0e627cba580]⟩, ⟨90, 0, u5 11
    [0x824302e7c937d97cf639283727c87f3cebd7e560db7ff01287e4a1187f307597a1495e81cee8e]⟩], [⟨0, 0, u5
    12 [0x88a6622775ff2c81077877951ad8800ae247ad7bb587c68a882564ac89d5c4e88b1b1481160bb7b84370]⟩,
    ⟨2, 0, u5 13
    [0x82b601c806a70b81af9077f1e89e7d147677a989437f6bdd97e1642a8286e3580114f77d26a4f7e78e0a,
    0x8157446]⟩, ⟨12, 0, u5 14
    [0x7f2438c809f96b7e9ca158035ca8814b1e77e8d1b7800840180f2c297c7fdd17d2b8447df0a5c7ddee89,
    0x80340788024b74]⟩, ⟨16, 0, u5 15
    [0x7d4eb047c3d0a27d9305d822668b7b7f2eb8276c66824afd0864b81c7fff1f7839887b80098667c01c40,
    0x806507b80b94e8815aca4]⟩, ⟨72, 0, u5 16
    [0x83f20e37de61f784504db80e226f7f07b477a07914807590d7be571e7fc9f79798b9a386f9f90840ee80,
    0x80226477ff2c08800395880ea190]⟩, ⟨76, 0, u5 17
    [0x8392fdd81cbfdc80bdbb67f1fa057e622fb787598681e14808023fba7e593df859588a7a2bc2a8212f8b,
    0x801bdb48009b1f8009529800d5f681cf95c]⟩, ⟨90, 0, u5 18
    [0x74d242d87060317dee9d57c492d37b7a2468430e9679f609b7fc4307834bfa884ffe747d7f5086b79775,
    0x802f4da800b15f7fd4263805da2e808e14381c97d4]⟩], [⟨0, 0, u5 19
    [0x75dc499892c7067d6519985ac291804505e88640e676ec41884ac5057667e9475cb00f7e5d52685f69ee,
    0x800becc80016da7ffccdc800271d8015f9780227088047968]⟩, ⟨2, 0, u5 20
    [0x8577c457f7d8ef8036c747f30c498316bcb800200d81a818b78afe1c7da861c7a5b50b8588df67dc0afb,
    0x80103f87ffc61c7ff599b7fffaa0800d4427f903917f0df0d7d7902c]⟩, ⟨12, 0, u5 21
    [0x7baab43818af3b81dc3cc84f76537fbf5bb82b40197c5a02380d0fb6800c1b57f6793a7f295fa88e6abd,
    0x800fe1d7ff775c7ffcc8c80001c27ff737b7ff86de8006b86801b6e27fa08d8]⟩, ⟨16, 0, u5 22
    [0x8804c167b4aabf82826687decc498178f8a7a0a344813bbb180f0a4480d98e27cf52317e12031914c17a,
    0x80174d68001dac7fec715800373d7fdd2ef7ff0bc78014be97fddb5f7fd77737fddad2]⟩, ⟨90, 0, u5 23
    [0x7a2922d7cf66357b88c6f81c00b483a01b58d6785983b4a397dd3f617b1ae7f8431b9a84aef3d7367477,
    0x800f7207ffce197ff4d548006f447ffccb67ffa2b57febd707fd9bf97ff8e707fd751c7c10977]⟩], [⟨0, 0, u5
    24 [0x7f8446b7d92cde804b59776e9a527ebcd2d809b15c8236afc808fb3e7fea84d83070a280c8269852c31a,
    0x800fc2a8001cf7800eda97ffe8bf7ff474e80049cf80002837ffc6c48001889805269380b862c8199ab3]⟩, ⟨2,
    0, u5 25
    [0x8278e2c7efc33381a0edb831607f80006e07b221c48030da27b2368888c3e4b863607980dd5b0836623a,
    0x7feec6a7ffdecf7ffb4f980020c28007b5c7ff4450800a4f380069007ff42507fd35067fa3ce17f75599,
    0x8009703]⟩, ⟨12, 0, u5 26
    [0x7cbd0fe81c01247f6a6aa85a662c7f714637e707157a5ec327f819fa8030f4a81d731d8227a7e80c8355,
    0x7ff6c0080034c87ff842d800194c80058bc8003dd8800b48080018e97ff92498004b9a7ffa89f7fecc51,
    0x800887e7ffefc2]⟩, ⟨16, 0, u5 27
    [0x80c36c47f38d8484f76887fbc56a7bd208680d627086e84be82aa0777bfc1eb7e68d73837ab28876e96a,
    0x800dd5680021147ffb23180047f87ffc744800225680008437fff7c88012b1f8013e5d805499b814032c,
    0x80063f17ffccb48003957]⟩, ⟨76, 0, u5 28
    [0x80a802e7ec6ef17a019cf7c73e107c41be87c360577f6dadd847a9707eb2faa81bf5b77e0e797805e735,
    0x8001c4f8000449800e6977ffbe6c7ff801980075807ffa4f6800838c7ffe75880520af80830eb81f5c0d,
    0x8005e377ffbf2680015047ffcc73]⟩], [⟨0, 0, u5 29
    [0x7f08bd57dca7bd82642ad8026bb27fb1f7a81724cf7e863057a919647e34691783175b892216f868a77e,
    0x80068d58005a8a80070198003c6c800094c7ff1c5f7ff74e07fe7105800af057fe264f7feddb77e4c255,
    0x800f7128000cc8800081f80003067fff35e]⟩, ⟨2, 0, u5 30
    [0x83a760e839616e811aaa380a0c1c83bcaf67b593c68264cc082b0be981e95838ac16f07b580c58366f1b,
    0x7ffec337ffd5997ff38e67ffd43e80047dc8004f65800ceea801d8667ffe2ee7fc4eba7f7d8a38009a5e,
    0x80096fb7ff6a8b7ffb14580099257fff6d48000539]⟩, ⟨3, 0, u5 31
    [0x84e4751823fdbc7c6dc6d8844d657ebef097e2664c8123c8676db77277f901c777ddf47a478b64e6d26a,
    0x7fe6add7ff75d27fee71f7ff7caf80141a17ffca3f7ffd54c801aff7800068d7f9d6497ee9d3d7ef410a,
    0x800791b7fffab97ff5437800507e7ff676a80076cc7ff683b]⟩, ⟨13, 0, u5 32
    [0x7c15143806f79378f8ae17dcda78811cb0c873f1d7806e6f785fe04c87322eb887594f697aad6756ccc6,
    0x7ff4a957ffce1b800381b7ffb3b17ff3fe380032097ff81467ffdd1f7fd6a458042e37805497d7fe407b,
    0x8010e8f7ff41c38000aba8001f038001bbc7ff816a7ffb89d7fffaea]⟩, ⟨16, 0, u5 33
    [0x829996780aff75859520e7b18fc28682fe778cb4c17f91f9a846603d7bab00d876af308e6d31f8d80445,
    0x801f5a880035b87ff19b87ffb12080034d98000fbf801444c801285580216e480077bd803c4ae81cfd9e,
    0x80088a37fe30c080167ea7ffce167ff4e267ff9cbf800edb17ff7e4f8006968]⟩, ⟨76, 0, u5 34
    [0x7bb24b37e8258281c75a17f3ab727e1a0ec8929eed7cac8107fc13e183e148269781b67ec14ba7d1cc9c,
    0x7ffc9227ff7f1d800d499800acad7ff91d38000cd37fed9367fd1abf80032377ffca048027c7b7e961b5,
    0x800513f7ff9314800dffc7fef4fc7ffa900800e49b7fffc3f7ff6ac38001ab57ffe671]⟩], [⟨0, 0, u5 35
    [0x785e01a7f800a881a28ff7d614d279fea68888d6e3738b1a97dbff407de63f77da6d147f8d64e875c9c8,
    0x8007a5080102ce801b88180049807ffa4507ffd1897ff3b907fe365b7fe8ecd803abf0806b0117f4a547,
    0x8012db080031857ff98638004c177ffc03e7ffe3f78005b7c80054a17ff9d838008d8d7ff63f6]⟩, ⟨2, 0, u5 36
    [0x7fcc85d8043e3b801989d8528300844d2ba7d97c1782047517e5c9e7812e82b80ef1bd81b41b780c6379,
    0x7ffc1707ffd0c67feceb3800249380010ee8003d4f800c24c8001d228008c8c8000c04800768880412d9,
    0x8009f357ff07e780016cd8003f2b7ff9c8880000877ffa4497ffd2cc7ff807a8005e297ff8643800bacf]⟩, ⟨12,
    0, u5 37
    [0x7f112ec82f5fa37d442d8836ced180d2a9c7ea616684c15117ca95507ec0b8c81664a2846057682ae4e1,
    0x7ff942c7ffbf3e7ff48ab8000ab58003ca88007848800e9c6800e8988002de57ff7ba87feb73f80725cb,
    0x7ffd2fd7ff5c337ffbae380069c27ffa30680058698003d727ffc71c7ffd99d800427f7ff9ae18007c76,
    0x800a6d3]⟩, ⟨16, 0, u5 38
    [0x8537d3e7a7614a7e83e7e7af68267e318967cadb5e7f3297881032ce78e6f0f7a42cfd7c9559586a213a,
    0x8006773800fb4880205d980055ed7ff83387ffc6e77fd4dbb7fed2d880012087fe80a97ff2f577e3fb24,
    0x7ffd842800c2ee80024047ff87fa80092167ff5eea80047008008b898006c2b7ffc2fc8004d3a7ff99ba,
    0x8006dc67ffe353]⟩, ⟨72, 0, u5 39
    [0x8158b71803b0467cc13427fc3ca581354b97fcc1a982165ab7f28e0e7e3f23582d18337e7cdf583c2755,
    0x7ffb99f8001a037ffef367ffdd038002c6b80021ef7ff4986800a2677fff95b7ff17707fda6167f893ec,
    0x80010c07ffd29c7ffe91f80013398005a1c80009947ffef9a7ff8e7b8000e4f7ffc7f68001fa77ffd9ed,
    0x80070e47fff3707fff93f]⟩, ⟨76, 0, u5 40
    [0x8010be98259118843b1af8283d75729730a8232cab8086cf878d4f767e3fb537e2f8ac8bdce7580903df,
    0x7fff69d800126480074007ff944c80031168003e03800a5e980112b680092178006e567fc8b128203808,
    0x7fff99a8004e4a7fff2cb7ffea277ffa6ae800d7277fffbf77ff211c800559d7ffe35c8007da27ff4430,
    0x800a8a580011707ffda1a7ffda30]⟩, ⟨90, 0, u5 41
    [0x7afd6737b80ce180121cd7e8b55681775cb82b552f7f6d0c4842697c81af4ab7b9cfe387a3d61746bf5f,
    0x800458a800551a80092388007c4c7ffb0867ffc16780074167fe03b87feafe8801f2018069f997e3dc7a,
    0x80014857ffe9d07fff48c8001e3e80000e07ff9d0f8000e47800e4427ffbec980044307ff9f3180095d4,
    0x80065d67ffb8057ffdec48001d268001aa8]⟩], [⟨0, 0, u5 42
    [0x808c8167ad4ba97d6fda2804f37a7b337327d6e560814e4bc7c4178f83a1c2b804d1077f4910f7d561f8,
    0x7ffb3847ffe1c0800989e7fff7817ff33cb80011627ff60007ffb7b97fff414806943f80b1ef18215779,
    0x80003d07ff99e58000fc18000d697fff2d87ffe5397ff8be1800201980048a67ffa8c380005c47ffed9b,
    0x80088677ffe0fd80015e780007487fffe0e7ffec6b]⟩, ⟨2, 0, u5 43
    [0x82dd39a80947bb81a9d807e4001b815627980ad3ea80dceb680917a77e7088884ba9dd7bb1ccc7e098af,
    0x800250c80033c87ffce287ff96cf80033827ff86c97ff714a800ef1180015767fd80877fa5f437f78579,
    0x8000b3380058908000a1f7ffe41c8002fed8000c617fffdaf7ff7aae80008a4800038e7ffdfa97ffe91a,
    0x80050897ffb4ae8000921800001480028568001bea7ff9522]⟩, ⟨12, 0, u5 44
    [0x7bff9e982506107d271048102308856772683478337f9116a7f9d928815d70e8444b0d8206ce0826b308,
    0x80006d180010f57ff04e17ffba288005c128005228800cbc58000a577ff047e7ff9d2c7ff26527ef8c3b,
    0x8002be07ffd80d7fff04880047727ffab3f800187b7fff4fc8001a347ffbf518006bce7ffb682800600c,
    0x80089497fff0a07ffdec1800208b7fff2e37ffec7b7ffd4367fff43f]⟩, ⟨16, 0, u5 45
    [0x838cfbf85e5e6b844ebce800dbb274292187d2b7867a816e57f145f4841fe9f75ec89588f8a6e7aa38ed,
    0x7ffa24d7fed1567ffba957ffd850800b2fa80064cd80141fa801e86c802626a7fdd39a7f79b508370a29,
    0x7ffe1378000a187ffc17f7ffe75d800086d800f8ea8001ae57fefda08007a287ff81b780092e17ff0184,
    0x80067937ffce418000011800080e7fffc6080081258002b677ffa62c7ffe8d1]⟩, ⟨72, 0, u5 46
    [0x82feaa77f30a4b8180fd67de11557e5161d7eb386d7f7de957fa85877fe4a4f86149237a92b227b6b971,
    0x7fff8b68004eca800391e7ffb75e7fff9647ff9f397ff7d548009b9d7ff5c6e7fec18b7fc43ff7fbe828,
    0x7ffcacb80066867fff7e07ffc52d8002863800165f80045467ffb7dc800237180001948002c567ffa903,
    0x8005b7c7ffe2737fffb468003adb7fff34d7ffdaa17fff9477ffc9038001e0480049f2]⟩, ⟨76, 0, u5 47
    [0x76d22dd8146f147a2372880eeb2f80352fe80c404682849497abf6057f9158d7e766b48532487812a463,
    0x7ffea8480027c58005407800638b7ff70c880066428016eba7fed1227fe29cb804874680ae1377f854a6,
    0x800199e7ff76d380015db80035267ffa3a37ff6a0b7ffca72801110b7ff847780019107ffcd24800d90e,
    0x80068167ffb6957ffdea680002a17fff3ce800117a8001a577ffc5c47ffc0097ffff668003035]⟩, ⟨90, 0, u5
    48 [0x83941e77a1470b83f5e3380a73628480d6e7ea59a38316a4683929467a54173762265f80ee00b7f55a17,
    0x80083e48003fbf8001c55800d1607fff9eb7ffb70c7fe8e5c7fe28378014d9c7fc81687ff9a3f7dad4aa,
    0x7ffdfe1800227480004a17ffe2c180044667ff629f8004da8800a1047ffc5a880050227ffe14a8006949,
    0x80029c48000106800081580026457fff2137ffff7e80009a47ffe7057ff9b9880014a18003a6c800095d]⟩], [⟨0,
    0, u5 49
    [0x83c4690808fd07838d60b77644c78364d097f409318307670807644d7fcf19285a4de7822792f7e555fe,
    0x800ea23800209d7fff8977ffad028007f357feff3180076e4800977a7ffd7cd7fa9c547f7211c7e256bf,
    0x7fffe0680049397ffecde7ffda7a8001e3180013ed8008ce280011e97ffc65680069b37ffe3747ffd89a,
    0x7fff78e8000af6800209d8000c477fff0737ffedcf7ff8041800239080000e47ffec077fff8c78001453,
    0x8004028]⟩, ⟨2, 0, u5 50
    [0x7d2fe247d143997e904e5852d88d82d39307e14eb881d115d7d2a0b380cf2ca83497537d1f63c82d56df,
    0x80004c57fffcc8800368b800419b7ff5b127ffc72c7ffd8897fedae27feb947801b7128058cec7eedae1,
    0x7ffdc727fffcf78001bd480022317fff1c27ff3f5b7fff86f800bb077ffa82980041fd7ffa20a800a622,
    0x80026f580007ac7ff8c617ffec5d80016837ffc4128001c0680000ec7ffc7518001ea78000d337ffd8b7,
    0x80050608000289]⟩, ⟨12, 0, u5 51
    [0x831bd8982ce9ae80789de83730f37d34b567e049b77f7b6a47841e31830d5957d76c237de434f7c2884a,
    0x7feee057ff81877ff45e17ffe44a8006c807ffaa817fffe96800ed7b800463a7fc0f487f587798003198,
    0x8002b537fff8a880002557ffc9658001c798002f127fffb227fffcc980037247ffd89a8009a3b7ff46a9,
    0x8000fc27fff5c980006d8800103d7fff7bf7ffa91e80037fa7ffe51a800334b7ffee597ffea117ffd35d,
    0x8004bd87ffec1c8000e01]⟩, ⟨16, 0, u5 52
    [0x86e0f2f8324f7285587de7f1538081fbf3b834f0c87dbe7688713cd584c17b4800303a85981217f696a0,
    0x80064f47feef487fdd4507fee5a98014f43800234f8004f438022fb68030a0b7fb6a0f7f2e18d81ab247,
    0x8001b687fff0e87ffce3180031b57ffcda480152d17ffe1a67fe68e5800412080007007ffe5737ff2b48,
    0x7ffdbda7ff95ed8004c208003258800058f8000c607ffdabd7ffefc7800624080034f57ffb7c77ffdf4d,
    0x800363680001597fff9217fffeab]⟩, ⟨72, 0, u5 53
    [0x7ed1d5781d048d7e0aac0807e9f7835cc0e8102dcb810bd7a822f977817063f7e6635783203647c868f1,
    0x7fff02d7ff4da07ff36f17ffafac8003f8080003e4800e2f68003d7180062bb7ff1a207fe33ea7fbd6ae,
    0x7ffd0d27ffa5fa7ffe9d280016c47ffb82480026ff8002aed80005ff7ffb9e87fff46c7ffbbd78003c27,
    0x7fff66380004fe80006e67ffe6227ff8f1d80010b9800092d7fffb8f7ffde0c7ffe6118001a7b8004449,
    0x8003eea80020ba8000c3f8000b7b7fff711]⟩, ⟨76, 0, u5 54
    [0x84eab57866ad727c3613c7ae0f7d7e336d77e8d4587f35c8a7da1ee188ff10879811e77b5142f7fa6726,
    0x7fee42a7feb0fb7ff67e27ffbc22800ab177ffffcb8000d5980176c4800a32a7fad6967f224d280a1c5c,
    0x8000361800088b7fff4127ffee618005be880036167ffae7c7ffdbae8005c6c7ff029e8002ff97ff5711,
    0x7ffb2e67ffec3e8000a557fff1a57fff0f98000f177fff9be800367480009067ffe46e7ffd8ab8001b05,
    0x80040547fffb11800036080009187ffdfad80005a6]⟩, ⟨90, 0, u5 55
    [0x7b6202a7c593e38071bc182554d38b7fbc783f8b447d581188077b277ec122f82227c5762156882b1fe6,
    0x800aa6d800956e7ffa5db80069947ff5aca7ffeecb7ff1edc7fddf8b7fe910980146f780741a27d944ba,
    0x800081880036dd8004e1f8000e0e80012017fefd4b7ffc7b7800b4a87ff948c80051d77ff7f92800b91f,
    0x80008327fffe577ffe0847ff965f80037367fffe05800085f7ffd4087ffbe687ffe85b8004a197ffea8e,
    0x8003c667fff76c7ffef7480003397ffedb18001d037fff9ff]⟩], [⟨0, 0, u5 56
    [0x7d0f75d82f249b7e14825823fb2e817c7af81d0b67816fffa8b723527c5b6937968e567e36fdf83f451b,
    0x7fff7d77ff82527ffb60b8002c687ff6727801524e80023bb800022b8014af2803d8778089bb082300a7,
    0x7ffd4947ff64eb7ffe35980045d77ffbc0e8001a877ffd8a47ffdfbc7ffe7d98000b937ffbae3800816d,
    0x80010997fff7b67ffefe17ffec117fffd3c8000ce380010857ffed397ffe66c8000d818001b817fff8ad,
    0x800187b80003bc80003f680004f57fff21880000fe80003447ffbc89]⟩, ⟨2, 0, u5 57
    [0x82012ae7fcaaa8829ca327f420b9804d0387c6be077939c0e7d4d72780c927d7bf6a367b0407d847b681,
    0x7ffd8ca800412080102a1800bc367ffc5be7ffec367ff70bc7ff7b1d80024d87fe216a7fd7b3f7fb50a9,
    0x7ffd162800ace77fff8e87ffe0f780054487ffa6d0800063a8004d3680041367ffb24d8005c867fff663,
    0x80013037fff44e7ffd2937fff47280002da800072b80015ef7ffff937ffd4187ffed6680016127ffc399,
    0x80010d980001e28000fb48001b917ffedd57ffd1dc7ffc1cb8000f597fff68a]⟩, ⟨12, 0, u5 58
    [0x801960b80a3c167e569d181bd67a820a34181b85cc806047e7b7b07b80e6fe47f7a99185b228b801a4a7,
    0x7ffed2480012e17ff8cb97ffda0b800ebd77ff8d4c80023ae7ffcfa27ff92e57fc08157f722177df706b,
    0x7fff63b7fff03c7fff9f27ffe9608001384800116a7ffe5f07ffebf780030aa7ffdd228001feb7ffeb36,
    0x7ffb9f980009718003d95800194d7fff4727fff25d7ffe06a8002a188001b1d7ffb2537ffc01180006a2,
    0x800289480011627ffe21a7fff57e7ffe9617ffed32800170c7ffdae17ffa691800078a]⟩, ⟨16, 0, u5 59
    [0x7e11e6283894f47d144a67e5844582d908f816635281c863883114067f332d187a186681a4729853dec2,
    0x8002dd17ffdd0d7ff91017ff46c280000488005cfb8010a828012eaf8005749802bb1b80325038182a32,
    0x800218d7ff414e7ffcbe680041d27ffa015800a4287fffa837ff6e517ffe4f080058027ffe1f180030c3,
    0x7ffe42b7fffa7280016d480025867fffb9d7fff81e7ffe69c7ffd08a80017d880017ab7ff9d2b80010c6,
    0x80011ed7fffbc77fffed67fffcb07ffb9a57ffec4780020467fff6d18000b607ffef378000089]⟩, ⟨90, 0, u5
    60 [0x7e4ee697828370823b15882f4d717b70a4c806e9e884bda7f84ad6c376cc3078717596766b5e17c64598,
    0x80051488013809801c25a80092987fe94077ffe8807fe53a97fe88647fe9be4806984180f94d980189e9,
    0x7ffe1f7800606280036f67ffa7887fff0cf7ff659780025648006ce48000cdf800580f8003e5d8004522,
    0x8004efc800062f7ffd6de7ffdaa980002f57fff82b80020787ffbdd97ffb69f80005dc80035dc7ffd0de,
    0x8000a2f80003b77fff382800040880011fe8000a177ffda977ffe2817ffcacd8000cbd80020d37fffc1d]⟩]]⟩

/-- block 1 of the certificate -/
private noncomputable def bl5_1 : Blk := ⟨0,
    [(0, 0), (0, 24), (0, 30), (1, 1), (0, 54), (1, 25), (0, 6), (0, 48), (1, 31), (1, 55),
    (1, 7), (1, 49)], 0, 768,
    [[⟨12, 0, u5 1 [0x925eb5e]⟩, ⟨72, 0, u5 2 [0x83dd15370f6c99]⟩, ⟨90, 0, u5 3
    [0x8621b3f7e2351c5d278fb]⟩], [⟨2, 0, u5 4 [0x89cc442809301977d049c7d73fd1]⟩, ⟨12, 0, u5 5
    [0x84bf2bf7d9fddc80c10a580914e17d0d8f5]⟩, ⟨16, 0, u5 6
    [0x8c7665c7f04eec8bd76067e4c8207b594cb7eb938a]⟩, ⟨72, 0, u5 7
    [0x833ab0e7ed8fbf79dce987ad1ae47f5f96a82f260e7a8c742]⟩, ⟨76, 0, u5 8
    [0x8a604af7d14c597dc06f785af74784489377f009b8768c0c282485c7]⟩, ⟨90, 0, u5 9
    [0x8150350798de267e13a0a87438f282c4a60846f9aa7b645ba7a781f3829fe7b]⟩], [⟨2, 0, u5 10
    [0x8489ab27ac2fa47aa3d08800ab37808e2bb7d0be8678ee0f68cacfc47c16ed78061b4f]⟩, ⟨12, 0, u5 11
    [0x82e5f137ef34947fec40e80299907e5a42b7e86f667fff78d817ce8b7f977597f501c081989fa]⟩, ⟨16, 0, u5
    12 [0x82f3e4c7eaaf537f9c8787e953c182274f782d2e638302b5b7d9047882ad6f589722ca8791a14837398c]⟩,
    ⟨72, 0, u5 13
    [0x7fc07bc7c1d09b7d22773839507182a403a80cf29b7e62fee8069cb47ee8ee277c062c88bf8c08935389,
    0x80d4438]⟩, ⟨76, 0, u5 14
    [0x7cdc65d7fce1b1857a18879d5178766c45f7ff454c7ccb1997fe8e2079b40b18c7597879dbe1786c9f23,
    0x803bebc80c2259]⟩, ⟨90, 0, u5 15
    [0x8325daf8307cc67f6a42882e792f788cfd7815453c770a4f7754e4827eb92ec79d4267780cae88129798,
    0x804562b800932b7efdde6]⟩], [⟨2, 0, u5 16
    [0x7e156f082172887ff76d47f14dd77d58dce7f9b9fc7f91ace80c9cc18f213dd7f78ba583dc07f7ce0c80,
    0x802cd5d7fd7ab87fdec967f01c7f]⟩, ⟨12, 0, u5 17
    [0x808ae358090ec5806b49d807ad727efecab7fb599e7ded3a07d31112771c76c7f8604c802b0cb8251895,
    0x80119467fe860480347468034fd38042294]⟩, ⟨16, 0, u5 18
    [0x7ec490a7e2855d7d2d8de7cbc4ea8483632819db5486e3bbc8b24dd890eb1f589c59188a276c78393f06,
    0x8025f3a7fdda9b8020fe47f1f8b17f4e184801c77a]⟩], [⟨2, 0, u5 19
    [0x8012cc47f55ad17f51d4281ad8c9808686e8261fb37fe67518339d7e86460b87b10dce818279e7f978bd,
    0x801db767fedff97ffbc6580086de8015345803150f7fdd6a9]⟩, ⟨12, 0, u5 20
    [0x80888f180fdb68802af787f607a8864d7c27a47a148694910809479278506fb7f3101177db9ee8172853,
    0x8008dbd7fdf16a801e2f37ff63467ff23587fc35cd7f7d6ca7f9ce94]⟩, ⟨16, 0, u5 21
    [0x81140337aa7a607d17517826011f7b8da15881598a7b2182086822ea84b7ded7e7e9ba7f4f64f76ad547,
    0x8009e097ff540a801f32a801330b7fd73197ffc6587f8cb677fc3fdb80bc5cc]⟩], [⟨0, 0, u5 22
    [0x7e060a07dd01bd7cad1ed845862d83ff3547e8aea181b26ac825441b872cb7382a6b218136dcd7850f13,
    0x803aa7f7fe823980085347ff4aed7ff61a5800c1aa80188b47feedf07fe709b7fc351c]⟩, ⟨2, 0, u5 23
    [0x81961f0815518f83a55397b6c3457d4ae4480a9cc07f897357cf14637bdac777ed67b5849c3a48747b41,
    0x800e8da7fc45978013a5b7ff1cd3800ffc67ff7f718006fff7fea6ba804b5fe806930280b1a45]⟩, ⟨3, 0, u5 24
    [0x8689b377fc799788007677255a3877faa8182914cb72cc5b47f931ad71f8ada7c179c17e4de488dfce28,
    0x802131b80271137f3525280574037fccfe7802563a8045c9d7fcff8e7fb25ce7ffba88803c7de8309222]⟩, ⟨16,
    0, u5 25
    [0x874d37484bb4428bcd07c6c9e74278af6b8808db59757b5847d74fee709c40e7f50ac6825b98b7cf82ed,
    0x8020c758028f277efe634805fcca7fcba9e80321bb804042a7fe212c7faca6c803c4ad80847bb82f7e1e,
    0x800a81d]⟩], [⟨2, 0, u5 26
    [0x7ff9d8d821c0a47de1b567fd12697eb27cc7c0ee037cb32e6817475f7d95a4c80c52d381a493f8c47c63,
    0x800b8ce7fff01c80013df7ffd4d280011ad7fe19b28026b307ff294a800d6347f9afcf7f761ec7f987ce,
    0x8010d067ffc4e0]⟩, ⟨12, 0, u5 27
    [0x8186c3b7a2ddfa7eccfda840107d7c10e6082c90087d79ee17d27c607ee2c9a7fbd85e811d11a8888b24,
    0x8011fea8000db880023417ffa1297ff1a0780135f87fe1916801a24f7fd4a0680a0c0180e7a938254644,
    0x8013c028005ff98000dc7]⟩, ⟨16, 0, u5 28
    [0x81edd8d87ebc7c7ef84f67c93d8c850245980f03ca8767e438694838833db438b5f144875f5e7821b2b6,
    0x8001ee07fe31617fd3e137fed3de7ffc90c8010fcd7fd0b9e80265bf7fcc554805378480bf4ef809e30f,
    0x8020604800721c80175b28005ad3]⟩, ⟨72, 0, u5 29
    [0x7def9b3864139484d66957c26273829efce7df8b1083e86857dfdb5b81df41c7c9bbeb8046b477d6d603,
    0x7fe3a457ff9a047ffe076800716980139988009e607fe22838006d02802670a8018d897fecf167d71716,
    0x800b02e7ff99af7fee5457feb9cd80017c7]⟩, ⟨76, 0, u5 30
    [0x7d17b1381c4e697e209e5813b54f7cc447a78d320d77de96c7f12f167cf0cf38568c2f88e6f1d884ecda,
    0x800204b80042b6803c2957fee26b800e6167fd023d80168fe8000c56803fd5b7fa994d7f5bcd97e8568b,
    0x800a9287ffc2f77ff29947fffa897ffcd59800091b]⟩, ⟨90, 0, u5 31
    [0x85aca8a73b520c7de88ce813647b79e382d899b9ef8039ae581c19c17d5fc8580b2112832eb4281d4faf,
    0x801dccc800fafb7fbce28801cf417fd757c80264e5801a3167fed32b7fa7de6801f4a280952b184889fa,
    0x8008cde7ff6f597ffbc0d8007fe6800e16c80114fa80006fd]⟩], [⟨2, 0, u5 32
    [0x831388d7fc37ca801c51281f26d47f73b51828b218847904586308b47afddc2843f8b07d7dbb47219206,
    0x7ff4df27ff18c08000bfd7ff969280015a4801702e7fd8b82800c6df7fe07c6805daca807a6dc7fff850,
    0x8009cc9800355d7ffbfb680038d1800a3207ffa28680031428000b78]⟩, ⟨12, 0, u5 33
    [0x7dd19ff7ecdb5c7d3db6e83aa9ad82d3ba67d974747e2845b7c2d0dd839ceb884c7bf87d7a5bc84c9334,
    0x800768d7ffa220803cdcd7fe29178002a2e7fe45947ff2d988010125800339480205c1802be1e8078ddd,
    0x80097fb7ffd4d680041b880034f47ffafda7ffd9e5800ad678007e808000b55]⟩, ⟨16, 0, u5 34
    [0x7eed13c812f00f8176f868014cb78704721874217c8adf0528a7486f7c2d6f77fabb06816f7fe73f9f7c,
    0x7fd384b7fe5f858034b8a7ffb3308022f89801e57d7fdee357fe7115802178c7f83faf7f60e5a7ca19ae,
    0x8009fee7ff9d378002f1e7ffc2a57ffd11680085d280002b37fe5f1b7fe777d7ffead1]⟩, ⟨72, 0, u5 35
    [0x7fcc6fe82759bd82c302b7a5412582005827ed3e4f81b2d5c8208d05824ca7e7e07a7e85ec42d7834b6e,
    0x8001414800841e7fc2c4680194757ff860c8005e7e80120677fee2c3800bdca7fc7ddc7fd0c587fce668,
    0x8005b9f80001bb7fffe8080017327ff8e838005bc180009e87ffb73a7ffd0b87ff3582800144f]⟩, ⟨76, 0, u5
    36 [0x8430138846ffd67b423f0829cf55814f2fe7b2b2c580da4bc85b752f819668686be1a27745a887d3e9b1,
    0x801af3f7ff1fc17fda8597fed00f7fed8a67ff3b977ff71548022d877fb2dc9806eb9f80ace8e8207ebb,
    0x8004c867ffc0f47ffadbe7fffd86800045f7fffe1c7fffdd87ff8dc4801aaa8801750c80221ad8002f28]⟩, ⟨90,
    0, u5 37
    [0x79bb5a283bfcbc7f8f64d848ac8c83f70e5835118f80eb3bf7c12a9683a70cb81c032d79fe356888f629,
    0x7fdca147fdbd23807cee97fc8fe9802206e8006d667fb193e8023eb48025c61803b13f805098b7dc4dc8,
    0x7ffcde780025548000f237fff4a67ffe77a7ffa7417ffef6480038b4800874b7ffa6ce7ffb87e7ffc4d1,
    0x8004eab]⟩], [⟨2, 0, u5 38
    [0x80420c37a62c7b7ae2910804680182ae45f854fb6a7c6dca683c199382b593d800f5247a5ff8478223b7,
    0x801cfe9800a4ac7fe1f7f801228d7feaaa47fffc1b804c1b97fcc2217fd32857f27b557f625fd82913f7,
    0x7ffe18a7ffd2c480055277ffc2bd7ffe7ca8006bea7ff6cf67ff9891800b1018007d1580137b57ffdd04,
    0x800df257fffd3a]⟩, ⟨12, 0, u5 39
    [0x81461cb7f82ad2841a2e97fe128d7c30374800a1b880bd48a7c15fa57da5c7178d96f484ddb0a81b863a,
    0x7ff33f7800fd087fe3f96800702a7ffae72801adcc7fcf13a801a69e7ffbd3e80c5b5080c95558002d3d,
    0x80014ee7ffa6c17ff71c48005a627ff8d7e80000cb80032c48002dfe7ff637e7ffdee87ff5c218005cea,
    0x80067a17ff3b437ffd0ee]⟩, ⟨16, 0, u5 40
    [0x82c5fdb7beb44b7bf90738173205838de6f7b47f9c7c080448332aad7ff6b44803cd8b75df619816f011,
    0x8013a0c801218c8006ec78011f357ffef727fcd5848066e4c7fc71aa800e5727f130c17e95fcc7fbebb4,
    0x800248e7fffff98002ebb7ffc8f180009b77ffea887fff8cb7ffb7317ff20308001f2a7fff03a7ffbe9a,
    0x80051cd7ffd65280036968000411]⟩, ⟨72, 0, u5 41
    [0x806b8af7f4f99d7f2b2f5829181183b5ee37d6950c848e961836543d7e7b8348383f718133bef80a8c3a,
    0x7ff1d4e7ffeb2a8039dcb7fedb858013d4f7febc9e7ff9f2c8001c258022e827fdc2b07f89e017e1a6d8,
    0x7ffc85180010a580011447ff76388001cf47ffbaea8002b7b8000cd07ff9e477ff84397ff553b7ffdcfa,
    0x80043868002d4680008b47fff3967fffff3]⟩, ⟨76, 0, u5 42
    [0x7c52c8880eeab87c5347e7e9c0668275e528ca6e4d813cdd083e2259873cd7f84826e57c01f25786c2f7,
    0x8009f667fe1ab77fe4db67ff28207fec99680301757feec2c7ffc0347fafc9b7fc3a2f80b247d834335d,
    0x7fff0928001e5f800059b7ffe9487ffe3337fff4e47ff45287ffdb508025913800c972801fbdd7ffdb96,
    0x80043447ffdf3c7ffbfa18000968800a4fe8004f45]⟩, ⟨90, 0, u5 43
    [0x80805288741948842a06c806b4c37d7b5b2731e2a4799f94b747585083518ee7f3d01d81ee137873b517,
    0x8001b96800bcf77ff7c8b7feb09d7ffcf1a7fee18c7fb45908056bf38015a6c8178e9081527a57f707ec,
    0x7fffaf57ffebd47ff33d180068f37ffe5567ffd6a7800cc7b7fffee77ff74f8800b4f67ffb9b580056a1,
    0x8002bfe7ffd72980017ab8001c6b80010597ff66847fff374]⟩], [⟨2, 0, u5 44
    [0x7ed671a8371a6581e1b0e78eec7e7c77a938016fb180a99e17fe3ce67bb97db7accb3c7f208f08215a0b,
    0x8001737800895b7fd587b80274bf80056dc7fea02b805e4397fbcc1b801f4217ed97017e878737e8973b,
    0x7ffd09b8001bd5800989e7ffc7d58000f437ffe8157ffd5717ffe71b7ff9bd37feed237ff56b57ffd116,
    0x80029cb7fff4ad8000ce27ffef017ffc9c47ffcda980077c58002d74]⟩, ⟨12, 0, u5 45
    [0x80e84387b84c887e3c7ef84c351881507b68110e2c7f42ce480d11ed830b46d817cddb7e13fbe78a1524,
    0x80003fe7ffc5a9801d0887ff41a97ffc9ef800d7ed7fe23508018cb97ff56ca806776c808318780e4021,
    0x800444d7ffe79a7ffa7628003aba7fff8418001fa87ffe8847ffba8e8000e9a8008d048003cf67ffcdf3,
    0x80022e07ffe4257fff0577ffe6647ffc04c80013f47ffd3147ff80d27ffce3f]⟩, ⟨16, 0, u5 46
    [0x7e899bc8477c257fc7beb79b6b2081956587eb719284a8404851dfdd7da45447b5179d7d729627ffdb8f,
    0x80016ed800389a7fdb169801f62c800725b7fe965880601b67fba53180140877ea10917e60bee7e95efc,
    0x7ffe8168002eba80093377ffb1ea80003a07ffb9f57ffdbf28000d1f7fff8a17ff2f727ffb2c57ff8b11,
    0x8000c3b7ffefad80021a27ffd0a280033a67ffdb217fff8b27fff47b80080b98004c00]⟩]]⟩

/-- block 2 of the certificate -/
private noncomputable def bl5_2 : Blk := ⟨0,
    [(0, 0), (1, 24), (0, 30), (1, 1), (1, 54), (0, 25), (1, 6), (0, 48), (1, 31), (0, 55),
    (0, 7), (1, 49)], 0, 768,
    [[], [⟨2, 0, u5 1 [0x8c92f53]⟩, ⟨12, 0, u5 2 [0x8f96a177ea086c]⟩, ⟨72, 0, u5 3
    [0x8affa897bc961c80baad1]⟩], [⟨2, 0, u5 4 [0x90ee8a5820179477f6526846bab2]⟩, ⟨12, 0, u5 5
    [0x920cfb48ba22688ba480d809dfa57b7ddbe]⟩, ⟨72, 0, u5 6
    [0x8bf9a198b4fdf988803b77f6b6e880bc1f881a5db7]⟩], [⟨12, 0, u5 7
    [0x938616284dda8b86be994705a1d07c589cd836e4ee85aef92]⟩], [⟨2, 0, u5 8
    [0x89b4bcc7a68d3d83b82ab83f491985959b27d42f5686b22997dd8ee2]⟩], [⟨0, 0, u5 9
    [0x847055982f9d767a970cf82ea9cf80a400389baf4a76f568372a8e17902081e]⟩, ⟨2, 0, u5 10
    [0x84bf92b83b2e0585099dc77515ce80c1d968353a9e89c70fb6866475869c92c83627bc]⟩, ⟨3, 0, u5 11
    [0x80143e77e1a4777dd46f48790d637fab2a8889e7628cc65e7834978382febe482135827a3ef36]⟩, ⟨13, 0, u5
    12 [0x80159dc800b98c7dc88d58414624818a3a07cfa7ca83764e57f490998829b937f324686b7569d9383e86]⟩,
    ⟨16, 0, u5 13
    [0x80136e38005c767f2086e8226b7676ed8fa82cadcd785875f71980277bb2149866c42d73a23c08b8cd37,
    0x8010e73]⟩, ⟨76, 0, u5 14
    [0x800627c800fd2179c9e3a7cbaa3e7a75ead8972c55800a1397bdff9b76a4cec9bae65772a3d52814406b,
    0x800d4bc800c2b1]⟩], [⟨2, 0, u5 15
    [0x800f303800097a8123b207c78dd877842c47894a64880fee88337db67c7a6e079d598176c7de38ce7f59,
    0x83541237ffee0f80083e9]⟩, ⟨12, 0, u5 16
    [0x7fff626800e4f17741e987e4761f7cd59f87ef7492869bc55853a3477900d8d7fd12d283c8d5187600e3,
    0x801a54a7cac39b800c789800a629]⟩, ⟨72, 0, u5 17
    [0x7fffcbf8006c9283622767cba371890bf4380f1fe781f27bb828c5b983379c57d9231385d065085ad6b2,
    0x8014d037feb8e48353a777ffa3457ff5fae]⟩], [⟨2, 0, u5 18
    [0x7feb7938018a7b742bf9f78bf7a87f08cec8507149854c51583cfdfe80aab5f8af814c824d172876193e,
    0x80249d37ffcc5b802fa27794f7658014a2980122e1]⟩, ⟨12, 0, u5 19
    [0x800d1a88003d837ff04f4787802283e74167d4eaf879b945681c412d82f12198b639498d06f50845257d,
    0x800e65a7fdf82c80170b07fe64f786b0b727ffc2947ff7e4e]⟩, ⟨72, 0, u5 20
    [0x7ff0e527ff97027fb1244862998882b5a6e7af9ff57d4ecc977c7f678c954e67b547be843983a834d380,
    0x800a1d87ff14de801f7037ff0ce780149cf794f22480049938009d0e]⟩], [⟨2, 0, u5 21
    [0x800fb9d800beac81152787cc817085fbf9289dfe777ea39b9807d3207d92b148652470788b5cc77ea71f,
    0x800a3a67ff1d27801572e7fc88fd801bd3a7fd4a4f883f7787ff886d7fe7e12]⟩, ⟨12, 0, u5 22
    [0x7fe7c9d8006a237c0f7ff7f9ff307d9aa8083b88287d38c1382f0c12858fd6c88d131b7c5cc208163c2b,
    0x80058007ff75f780029437ff463f803b59c7fed5f0802b0d577c0968800a66a800f898]⟩, ⟨72, 0, u5 23
    [0x8013ad47feb4cd8214e1f7ad99d1760dc207d6dc347d5a66081870c68082ae988c968b8f19d4f7cd5769,
    0x800d56d7fff81580016ed7fff8d180113a37fc5f93800453a7fe2cc3883fc7c7ffa0bd7ffc3af]⟩], [⟨12, 0, u5
    24 [0x7ffee0c7ffa0c187dba658a101508e5a54e88ddbe47d0e69e82f4e2c8d6e47b7fd848f7d1d5df78793ac,
    0x8006f538001aba8009f078001c277ffb5de7ff45027ffd11e7ffc8e07fe057d7fff93d7ff37b37feda7a]⟩]]⟩

/-- block 3 of the certificate -/
private noncomputable def bl5_3 : Blk := ⟨16,
    [(0, 0), (0, 24), (0, 2), (0, 60), (0, 26), (0, 84), (0, 62), (0, 86)], 256, 512,
    [[⟨18, 2, u5 1 [0xbe6d341]⟩, ⟨96, 1, u5 2 [0xa30424666ad0f8]⟩], [⟨4, 4, u5 3
    [0x9451d3280eeded7b84c8d]⟩, ⟨10, 4, u5 4 [0x88a7ac9894541786a62fa81a3bfe]⟩, ⟨18, 2, u5 5
    [0x8cf6d2a8d2ef6d829270078ed055818862c]⟩, ⟨20, 2, u5 6
    [0x916a2af7ae392d82b1a688669f6d7d83a24804bd28]⟩, ⟨96, 1, u5 7
    [0x8b6a164886f51982706877fdbfe184f5ad47c5f1c77b2c14d]⟩, ⟨98, 1, u5 8
    [0x88e0257824a8b57e27a1d82b970f7fbfb8b80ba16e814eb04813c339]⟩], [⟨4, 4, u5 9
    [0x9dcc3fe84a4ed07e6aa9580c54d77bad951873fe357e4655d8a53f9083477a3]⟩, ⟨10, 4, u5 10
    [0x866c0008847be379be34a7e6975a7f656277cd2fba837393c7f9f8508051b377917af3]⟩, ⟨18, 2, u5 11
    [0x8f43d4179364e2808a03e8701b1681948da79ea0da871cdfd7ce704675fece18bb4a2476deb17]⟩, ⟨20, 2, u5
    12 [0x818554f84c55087d3c8f87f900678536f7883b9348810f8cb7e683557dda7d276151ea823b788755c82b]⟩,
    ⟨96, 1, u5 13
    [0x7dd00c0728318a8a5cc1987907a488c65817dadae68246ba17ebd05477f4e4b7a05b227a6de837dc7f6a,
    0x8ae8ca6]⟩, ⟨98, 1, u5 14
    [0x85b293278f95957f334b376c295287ebb257c7c01c7d91ec68032c5c7d021307f6f3037bb957a88cdb3b,
    0x816ed047f98e42]⟩], [⟨4, 4, u5 15
    [0x7b4134276d00328628d2479c6e4a7d99e0983d258288265437ccc777826a5c9893abbb80ea374919fa06,
    0x825b110862b3bc84946cd]⟩, ⟨10, 4, u5 16
    [0x7fb151775e52d4878d7c67d8b5c87f73ed97f0213b800355083fe95986ebfd583aa1b67fdfff18040830,
    0x8021dcc7f27e007d8054a7fbc8d4]⟩, ⟨18, 2, u5 17
    [0x78ae557922ec9686895978a39d5f72c030286bd78993978eb77bdead9ad2e1982263f489a6cec7cc04bd,
    0x803d5b480469e0808f72c7f6fe017d19121]⟩, ⟨20, 2, u5 18
    [0x81494dd83e5153745ed987dd6656848cda17e3cf857ea1d13863cffc817561b821d5a8852199382992eb,
    0x80219707fc2f677fda07c80769948146d17793c541]⟩], [⟨4, 4, u5 19
    [0x7c4819c8830de0772a4ed78bbfbd8c5f60686877f185f0f7d89373c37b0a3377dd14837b4ba348d28ad3,
    0x80243618025e327fe9c537ff666c7fe36c77e789dd7b48804]⟩, ⟨10, 4, u5 20
    [0x7efc10b88befb78452ac07a79b7e7b159ac804011882eb91682cea348c73a2e7c002007c40de3830a53e,
    0x80190e27ff166980000c4800c531801d16d80946a681296117e2ce59]⟩], [⟨1, 8, u5 21
    [0x738355185d7fdf9f1803072f362b8ebc608672fc50a0eb0c379f850a8e12bc0771d26d95bc1085945204,
    0x80ab0f9809184b7ff9ca280bd5ff7f5d3178002f6d861cf598dcf08e81eaea1]⟩, ⟨4, 4, u5 22
    [0xa17238573a19557e003e773de0208f9cd4b76d72956f60474739f3b27135b2176898dc67299ba8585ebe,
    0x8046ac28037fb480611b47fb4b0b800dd7a7fa5d397fe1749809f60988cb503747e5cd]⟩, ⟨7, 8, u5 23
    [0x85ec931694f8b670a07997bccbf1872f331812c4ac85996084fa8f247c80ea9719e06b755cdf17889e2a,
    0x80456247ff07787fc97ef7f7c9b77ff1c787ffbfd680445ca8013ff67cbfd37771417c824638f]⟩, ⟨9, 8, u5 24
    [0x952005b8a8b52c648d93e8f07c887dafe6e88bedee631c00a9bb90e467f596881875d77932d327af8e9a,
    0x801df737fc6ccb801025e7f9efe97fe49e27ff9d627f8c763804f64f7fcf5c07aa3a2376769147587915]⟩, ⟨10,
    4, u5 25
    [0x7b8eef28a8f7fc75a1b159b2123c882c15a6716e1d81d6c828d513217ac9b74755a0af905fc1e96f8a89,
    0x80015f27fdfaf87fe0ff780174f9802b126801b6c6802b40b7fb12dc7fa0e7b8117bee82b30df7ef8c03,
    0x801cbeb]⟩, ⟨11, 4, u5 26
    [0x66855ea845402f8a0e2d67406e5c71558739482fea89d00807a8a29e87f88fa802e67d7083cb07e8f74b,
    0x800d69e801dae17fd77aa7fbae637f93c2b80487617fff7f18091804806d7c17c80e396f8d889842141b,
    0x800c6887fe59b8]⟩], [⟨4, 4, u5 27
    [0x83f66e87e26e647e3039185d195e86032ca832554e89340937600e9b73d2c45791f7d56f477ca85a24a4,
    0x7fee38d8000227800eacd80081c88001ff57fe4c2e7ff52027ff31c47fcf475828ba3588c61c68b8594e,
    0x801aea47ff6087800ae60]⟩, ⟨10, 4, u5 28
    [0x841f9d283736397576333805314382792d17d1cfaf7fc3cc57c730b97a425ae79ab97b807e108744a183,
    0x7ffa5a080084f47ff320f7ff7e9c7fdf1367ff0fbf7ffa5ec80053987feae4c7e8a8d57caf2d78111d06,
    0x80139f87ffc3877ffeba07ffdf2c]⟩, ⟨18, 2, u5 29
    [0x822d9a87d3191a7c13a9583f0a357b282e56ff08b2836a98c7ef78078453f5d854ccae80ea4ac787214f,
    0x7ff49607fff9727ff2250801c6898013f837feb0e7801b0a17fb5ac87fc0dd181d228585d50eb8154f41,
    0x800de1980020e5800a5d07ffa857800e4c4]⟩, ⟨20, 2, u5 30
    [0x7d4a798802e4a68263fbc801a3768227bb97f60e7d833b2a07ca5e6887a126d7ec2e737e02aac820c5ff,
    0x7ffd672800609980051d6800c51680095077fff705801a70b7fea667800428f81dca4284a17e3810054d,
    0x800fa5480054fb80020c8800b0a47ffe6327ff3eba]⟩, ⟨96, 1, u5 31
    [0x800480e8102cc57e3a25b8215ce1884b86d85e43fe6f1e749767c967887b75c76d5ac38e313b87ba73e5,
    0x7ff63eb80271a180062af801567e7ff75217fc99908008f5c7fdc28d800447d8429d788c1c1b787cb267,
    0x8010a2280086048004e547ffcf5d8010c817ff58d77ff5333]⟩, ⟨98, 1, u5 32
    [0x81407be846ef7f7dd1e5d7e378c77f05ce57c12a07827e34b7bef4008049cf4843728980a062281cf3ab,
    0x800171c7ff6f9d80009d78001c7a7ffec708000ae77ffdc8e800550580033267fe39ab7fd639d7eb7ce2,
    0x800fca47ffb58f800131680019a0800774a7ffd7977ff63dc8008dae]⟩], [⟨4, 4, u5 33
    [0x774af6c7adb8847a8bdcf7d92089744084385ce9088c51be183d62e6791b68b8bf45b18afa3e8755fee0,
    0x7ffa1867ffa7457fde555801e3778010872801074d803a8587f8f78e7fab5d9825279d8498f247a781f0,
    0x800cdfa7ff7db87ffdf1d80012d18011f597fff917800db7180037bb7ffbed3]⟩, ⟨10, 4, u5 34
    [0x8349d6686d010b804aaf2833ba8979c76f17dee9397cb24987fdc33d840ada17d8276b7fafffa7bacba2,
    0x7ffb45d7ff727b800f3c18000a48800c1d57ff3a867feb3668011fbb800778d7fb809f7fde6627e23e9f,
    0x800aee17ffc4177ffbb337ffa5d8800789d7fff91f800213180023987ffefc38004a09]⟩, ⟨18, 2, u5 35
    [0x7bcf4367e115208ab81767e6f9d98007f577e73fae7636ea4885c1698b83aea824d6467e3be50839e9e3,
    0x7ffe73e7ffd46680065288017bd780298d3800269580104527fe34938011515827aa8c8620b087f580bc,
    0x80052b77ffeb1380002bd7fff6da8008c04800714280036ce7ff7eb88005bff7ffd2337ff9091]⟩, ⟨20, 2, u5
    36 [0x7c0c69d80f98078202ba97d2ed1e7df67047d5e30076fa4828834c8d83f873182aacf1817a3497eb0920,
    0x8001316800649a7ffa6db7ff4014800132a80144447ff7b6b800596180176e47f691ce7d76fc57ef5c98,
    0x8006ac17fff5367ffede27ffd10780087ed7ffd0d78001bd08003e727ffae3c7ff2cc2800162e80006bf]⟩, ⟨96,
    1, u5 37
    [0x8296d3182b27fc7e2c3b0863efed74e842981d7dcf7dcc13e7c8288e813bbc5861704476265367dacac1,
    0x7ffaa6680060118004cc67fd0d9e7fc87e57fe8f1e7faa9e6806349f80164ed7e5879c7c8a0528ac7516,
    0x8001edb8000a388000b197ff77108004c907ffe1a07ff632c7ff6ea880035027ffa34a7ff980b80091b0,
    0x8006cde]⟩, ⟨98, 1, u5 38
    [0x80a92ee8153d947e04a477f97e687bc88ce824e9917c6a9537da01117e1fa3082f1ee47dbf56b8377ac5,
    0x7ffb428800060580085c57ff88467fed662800174c7fe17e4801c2a0800c3507f448637e10ac57f6b806,
    0x8002a5080025077ffb88a8001fd17ffea128002a3f7ffaaca7ff565680030657ffa5d87ffb6257ff9ded,
    0x8008ceb800102d]⟩], [⟨4, 4, u5 39
    [0x7eb0767831c19f7dcd3c07f3f5827bd14b4844cdbc81269d77f46f50845583a8b7fac37da1f247f991c7,
    0x800243e80078fa8003f797fd8dcb7fccfc280039b07fca00e8055e94802e58f7e0b94c7a4584683766a1,
    0x8001cd48001f987fffd687ffa14380040898000e6d7ff98ba7ff69488001df47ff30e67ffc6707ffffba,
    0x800522080019df8004d8e]⟩, ⟨10, 4, u5 40
    [0x81aaf5080cf3f081724cf7a794df75c1a0d8429b4e80d726183dfeee8bf6be7832c7b57f579237cce6fa,
    0x7ffd0b680022f5800ae367ff44107fef05d7fe940b7fca0f3802bf28801a90880058f780c8bb483723aa,
    0x80041c08001ab67ffc8697fff5de800332b8002a317ff7f777ff5b077ffde3a7ffa8417ff8d7c7fff3ab,
    0x80064c27ffea2e8006eb5800315b]⟩, ⟨18, 2, u5 41
    [0x7b44985793aa8585ebbcf84b657c76da2b48c0fc3183a8bc784709e2770475b86085d87b97dd6786ce7d,
    0x8000dd27fee2277ff8b07800005480128088011e7b8007a717fe4d037fef8888030b087f877217c41572,
    0x7ffeb0b8000ecd7fff671800b65d7ff60337fffb398003ad880078c37ffc1658006cb680052187ff7407,
    0x80042517ffe83680013327fffc8a7ffcfd3]⟩, ⟨20, 2, u5 42
    [0x7d57a617dee9478192ec081c5de87cb1f037e6e003813084b813ec387b8b5d27f1b59e7c9ea8b81c4824,
    0x7ffa5707ff94957ff98417ffee657fffb3e80120f7800359b7ffef637ff75de7f63c317dae46e7e18a90,
    0x7fff86f7ffe94c80081577ffcfac7ffa8a47ff6fcb7ffc1be7ffe6dd7fffbcf7ff7e8f8004eaa80059e1,
    0x8005acb8002b737fffb137ffd87e7ffbfb07ffef3a]⟩, ⟨96, 1, u5 43
    [0x7b83a3b83b1f7c85e4f4785cc8297c4e8a37e73d7a7d3133a915162181f3f617d0b54d7e1bfe985c37a5,
    0x7ffc15c7ff0f3e7ffe5cd8002a81801beb28013d267ff689b7ff59487ff2d50805a06e80528ef825f96f,
    0x80017107ffff9a80019cf7ffffdc7ffd81b7ffb19e8000fd180007ee7ffcbe38003060800377380060aa,
    0x80047487ffc3687ffcfe88002d58800148e7fff8d87fffb1d]⟩, ⟨98, 1, u5 44
    [0x7a961b782562a3828cd3783004cc776ce3e82606707cc2b4b925d01d83c345a845188488d5ab288ab156,
    0x7ffdd8d7ff4aff7ff5785800bb53802a72d8025ad48007cd27fcc7057fed3f580492387f67ea07790441,
    0x800222d80011fd8001e2280024ff7ff827d7ffce968001e038007d527ffd9ff7ffcf0c800a8367ffbc55,
    0x80055c27ffebc17ffb2e57ff85b380048b8800388e7fff2677fffd8d]⟩], [⟨18, 2, u5 45
    [0x7d7482c80ce2fb82f95337be6a6b87969017a36cbf77c9ae47962608751aada8515b596ff281f81d2191,
    0x7ffbcf980054f980042ed7fe18177fe0eb480100107ff2dfc803ee13801d6c27eee6287c8b17a87e3eb7,
    0x7ffd5cc8001b5b80001fb7ffa73b80024fd7ffea0980009c27ffba4d80016c67ffc60d7fff8ea800485f,
    0x80042427ffea467ffeb427fffcec800656c7ffef377ffae0f7fff6cc7fff526]⟩, ⟨20, 2, u5 46
    [0x82c01627c9f9c9805cbbc83c396c84aeb6e7c093417a2afe979a32da790ac3c7b5a98d7cf6fe57a271b0,
    0x7ff942c7ffa3497ffd7638012524801ec107ffc9c880232847fd037f7fea4ae80e76c98314f007de30a3,
    0x7fff8757ffd67d7ffb6f08002f297ffe05d8001c5c80012c1800495f80005688004d2a8000d567ffb78f,
    0x8004fcf7ffe7ba7ffcddf7ffe70c80081a08003be57ff93557fffd657fffa267fff2d4]⟩]]⟩

/-- block 4 of the certificate -/
private noncomputable def bl5_4 : Blk := ⟨16,
    [(0, 0), (0, 24), (0, 2), (1, 60), (0, 26), (1, 84), (1, 62), (1, 86)], 0, 512,
    [[⟨18, 2, u5 1 [0xe85fae3]⟩, ⟨96, 1, u5 2 [0xd227e972cdb89d]⟩], [⟨4, 4, u5 3
    [0x9a983b37d972a27d0e7e5]⟩, ⟨10, 4, u5 4 [0xa01a803764a5bd7d2d8908d1696f]⟩, ⟨18, 2, u5 5
    [0x95fcf8d763787b7f91ccf7e05700825ce45]⟩, ⟨20, 2, u5 6
    [0x9a32c93750697b7b833887f14fce7da4c1b7a4f51f]⟩, ⟨96, 1, u5 7
    [0x8e40d7c7e2326482814c280fb0f37e25f0f86798f8820c77d]⟩, ⟨98, 1, u5 8
    [0x962529b82348cb773443e858d6f27a692807e11d217dd60e67e24589]⟩], [⟨4, 4, u5 9
    [0xa0c43fc7cccaa77b8cf557db4b447ceee847bc54fe812391d7fe675d7f47b94]⟩, ⟨10, 4, u5 10
    [0xa6c734274da4b087265a18b55d128c2168f82579b987f067a73f32d47ce0b6081206dc]⟩, ⟨18, 2, u5 11
    [0x99898507cae8338185d8586ab609831bbf38d556777be82c97f41597850f1197d2df3e7e2f319]⟩, ⟨20, 2, u5
    12 [0x942cdf084e772f7c01a58827fde3837411885bad01893f8ce7df1b1887b895e850b94976684fd7413ca8]⟩,
    ⟨96, 1, u5 13
    [0x7e6d2247056a778cf1d3f816e0a882c77fe82c0bf284ba5ab760d9fa79350fb7cce9e781a3fcc8663ebb,
    0x900738a]⟩, ⟨98, 1, u5 14
    [0x73611e0811fcc87da84326ca84567d77f2a775d2707d3bf047ba85c57487a697c8b8dc83a0dd28af65dd,
    0x96c47418e06dd6]⟩], [⟨4, 4, u5 15
    [0x80c47bd74d09417df4d347df9c967f61fc07d2d76279ec4d087dcf1c85ce754809959f87c1a3788fa7fc,
    0x93a4d6187b2fec7b8ee73]⟩, ⟨18, 2, u5 16
    [0x95207f88524e94753d2af89a8ce677d46a387feb7d849546777ae9b973004e48132e82889c42781f92db,
    0x9c419647ee99847aa54d46d5be4d]⟩, ⟨20, 2, u5 17
    [0x867a93469228b4ac9a19663ca9d5836708f76617d387bc91380598be73e0c647e96bff6aaa0d589a23ce,
    0x98492fc93c738784b0ecb99eef267329140]⟩], [⟨4, 4, u5 18
    [0x86ca0478279be2861aa62833db6980b51b887f1bef7dcf54b80e696883732ae72f7ccc88b789987010e5,
    0x932751c866e3dd841f93d84b839884a91d781c790a]⟩, ⟨10, 4, u5 19
    [0x79545d9806aaa479fc36483e29a47406df287b179a885cbe47ca62538fbf6d2792aa7079226e97e1d83b,
    0x9bdbda97cb4f9f90b41f36735ce9809328e7877f747be2d4c]⟩, ⟨20, 2, u5 20
    [0x824fcb77c3597e82561ec7f91a9676328bc7dc4eb4797b2da87191807f4cbd176d3e9974101f28463dd1,
    0x8a78b7383ebe2378d9e3782631478ab9926756f85279c2f42776a682]⟩], [⟨1, 8, u5 21
    [0x8de68a17dd80b37900ecd7ee5f7b83cda43716c51a7ccc83f74088a58363c037b9dabf7d12354aeab12b,
    0x96b4d778100b3393d96a26f116ab812a2377c5fc2b8ce14b28b0fe6c6d9400f]⟩, ⟨4, 4, u5 22
    [0x7f5fb1c86d6a556b1cdf7712b02c6659c1f8f204e17e8b10a850ab9a706785e743b5afa0bd104646bf10,
    0x8e6055b93b3fe95e00a4d824d1fb80e7426730c3998028c9469ecbe66f6400081df9c6]⟩, ⟨7, 8, u5 23
    [0x7c5b79d6a43d2d79d3eb5897c77f84174348d457a47d0176b6240ef888a6cfd788e6cf98a51af704fac7,
    0x9893ce4848e222776c61f74cc1d9940d72d82fbc5f80b0eb775a15197613bcd7cee1d086c4cb9]⟩, ⟨9, 8, u5 24
    [0x8d0f7c575e0f596b184e57d7fbfc89ab0ad7d4d4aa8566476849fbab7a50da479cd11189ece7da4cb7d3,
    0x8aeab228b4990283669eb8291e1d898b2a18bf46f970c6345758449d8b514ce817626586945118f7af69]⟩, ⟨10,
    4, u5 25
    [0x8430a308bad420a2e94d78c78f3087f52fd6a86fa87d3701679a4990741a1387cfceee708829a9767968,
    0x818132075dad617fc6b30853d19678bc1627b64734751e4266f28264879e7ff7ee337c8bff2c580d86e4,
    0x83a1050]⟩, ⟨11, 4, u5 26
    [0x831901b8acbb4c7f430469cab7938c915bf66aa9646ab896a7ad9c657b232a28714b0d8c9b8e2697322a,
    0x80b8fd2890fbb0853f0b287faf497ff06d982d64ac7c27ad18b767ee75d2db982939928dc211f8783f5d,
    0x83dc13d83b8a7c]⟩], [⟨4, 4, u5 27
    [0x80eaffa74d19d17c4a54f805b2537d3169b85e60fc7bdf5df769426f80a2c5d6f90c537f9b4f77a3303f,
    0x8161c397d2ee8e771ac757f390807b9927b80a454f79d3f5f7c79513791e25384b6ff686ca66f8423244,
    0x82121d07809daf7fb731f]⟩, ⟨10, 4, u5 28
    [0x7edd2af7e6f4cf7be3724807664681b45e37cee4bc771cb988f1a44b93c5f1c7ef9e7876dcc9880ea36f,
    0x8a7fe4a7ae9c73889b28e7f232087c9893e81e25eb7e2b3b079e185d9312fad81dc29b7996eac8c6d9fc,
    0x80245f57ce8ac187d406b7af3972]⟩, ⟨18, 2, u5 29
    [0x80cde4080089c080c4f8e7d8607779796bd7d8e7957e49d867f47e1079d7b787d000be7eca5fc816841e,
    0x7fdb8e6840c76a823975b828a16381c3df4805138078d53b07dbda6c831a5dc82459357a8a7ea83fc287,
    0x801202e80142cc7edc58285a7ee87f0e17f]⟩, ⟨20, 2, u5 30
    [0x802d2867e6d40e8350df77be69386d465fa819ed3d828d276821fcc578d8e207a9cd2e7ebfb5c8a4d253,
    0x851450f7f631ae87c7d2871cdbb9844a07f884d3bf826edc37989b1e76785ae8963b1e8617d0680e7dda,
    0x803c16e80205fa80315fe7be832f8632033730671f]⟩, ⟨96, 1, u5 31
    [0x7a53262843ccf57eea9e08754e7b7b180f184a2fac811d7bd7a951d67dd781d819b09376dfdc17939d5f,
    0x8066cb4892af5592d02ba88df0d38847fae7ddf47e7af153b8190fb284a43cd85d82188035859847b772,
    0x8025f9b8023df27ffc58d7ff498b81d798e7742e6c7f7ae8d]⟩, ⟨98, 1, u5 32
    [0x7e110848df48ba8b268d27d1b8fa8aad3d18b40ecd6aecf6e880c7477cf5ddf7f17b0486bfd5a7bc81e3,
    0x89e0a057866e3674574fd7f078127e57c45881dcc172419707bac13984e93388afb8e370016a482710e3,
    0x8038bff80093cd7fb48617fa2ce77fc1b00810a2287a0a1c887214d0]⟩], [⟨4, 4, u5 33
    [0x850971f7e4fd5b7896c6284b310e8485c9d8bf9eef771c0197acf71e81e13df7f4d74f8ac935d834af20,
    0x73bcf9d8038c267b66fd881ba3238448e5d7d1b57e816d6217ede41c8af2a3784e439f76ef3a27b6bee1,
    0x8019e647fb2e077fe888f803832e808472e805c7c980f0d5184608ae7ab29d9]⟩, ⟨10, 4, u5 34
    [0x77ef2187d3aa588afc6d280ec668769a9cb845035f87c4dd180c8abb89fe3a78211cba70713758454953,
    0x7d579d47e1772a817ba1a9511f138be2aa97df7f1382a9efe74d553e78c18eb7a33a7d874f69989f68ba,
    0x801cad37fda7e68044e538029a3f7fae0847f834527f8f67e80518d97c5da6e8b83b76]⟩, ⟨18, 2, u5 35
    [0x7fa47af852f8758196f6e7d7672f776b4c5777dfcf7639a938a49aef7aa4bdc7abf4c37fdf0c680508e1,
    0x72862d4876b0d486e6a817fd8fea8777fbd7919b7480cc6eb856f3a6769743d839d1cd79fe15171b6f05,
    0x80152c07ff669e80087eb7fe61098007a548017b0d801d1327feec658250c407d35b1084aa5d9]⟩, ⟨20, 2, u5
    36 [0x90f14ef6ee94497d2b1457fc14ab87f4b7e83680f87c6423373816a87c5bc1473e857b78d0ac37325ed8,
    0x8e1388371a599486fc015976c179824499c8b6577e7b94da184de66c8a2255482102a0878f39e8162005,
    0x8009b027fdf11d8010ff87ff0795802637580113e380101447fea811801ab497bcba9885848fa76d44af]⟩, ⟨96,
    1, u5 37
    [0x85edd6f80663817f055cd815387a7bafcbe832bbce7d1617d7f845597d61bfa8279af27defcd6809591c,
    0x83b751279d54277a9ae847f22560804f8517259ef080544767208cdc7d4fd8c80072bb7c8e6e78421f1c,
    0x8000c9e80042e98004c3c7ff00ec802a307800bdbd7fd63a07fb9ed47fc6dca8017f6a7cb7f87846315b,
    0x80068ca]⟩, ⟨98, 1, u5 38
    [0x7f49eed87c4d48747ee607ef6b988039c5c7dfa76081840a68244de8872e91a792c37f77bd6f9822ca68,
    0x877f0de851fb3480d429f7e46bf5755991680bf35b70e23f485b49d979be9fd879113b75e013c8527141,
    0x8002d4a800f3da7ff7fc17ffddd280169047fe8a977fbc2797fda91b7ff78517c86ac490e03a7851cbff,
    0x800c4547ffcefc]⟩], [⟨4, 4, u5 39
    [0x8772ee57c252ca7f7b26c856f0c18579a987d6169778496627e5264a851ee6a8da3e65871d6ac8574d98,
    0x82531b7862fb53828713578a6f4385eb99b771684284a7ffc87a377783b28c07c3bd2178a719e7f6801c,
    0x7ffeca680039647ffb9107ff8d488011c2e7ffb4157ff15087fe2b7c7feef0b7da676287f8fe88071c40,
    0x8005cd2800279f800431a]⟩, ⟨10, 4, u5 40
    [0x8b56def7b27eaa787c78f7a18fbb80f105f859c1ae7e1448177ec9186c56ca97e3c2cf8a86ef283bb71e,
    0x797ad2488a60c680ade4f7c0eef67b7bd3e6f983127d5863985a107f812974486d83617d46afd8552c7f,
    0x80011c18013ba27ff80c4800112b7ffbd167ffbf3b7fe49147ff690f7fe3a4c80ed18783e4ed78840c69,
    0x800701b8001ac2800945b8001fd3]⟩, ⟨18, 2, u5 41
    [0x810de857d5c0c58140e327fab7f5825b70b8a085ce7e36851801762e82732d080ed9d086f2c57858b2da,
    0x71d77877a4507c7dc4ac8818878b791f1b77fdefc7827b0497e36ecc823feee7f6ef3c790c04f8162c89,
    0x800082e80075227ffea408017e697fb19917fed1e08035cfa8071fcc803ea96825d81d7f98ffc7f53fa2,
    0x8005a1d800128e7fffe6480018907ffda82]⟩, ⟨20, 2, u5 42
    [0x80892e286a0b047c57b3e84e105b92f10e27837c767b4bf95833af8780b13727f471a28b43f3882bbb64,
    0x807304a7b4e0a97ce2daa778a4ca740beb77957d20775f9398f9cf9f80ce46481dc71d7c5c0b8822dce5,
    0x7fff2e97ffb5067fdfae5802a9287fa9db67fdeb0480536d4807f7d7805c90f83b4e9979eb8777ae623b,
    0x8006c8980032488002ed180027358001c7580024c3]⟩, ⟨96, 1, u5 43
    [0x7b2808a8d9d8b4824ff9c82c7bb57cc7f077b8f11c7fd71de8e395827d1909281c6567817bc2d7cf8262,
    0x74e0df384794677a4ef057dfbe867df6203741e5298a8f14584d8a057b1eeef8018ee17b5d2c6737eedc,
    0x7ffc1a38004e107ff7c3e80107de7fd47e07fe879e801689c80427ce801ee2c81fae4a7f22d047ede5fe,
    0x8005d9b80000a77ffdb0e7fff06e8001d877ffc4927ffeab0]⟩, ⟨98, 1, u5 44
    [0x8992147742b73482e34e87d4345c83b26e07cf510f8cbfba46b691be7d0d5368021ecd8688d828300a99,
    0x80b3c678bd62637dc55ed78a3cf08170dd887c07d37ea81a77df46fc814db5b75238a389669c68a94771,
    0x7ff9e2d8009778800167b7ff5295801363d80047bb7fe01d77fce0917fd1384809acbb7da2a9e851723f,
    0x80056657ffd1427ffd6847ffcfaf80018837fff0617ffeebc8002140]⟩], [⟨10, 4, u5 45
    [0x80235ca82a5ca276ed77f7b6e33c7f28e847fc21948b6dfba84b59a57e622717e9d4da834c20e86abf45,
    0x79aa4ce73e7fd881150fc752f133851adc578f72086db627e74371247aff4b4885b8887b807587d918e5,
    0x800183f800bf467ff3a53800efd67fc1c347ff40a680476fd806207d803ceae8085fb9815027a7cb37b6,
    0x8001c527fff79b8000cba80030e88005c098001bb87fffc3f800621f8000d0b]⟩, ⟨18, 2, u5 46
    [0x87be1f1887e798870600277b3156826b52b78573d284e8085824fb667ebf41a8b81dd77f02740853830b,
    0x7aabcdf77b831c7c27fd382615bf73a476a84059198c54c99751b367775c4228a4e0a286c3cf983e00e9,
    0x8001c2e800e9448001e217ffe3107ffb952800103a7fef5be7ffc8867fe48688179b4d7cf640886383ca,
    0x8003b8a7fff3d57ffe4047ffed1d7ffd62680044768001d3b7ff99dc7ffda4d7ffeb36]⟩, ⟨20, 2, u5 47
    [0x850ba227b43a3a810e7c27d20d3b7c3f57d8b66026759f56e7a19d437a7dd1978d33de7993e7f7ab7ead,
    0x7ed1fee7db6c377ea8b667a9254e730f91d93a771c964b62d81681c77f65e4e902804687b9dd07dfd2a6,
    0x8004c68800505f8011b3d7feb758804228080310457fc86967f8abd77fa40898298ab36fb32a08825cfb,
    0x80025d6800334880022aa8004e437fff4037ff7ee180004e98005fbf7ff9d117ff8c008001978]⟩]]⟩

/-- block 5 of the certificate -/
private noncomputable def bl5_5 : Blk := ⟨16,
    [(0, 0), (1, 24), (1, 2), (1, 60), (0, 26), (0, 84), (0, 62), (1, 86)], 0, 512,
    [[], [⟨10, 4, u5 1 [0x92a4397]⟩, ⟨20, 2, u5 2 [0x944e1ac799c469]⟩, ⟨98, 1, u5 3
    [0x930f83a7cc84847b92155]⟩], [⟨10, 4, u5 4 [0x9f64c8271ac5e577c5bda72f5f0d]⟩, ⟨20, 2, u5 5
    [0xae1eaaa823c29f791a3be8a6efc4726d4ab]⟩, ⟨98, 1, u5 6
    [0x939e6717c6c43477ceadb8a33aa88625f14872024b]⟩], [⟨20, 2, u5 7
    [0xa20af5296bdb9795dffe794a27bc843a9c9592cbfd7922a9c]⟩], [⟨10, 4, u5 8
    [0x95b54d57c8f6b1889801d8302b478141fee7376fd279969e77c43b0e]⟩, ⟨20, 2, u5 9
    [0x94e063174bbe077de0dd8833390b7e14cc07f53a4f806cb3c81708627bdcf6c]⟩], [⟨1, 8, u5 10
    [0xa02ea6e801feb080ae7387c4083a8e4b52070add9b750684476bb64f8d81d257c2df79]⟩, ⟨4, 4, u5 11
    [0x8eb27d86ecba0a6f4ef5f859a721843419e91969a47dae5949fcbe4c9597a20696616d802a7dd]⟩, ⟨7, 8, u5
    12 [0x90d7fa561796777bc7fbc73712368b1c9d180b30b172c865b951deda62df54077a7ba349385246ef71cd]⟩,
    ⟨9, 8, u5 13
    [0x750c830a254f1f738cb63989139990339a77d88f2e972cdbb8f76465a10695a9a0f7759b20eff8686861,
    0x85547d1]⟩, ⟨10, 4, u5 14
    [0x7eca69f92c793e80eb03591628268030b7d6658a388d6f2ad795c17f809fc326588b3d9396b7892b19e6,
    0xa5649779bc52e3]⟩, ⟨11, 4, u5 15
    [0x7798d89920edf47f841b07c7c48c818869e9141d8e56753337bec6b963bb9327c044768490d7d77b99e3,
    0x9399ca46036ec568573ec]⟩], [⟨10, 4, u5 16
    [0x7a4fd177738e697bb92a982d0e127c9ee3f7cb9124861e7ca86b9d4180ee466888016c86b7db47d18de2,
    0x8067a857d67b9a78a8acf8abc007]⟩, ⟨20, 2, u5 17
    [0x84c86778c3f70f7b675d8825b91374527727675807872c8837c1a5997d6e8aa6d73e6077164bd7438f0c,
    0x80232557fb85707f85e637d90d4476bff84]⟩, ⟨98, 1, u5 18
    [0x8bbc8ae84df9cc6fb960390bb88f828e73d96bb52c89328936ee0db8862d4e880f2484743da7270fdfd3,
    0x809eb567feacc98020452621b5a171aaac38dd53bc]⟩], [⟨10, 4, u5 19
    [0x7362df272d91ff8e90590847dc2a8b30dd786729917730398852097b8a081756e1b23e8881bee8d4f71d,
    0x80142c77fe48707fd615980823838f49dc682575e68d22d34]⟩, ⟨20, 2, u5 20
    [0x7472588757977d72a4ce28e5f5ae88f6a24704c45071965c687f5ee1884f9f78c678c070672207f65a53,
    0x801a0a77fe37a17fa30b380025c680163788676bb38a2155d80e11f1]⟩, ⟨98, 1, u5 21
    [0x7a6ace07529af98044648806a6d078ae83779a0d2c7a8129e7d9dc227b12aea8c01f17841c0287ae8654,
    0x800dbdd7fed31b80247678002c557fef526809b618878efc177895da9048d55]⟩], [⟨10, 4, u5 22
    [0x87f9081837c50c7a139bc81615b5799ecd4793d83d74af05a820e3c88756334830e6a27ab98a57ccb5bc,
    0x800f914800f2437fe737f80263ff802c8b47ffa0c480053f37c3931e81484f68755b7f]⟩, ⟨20, 2, u5 23
    [0x82b97597b40fc37de85b07965a5b7f81d647f582c882eecd17dcd17679869e096f7c327f32df17b95149,
    0x800853880013907ff98e7800c13a7fe2d607fe9b11800f6747fbde6a75da0e585b0a1e796a2ec]⟩, ⟨98, 1, u5
    24 [0x868ea97872a54089b11767ba766a79e1c11810e13a8e1fedc891d5e085b5fb58353253926b6b782bf096,
    0x80065b37ffffe08004ecb800544b7fe5d86801f306802452f80020447ff183a8094f5d7880e747cce050]⟩],
    [⟨10, 4, u5 25
    [0x7e70cb1875de13701862f8a5a1ed75d78e09b76bbc8311d7b76fd6ca73dab58766144882e7dd673ccce8,
    0x7ff23b980006857ff32ea7fe961a801cff57fd96ec80036017ffdd327fd95c37c823848acc0748038356,
    0x8007539]⟩, ⟨20, 2, u5 26
    [0x953c4a7996f6b8720ea8080661c28d5f91e7de9b818340da17f142587ef9b9d75713b67e1ab5e86357b7,
    0x7ffd9617ff541c800ff5480081057fe92db800ef0a8083451800c9027f7eee36b5e3e27d736757c8ad27,
    0x8004f7e800215e]⟩]]⟩

/-- block 6 of the certificate -/
private noncomputable def bl5_6 : Blk := ⟨16,
    [(0, 0), (1, 24), (1, 32), (0, 56), (0, 8), (0, 60), (1, 50), (1, 84), (1, 36), (1, 62),
    (1, 72), (0, 78), (0, 86), (0, 12), (0, 48), (0, 74), (1, 6), (1, 14), (1, 54), (1, 80),
    (1, 2), (0, 30), (0, 38), (0, 26)], 0, 1536,
    [[], [], [], [], [], [⟨1, 8, u5 1 [0x8d05b65]⟩, ⟨4, 4, u5 2 [0x800f9b3739cc9c]⟩], [], [], [],
    []]⟩

/-- block 7 of the certificate -/
private noncomputable def bl5_7 : Blk := ⟨15,
    [(0, 0), (0, 24), (0, 2), (0, 60), (0, 26), (0, 84), (0, 62), (0, 86)], 256, 512,
    [[], [], [], [], [], [⟨0, 15, u5 1 [0xbc7de65]⟩, ⟨6, 15, u5 2 [0x9113abb6727ac7]⟩, ⟨8, 15, u5 3
    [0x8711ce39067a8c630da50]⟩], [], [], [], []]⟩

/-- block 8 of the certificate -/
private noncomputable def bl5_8 : Blk := ⟨15,
    [(0, 0), (0, 24), (0, 2), (1, 60), (0, 26), (1, 84), (1, 62), (1, 86)], 0, 512,
    [[], [], [], [], [], [⟨6, 15, u5 1 [0x9d4506b]⟩], [], [], [], []]⟩

/-- block 9 of the certificate -/
private noncomputable def bl5_9 : Blk := ⟨15,
    [(0, 0), (1, 24), (1, 2), (1, 60), (0, 26), (0, 84), (0, 62), (1, 86)], 0, 512,
    [[], [], [], [], [], [⟨6, 15, u5 1 [0xbabc5f3]⟩], [], [], [], []]⟩

/-- block 10 of the certificate -/
private noncomputable def bl5_10 : Blk := ⟨15,
    [(0, 0), (1, 24), (1, 32), (0, 56), (0, 8), (0, 60), (1, 50), (1, 84), (1, 36), (1, 62),
    (1, 72), (0, 78), (0, 86), (0, 12), (0, 48), (0, 74), (1, 6), (1, 14), (1, 54), (1, 80),
    (1, 2), (0, 30), (0, 38), (0, 26)], 0, 1536,
    [[], [], [], [], [], [⟨0, 15, u5 1 [0x8010018]⟩], [], [], [], []]⟩

/-- block 11 of the certificate -/
private noncomputable def bl5_11 : Blk := ⟨24,
    [(0, 0), (1, 24), (0, 1), (1, 25)], 0, 256,
    [[], [⟨16, 6, u5 1 [0xa371869]⟩, ⟨76, 5, u5 2 [0x9ff3c897961996]⟩, ⟨90, 3, u5 3
    [0x9a4abce7bb14317b3a66d]⟩], [⟨16, 6, u5 4 [0xa7996e57afd1a183a269b832c686]⟩, ⟨76, 5, u5 5
    [0xa7bae1977cc3468a0803d87abfd77d092bd]⟩, ⟨90, 3, u5 6
    [0xa31be748c8838b98fb32884f57ca825a97c82c3d9f]⟩], [⟨16, 6, u5 7
    [0xb6d13a18ab435a90940ea92c7e8c7a136f596b85387dd1a4e]⟩, ⟨90, 3, u5 8
    [0xa295f4f77316a47bee4b8a0a44cd9201cb274b558d758fb56714745c]⟩], [⟨16, 6, u5 9
    [0xa3918ee7795a1f6f28e86835c90085ab1a4737f743745aab28cd48117decffa]⟩, ⟨76, 5, u5 10
    [0x9c170f87b6be437257f7683605737cae92d86d91f97e6ac87802684a74d55f09291737]⟩], [⟨3, 12, u5 11
    [0xac4f25380bee2e778fdc29133478849f1fd6a06e0e81bb6a2908b91554540268d57ef280b8692]⟩, ⟨9, 12, u5
    12 [0xabf074b91d666486aed52901e19e5da398f907a9fd576bfa58a8a40c992b2a17cf3c789503929877cf69]⟩,
    ⟨15, 10, u5 13
    [0x9e691966fd742b80a228f8241bfb670f7a7934402c6ac1b328f4e41882a05409fa85f2882717289d4269,
    0x98ced34]⟩, ⟨16, 6, u5 14
    [0x77d44935c52627709f63a5f1b235709176e8623c678b32517964c8e769898c38a422c074db93d6ea076e,
    0x9e708145c67d25]⟩, ⟨17, 6, u5 15
    [0x4c425e87f1e80e7bfccd576ec9ae908251682613a99c4473c7efa5ca644b91a79cc6d187d2d4f77ce99e,
    0x90c3abb93fb0a68d71c0f]⟩, ⟨51, 12, u5 16
    [0x98c09aa73189df85f00fa988ea474c705428bdbe1e6d64d9788ce7dc88a0540a89f89387abf0186c4ed9,
    0x854096b8cedd9e7cf3a11a05bdd3]⟩, ⟨64, 6, u5 17
    [0x86995747f5225f8b5d1cd97d06b39ff0d377c3c7429112c9d68aeb697ac01bd6f8addc92f678c892d27c,
    0x80c786d7251e896ef017a7d84b8b5c6db5b]⟩, ⟨77, 5, u5 18
    [0x8ac02597a5b72471a615b8a5578b74e274e7a96b5f70ee2a678aca9493c262e7a2d61b6d34de97bf2f62,
    0x85c48aa7fca94e8571c06886d28786314608512b03]⟩], [⟨16, 6, u5 19
    [0x8a2536a8926cc17e9b2bb87e676c75f06ca85efe408692cdc7d4de847c8d3bb7b36fd864815618858e00,
    0x8088c3e8e48ce3816cdab729a55a932152e7e6a0727c8f68d]⟩, ⟨76, 5, u5 20
    [0x5c49e8c7e6ea8182f72b499db12481872e790fa1a2697492f8ac75618a0966079bfe6d88826937f04716,
    0x9a1c0c793b20bf8b8d32c803c5017475b316c5ee4185a500675bad32]⟩, ⟨90, 3, u5 21
    [0x9308c0f9598e9b7d7fe5b8a5b26380edc248563014847f1987b3998b73429967734e1e75754c17e40910,
    0x8060217934e86a8e127906a006c48051fee72c11bf6da17238d2ded68cf6c4e]⟩], [⟨16, 6, u5 22
    [0x77a5b7f7e719ad773eb377acf5347a10b0f85ed18d7baf9e6795cbd6834ae315f6a52a85ecbb38f0228d,
    0x8016e9b7fea0987c849627d772dd84401597ff21388098fae7f8f1c8803dae47bcd1fb]⟩, ⟨76, 5, u5 23
    [0x7a274f0873ff7f823692c8167d148118864804a9d18401725831961f7cbcd7387216bf8a529598acddff,
    0x80215fd7ff78d9800733f7f529a57ee57556dee50f7e64665932d0d372b22b37a3fed57b27d9f]⟩, ⟨90, 3, u5
    24 [0x87cee7c7e9aa85858f2137e467d97f14a00771f5be7f0f7ef80900848dfa1257c4f90c83c01067b44f88,
    0x800c8217ffc4298010195800c7017b41bb77c51d69765244b802fcec7cda7c97f0ed3b8086a458626ef1]⟩],
    [⟨16, 6, u5 25
    [0x7aaf3707b858fb9208c5475642097c3fd328016f278484af3830877f78822a782f564f95fed567c5d014,
    0x800db887fd4829800d15f7fe35007bc00ab7cfe81a8878760803031478d7eca76225cf858715884598f5,
    0x8012d98]⟩, ⟨76, 5, u5 26
    [0x885ccd6890013f7ae1da87b9f8f97891df97b92ec9747db3d846540a843e8478170cd3845bcf29162686,
    0x7ff768c800ca237febae2800b56c845c292835a8698378a267ff974b83192f787b5399816c8c97dbc93a,
    0x800852d7ff8530]⟩, ⟨90, 3, u5 27
    [0x834c91c897130e860a1408b1bac380ea55475a13048441e4285252858319c108f8bf0c7ecc2b3782d009,
    0x7ffde4c8004fc17fed2897fff93880ac74280956b685605e67fdf3098429d0687529d283b83017abef95,
    0x8007d367fffe408002f01]⟩], [⟨16, 6, u5 28
    [0x785dbf577193457e17551a32314b91fbea699777de7cbb0ff877f96f6cbeb7a90e90f87a7b1dc8fd9273,
    0x800ae087fceb07800929b7fba887776aaa8798dd65858fcce7f8fc597f2709067690e76fe5d9987a6f7e,
    0x800c7e37febb857ff05d48012379]⟩, ⟨90, 3, u5 29
    [0x8716d1c78205d28fd135f869df447ea85fb88c04d27c2bd5b79ed68285b360b75882d47edad6f76fdb60,
    0x7fe6bfe8011fe07ff81c48030016874ac5f85a6fb67e6df078197c2271b7fe497ccfe77ffd740804fc22,
    0x800638f7fffc9d7fffd057ffddee7fdb06e]⟩]]⟩

/-- block 12 of the certificate -/
private noncomputable def bl5_12 : Blk := ⟨24,
    [(0, 0), (0, 24), (0, 30), (0, 1), (0, 54), (0, 25), (0, 6), (0, 48), (0, 31), (0, 55),
    (0, 7), (0, 49)], 384, 768,
    [[⟨90, 3, u5 1 [0xbcf01ad]⟩], [⟨16, 6, u5 2 [0x96a4bdf7a4231a]⟩, ⟨76, 5, u5 3
    [0x8eb88c37982d2a7e447d6]⟩, ⟨90, 3, u5 4 [0x8dcaab5818e24a84ccf8f8153b49]⟩], [⟨16, 6, u5 5
    [0x9e64a9676e3936790a5c681b22b3859d363]⟩, ⟨76, 5, u5 6
    [0x8f5d10080ec8bb84feed7816350f7bf7ef67c15826]⟩, ⟨90, 3, u5 7
    [0x93af45684e442f7629bf07cbaedf7d93a1e827de3a73f1197]⟩], [⟨16, 6, u5 8
    [0x98a2ee0746392183d966a97b83dd7fb1cde78da354730e42593399a8]⟩, ⟨90, 3, u5 9
    [0x98288e47bc61d47eaa8928af87de8c3df27809069a82f9b628503e6e81b7394]⟩], [⟨16, 6, u5 10
    [0x86134b7899a88e70ba8927ffd326884c3b280f2f297aa65ca87891297a1700b84dd175]⟩, ⟨76, 5, u5 11
    [0x8839b2e82af03f7a5b59e8268bbd7f1a01d844e7ca80c86d77e1f3d972398bf81cbb4681c76d6]⟩], [⟨3, 12,
    u5 12
    [0x98314397a3159b7c9cffc74d94977a185647abd73c684b06680fe1c27ca00087910d7f848523a4153fb2]⟩, ⟨13,
    10, u5 13
    [0x8cc9c92996a3d4804e72d719ec59826d27189b91368d18d168b2b7e78dd6c3e8378c8773124f57cba23d,
    0x95b0c7f]⟩, ⟨16, 6, u5 14
    [0x6e3fc3062d6ac47e4336e99cfadf8ddc5ea8049d1d82a6f8d7aee1c878a9fa78481d68857ac408047c37,
    0x92a955676fd7ff]⟩, ⟨76, 5, u5 15
    [0x83a617f91af7a977504f77afca3e71fc333839e4b2711e4f786260b9815334372251b3863a56d818e004,
    0x881c0677a5bd0c7c9b42b]⟩], [⟨16, 6, u5 16
    [0x7df118b7c9185580c3be280733f17de6401789173f7b90d347d8f0387c093587882b0483c70b77d117e6,
    0x8023b2b7f2c9f77e5d31d8519087]⟩, ⟨76, 5, u5 17
    [0x67d53ba7ed9d027f51b00828cfcd8199b05819572b7dbd3e88a5d2da7431a067cfd0f470dd25a7f1b437,
    0x8013d937ff6a697ef0954792f48b7c1e919]⟩, ⟨90, 3, u5 18
    [0x80a4a66834369b8393fd386743e986e8d5f84cae457c746d5785465172beac87dd123a7f9e3f27c3ecfb,
    0x8011ec080077df7fe2afc826d4b083e43fb8440866]⟩], [⟨16, 6, u5 19
    [0x82176f1899e6c6853c2da85733dd7bb5962834f062800c3ae8236b5b73b72c78508e0d865a9277686983,
    0x801bb947fc85f07fe73518039c4f76d6d6b6b900e66b7b22f]⟩, ⟨76, 5, u5 20
    [0x817109f736d00b7478e10861b9d588f035386646bf8338dd0810197481cddf880717097fe91307e48724,
    0x800c7db800193b7fefac77fefeb57feccb07d7d0928991d1d72c56e2]⟩, ⟨90, 3, u5 21
    [0x88472b7857ae448044e0186477607cea643765126c7e9c5947fa8d67807ab7886783e080eecc47ae46e5,
    0x8006ffe80013c18003f3c7ff76557fe9805801840c8184d01854d8887c5ee3d]⟩], [⟨16, 6, u5 22
    [0x7f1e0bc7e174ab815cee18578e8681385cb7ddb4bf83e9e8a7dfaa8482128577c3f2c07ccc8977a83d56,
    0x80071fd7ffbf537ffbe6d7ffff04800323680053a77ffe0ac7e997297f29ba281539a8]⟩, ⟨76, 5, u5 23
    [0x8976234780739c846149e859adcd765b5297e6c3aa7c5ffcd8307019778dfb37bf59458bf37d68bfd562,
    0x800a1d47fffb887ff8c7e7fff38a80061e57fff6e9800a2f67fe17a87d3abca75269c677352d4]⟩, ⟨90, 3, u5
    24 [0x7fb7d717fc114e81b115f816590e7c43b7280053e28170bdc820daed8c67945841f10c842e35d7fceca3,
    0x800888e80004117ffc461800fff98002f717fe990980274368018b677ff0b208efd2a1899190d833e183]⟩],
    [⟨16, 6, u5 25
    [0x744f1147c9301e7187a8b7d561467e1d22b865f7bb82e5a36809b21b851c74e7a3166580d97968b0bd7d,
    0x7ff60eb7ffaf7c80063227fe643c7ffd4028004f6f7fe46007fe738c8006d7370d591d80dec438ee91d4,
    0x80012ec]⟩, ⟨90, 3, u5 26
    [0x7d6b62b7e71e2b89037cc7bb2e447d63683803adb27b1852d7f4082f7c5264b83346c983183ca84cce42,
    0x800012480006397ffa2a1800110f7ff75ac7ffbc838014ee180112e17fe2fcc83424f7802c25b8189492,
    0x800427a8000640]⟩]]⟩

/-- block 13 of the certificate -/
private noncomputable def bl5_13 : Blk := ⟨24,
    [(0, 0), (1, 24), (1, 1), (0, 25)], 0, 256,
    [[], [⟨16, 6, u5 1 [0x965b1f9]⟩, ⟨76, 5, u5 2 [0x9d7a9c270a1c87]⟩, ⟨90, 3, u5 3
    [0x970e17b81c065883c2276]⟩], [⟨16, 6, u5 4 [0xa97eee77f3c6837a7b1599028842]⟩, ⟨76, 5, u5 5
    [0xb20d81879ed18e70e9c547e7c7ec7d8bcaf]⟩, ⟨90, 3, u5 6
    [0x9c628a17f264fd6ff331d80575c878bfb6c8001b08]⟩], [⟨16, 6, u5 7
    [0xbd8afef7811c5e77e358785565398aee7959845e1b69bd0e0]⟩], [⟨16, 6, u5 8
    [0xa355a8c7e8fbd282854fb81719298382d6d8d7472a8cbbcdb759cd49]⟩], [⟨3, 12, u5 9
    [0x9ab143a7d2f82b88129787bc1eee882b2556d4bdaa67b052584f535e6cfa0db]⟩, ⟨9, 12, u5 10
    [0xab6d0818e02e1284af0dc82d064384e08d78c77c4b731243a8b4717d7c5ff9566dc838]⟩, ⟨13, 10, u5 11
    [0xc5707f68378f716cd18c37a24fc1670d2e37aed52f63424cb6ec770f8c7811c87c19f67fe56fa]⟩, ⟨15, 10, u5
    12 [0x80655d372426647f5d8e883bf3d8811fa6f84ce60b80fa9ec85a4f6e838596d7d85fc67e70da68010612]⟩,
    ⟨16, 6, u5 13
    [0x58791034334fc5936ef898ad50068fda897ba07dc08dda67a9827dbe718a754683ab9e81084f070ea072,
    0xaf0c6f5]⟩, ⟨17, 6, u5 14
    [0x8086e3889122f1b0e31b37e5026779eb7af835fdb474b53a47dc709d7919d398dca93278da2f56ff204d,
    0xa25eea38207da1]⟩, ⟨51, 12, u5 15
    [0x7c8858a86a3a5eab3cb2271fa88a874c0f379a99f288e0b1781fa00d82fe902a4de75778667a57970eb1,
    0x813103e7fde6f48078b91]⟩, ⟨64, 6, u5 16
    [0x6d5f96d862aaa7916a4e38d7fdab75970c1766a2836fb70e28722d83843322c9b9483874d1ff777d5845,
    0xa2aedb38b2438173de4077a70216]⟩, ⟨76, 5, u5 17
    [0xc88d5527deffa48acd544763b67378a9bfc656019e7b1000377f10ae9845d4f7dc91897ab5eb18916b69,
    0x81f0b5481a385a66894e4809f0997790d72]⟩, ⟨77, 5, u5 18
    [0x784d1b2808d8227edee8980f1cfa80c01f082b49ea807ff7380b78f87d577d5804b80980994a17f08f88,
    0x8022b627fcd8027fd378f82b3dd17fef20a80e5220]⟩], [⟨16, 6, u5 19
    [0x8740fb375c7f768a6481f8223f2d8d69dfb74aebc891b9c46880a5797eb35c77b4174773055c987ce6ab,
    0x93e63208005ca0804cee18c449d480057d4857758b7a26adf]⟩, ⟨76, 5, u5 20
    [0x85857fd70afb09652f53f8520c2778d240186fd5c67803d6181de32a7c009fc9125dc577ddda161e6179,
    0x9f87a6b893614e7ff3614806e87576e4bb875ab2408ba5ce5977d0df]⟩, ⟨90, 3, u5 21
    [0x7db439d704ab1e7d609d67050bf98effc3a87ca005722208476601596edc7778fa62a8796830874a4f7c,
    0x9075f79750987b882554c80071dd7f835de70b9f5182be99b6c66faf76095d5]⟩], [⟨16, 6, u5 22
    [0x7dafbc384cad8e8e65f6585806637cf335b6b28fcd838fe8f7aaadd583badee8fa6c6b859a6a089f0485,
    0x803495f6b3f7697a51c8c8278ed87fff2fa80165de82d56c68017257846499f8329ae4]⟩, ⟨76, 5, u5 23
    [0x7b5a129799e0cb7b613ce75efdf672b52b87d5b944843b22687cb2e683f78b67e0464a94297847373a73,
    0x800ff397fe5970874d0327eecb228c91ef98004e8b80103459266d6784e95d08a008cc7b33d47]⟩, ⟨90, 3, u5
    24 [0x80bea327067b2c817eb5076eb2f6783479c89c912b7ecbf8188f5b1378ce1e485cfd3a7887ff483c1e3b,
    0x800c3858000ce67fd770686a694b830ee6b761533c7fff5aa801a3db80f6b447ed3df7832fd858328640]⟩],
    [⟨16, 6, u5 25
    [0x77a0c827f7cd0e7832e8b79727567c1fa5a7d6a8d3815c37887c63518326ca57fa11c39a647e6740b3de,
    0x7ffde4b8004fb580054a77e99fc47ce781b77b5a067ffdf1a7fc3f6978de53d80f811c7e0bbc18573f2e,
    0x800b284]⟩, ⟨76, 5, u5 26
    [0x87d434f79fbc867b1ad567ca4ab08492cca82e75d684cc58889cc4e181edad07c0b50d7be8bce9382031,
    0x800385a80028517fdb90e899fc7f7c516ea77072e88003b82800f251832dc6e804ea5e7b8b2ce7638b1b,
    0x8009d2f80035c9]⟩, ⟨90, 3, u5 27
    [0x8483c7c8c80e9c7ca3b5b7e8a2c78835add86d19ce7722489833675f83f2ff3722d412804c9be79f5a94,
    0x80039dc7ffced47fe16fa857723c8414c3778246ea7ffefc5801f3ff86026bf7fe5ca8823ad6d7c6bb06,
    0x80060007ffcac07ffe8ab]⟩], [⟨16, 6, u5 28
    [0x8841fdc8fe148d8263115aad4e2474259d3787be248eacdd07bf7cbf852288f6bdedda8223d93829689d,
    0x7fec1ef8007b368027b9166660e76ac27136d2fd4480061d1805a102999a17f833925c89da6f37254525,
    0x801a0768017ada801f6ca80108af]⟩]]⟩

/-- block 14 of the certificate -/
private noncomputable def bl5_14 : Blk := ⟨24,
    [(0, 0), (0, 24), (0, 30), (1, 1), (0, 54), (1, 25), (0, 6), (0, 48), (1, 31), (1, 55),
    (1, 7), (1, 49)], 0, 768,
    [[⟨90, 3, u5 1 [0xb1eeacd]⟩], [⟨16, 6, u5 2 [0x9991a1c7d33c21]⟩, ⟨76, 5, u5 3
    [0x88b1c1c7f43cde7bfb395]⟩, ⟨90, 3, u5 4 [0x8e1448b80d406285fb4c17d1b9c4]⟩], [⟨16, 6, u5 5
    [0x9b6e2a98a5ab1487451577d8ee4876435d9]⟩, ⟨76, 5, u5 6
    [0x9ba2bcb7f122ae837931281fb2f97ac2650827ca36]⟩, ⟨90, 3, u5 7
    [0x94b62887cac419829cc078476055809d38679b39f5848adc0]⟩], [⟨16, 6, u5 8
    [0x8ecd3327939f8b74de83765b0e9e829fefc845194887c1b4081c1c5a]⟩], [⟨16, 6, u5 9
    [0x953def18cb494a88db5707c68ed57d609118ad9c7b8d6e505840777283bb13e]⟩], [⟨3, 12, u5 10
    [0x9840245878f7fe825fbe882e74a69681cd79016f697ae363c8710179761f7996e45270]⟩, ⟨16, 6, u5 11
    [0x9056c6879d367c65ec0e4788ea746b65e22838aba57e034d689be04496dc7c27df9b2b8697c15]⟩], [⟨16, 6,
    u5 12
    [0x88f69b2775d03584ccab485014eb811188d803bb4585f626181a6ce97b127a57cb7fc3803527f7e4f2f6]⟩, ⟨76,
    5, u5 13
    [0x8960e29823f1b87115f117bd953385dcceb814bb208086a3672d904c76d4dfd7fa3b2a73e64e47718968,
    0x8c6a12c]⟩, ⟨90, 3, u5 14
    [0x7b5e4df8794183839d5ef8c7a2f278ebb137dbfc817c92df5780b2bd831399480d74897d213d77e12b66,
    0x851badd7b88c1e]⟩], [⟨16, 6, u5 15
    [0x7b3d6ea728bbe2746b24c83ef71585d122772b152c7da53d387bff177f92be784bef6e893dda58e79518,
    0x8143d75942ef7676b6312]⟩, ⟨76, 5, u5 16
    [0x8bcd73c79e84fd806ccd781c86027f646057b11b0382ae10279b69857e595288c1961080f492f8260f51,
    0x80eb7ca7ce9de27714b4279ca1b5]⟩, ⟨90, 3, u5 17
    [0x7cca85f77e2e447e2044a811358e7fcc22c7d9602e7e8df20819861f807738d7c24b577f1253b7a1f526,
    0x8012e4f7f52e7681bd2ae774317b81e6a10]⟩], [⟨16, 6, u5 18
    [0x896c3508016d667d7cee4801b1b57cc96cb7a7c6dc81cf7417eb2437806db978bb7ba47dec71d81c64fd,
    0x800caa87ff5d628079b967e2aaa578d7e4e7bb8d58]⟩, ⟨76, 5, u5 19
    [0x73a05127986e3975222948ab08f28879b6278672177e0fad783e5714823ecb687197838c411d17e7f276,
    0x8011f417fe617c8013f7f80e16507e1e23485e95aa797481d]⟩, ⟨90, 3, u5 20
    [0x857ceab819ef6c850dd0676e29a77fc7dfb8383379808fba780888a678938d17f4ff2c7f04e9b7ff7525,
    0x8008c8e7fed554801c5918009aa17d578ac8709db074b63b49040673]⟩], [⟨16, 6, u5 21
    [0x7f5cb8078528b88a3fb3d78459988c856697d9f0ee7654be880eb518865a5307a7a7b07cbb4867deb1a3,
    0x80038287ff2d8b801c2c37fd23d880072b78343ee376bba2b7bce3877affcc9]⟩]]⟩

/-- block 15 of the certificate -/
private noncomputable def bl5_15 : Blk := ⟨7,
    [(0, 0), (1, 24), (0, 1), (1, 25)], 0, 256,
    [[], [⟨0, 7, u5 1 [0x90ad1a2]⟩, ⟨6, 7, u5 2 [0x9612ae4822e995]⟩, ⟨48, 7, u5 3
    [0x91407e28ae10b57d0d227]⟩], [⟨0, 7, u5 4 [0x998b66680cbd057cddaba814b5c5]⟩, ⟨6, 7, u5 5
    [0xa0f6d228552ac67dcbe0b7e18e167c71d61]⟩, ⟨48, 7, u5 6
    [0x9b776be883705d86463f38136f2b82521417c98836]⟩], [⟨6, 7, u5 7
    [0x9f61ebe6a53af58dda3c7a36def28337c5f797e0a679da10e]⟩], [⟨0, 7, u5 8
    [0x860bdab7e9718e803d6ec807bfcb7f6066d7e05fae7b938338035d4b]⟩, ⟨6, 7, u5 9
    [0x8b3d85896154ed7a59f6c7cc6a078096cda7ede3f07ade4d46cb6cb583ab122]⟩], [⟨0, 7, u5 10
    [0xadbf20477e25d783c493785d49548254de577588dd7c6500673c58197a8a93e7523bba]⟩, ⟨2, 11, u5 11
    [0x9cfaf25650a45a80a867d7072049830bba6866ba3692f59227caf36d897ea3c87e510c8f9b510]⟩, ⟨6, 7, u5
    12 [0xc57e6725615a8684afeb981b799b8785d86a89036675df0b66c6b107720583d84ea66c6ea241a812bd45]⟩,
    ⟨8, 11, u5 13
    [0x654eb0f9b7a629762341f578fa757ec78516a1210d84532bd89021809a9730066bbaf1887a33d78633cf,
    0xbbc2dcc]⟩, ⟨14, 13, u5 14
    [0x572763688ce6056631c6272b177c6b9be91614879086dd7778f8c72685ca1b0894f46c8a2fab48142b1b,
    0xb4b060082e0b32]⟩, ⟨50, 11, u5 15
    [0x71dbefb7d071c77ead97b4dd5e216ed723e6ebecb66de37e584ba90f8edba9184408048407ccb7a830b8,
    0x9776b4991099ffb765ad1]⟩], [⟨0, 7, u5 16
    [0x904a1a199643297a759a183749597c7c65681f449d865debe7c4f7267c0a85a82f7b437b63df3855b91a,
    0x86d4f2e7ff60c3805dff2832ac5c]⟩, ⟨6, 7, u5 17
    [0x8750f6a8e8247b73099e57bd8c9c7a68b4c8739cfa81537fc8233dd97c8b8f675bae1376bcc3f76c5414,
    0x885d4ba6f606ef71222f0742ac0a834997b]⟩, ⟨48, 7, u5 18
    [0x7c9596b7d9f5a2780d3229340e9f78223e98562f7a771d2597cfe10389e16f5883feb16fae3f9817f124,
    0x853d3e690999ad6f906aa8bff59577114e87a404d1]⟩], [⟨0, 7, u5 19
    [0x80e383c7ca874a8661a2a80ec8a77b9c26b7a877c87c653b9851c8da868bc1b7db547f7b9b9248875a02,
    0x81d982678d6ce08870bf884cd5077feb248876671a8b3c803]⟩, ⟨6, 7, u5 20
    [0x7d86cdc819c32f7d2d4fa74ddcca80630ed751f7518728e1384a1bae8099cb97814bdf80bdb447d9c482,
    0x8046b2d809af2c793bf6f79ff79882b0b2d83ca4c57c09c1e838b773]⟩, ⟨48, 7, u5 21
    [0x7c9641c81620db73deb097c8b21e812c74f7b07b4185531f8804951379386f3846df0c80692027c35f88,
    0x808ade27feb29b7e8360a877ef4e7cca3e487767fe7d4c0e4763350779e5b49]⟩], [⟨0, 7, u5 22
    [0x80262ca7a15ff37c7bb3381c440c7e455807efd94782e1b468040b5a7aa4b1f8128ba17f8c24f762e5f7,
    0x80087b9803b6817fedd4c7fcbf3c825a585816a1eb83ea4ab7f9f47a78938cb7fb2559]⟩, ⟨6, 7, u5 23
    [0x793f68581b46eb7d462ca800200683adf8181a8b918587f467e801577b6a8cd8ac2813884319f7b4a9ca,
    0x8007f9b80049ae7fc4fa17ff3e967f1506c8443fa07b480f17b09def83e234e8070cdd809963c]⟩, ⟨48, 7, u5
    24 [0x7801ef784b8ebb7fd9f3a81af71d8ec92b1804f9257ee9f9b813a90a7d642837f5cd3b8599fea813cc4d,
    0x800b0ec7ff7b507ff8035803df197fcffb17ed4195877235e82af13a7ea3a397cc0b5387c6440829ee85]⟩], [⟨0,
    7, u5 25
    [0x800582d80005f57ffc099a2a4f8b73a7427815acc572d813d7b5c5cc84d09288a7ec917f5f6b48885fc0,
    0x7fd4c408025cbb80269447eee9227f9857d8119aab802c386800396f8002dae80034a57ffe1457ff1477,
    0x800c159]⟩, ⟨6, 7, u5 26
    [0x80003fb7ffffe47fffafd8305ca37cf71c380933247ec60747f70196809f452818e0ec8160a3f80ad111,
    0x7ffe9ac7febbd280142047fe112a7ff0cb98021fda800525a80003a7800030480003387fffe2f7ffe32f,
    0x800d5868004421]⟩]]⟩

/-- block 16 of the certificate -/
private noncomputable def bl5_16 : Blk := ⟨7,
    [(0, 0), (0, 24), (0, 30), (0, 1), (0, 54), (0, 25), (0, 6), (0, 48), (0, 31), (0, 55),
    (0, 7), (0, 49)], 384, 768,
    [[], [⟨0, 7, u5 1 [0x8fa16d8]⟩], [⟨0, 7, u5 2 [0x95ab165841311d]⟩], [⟨0, 7, u5 3
    [0x968e34b7cd472b82a9cb7]⟩], [], [⟨0, 7, u5 4 [0x873b40285b6d876bf2dd0713cd74]⟩, ⟨2, 11, u5 5
    [0x893c035838daf1a42096d6ad2fd77acbea5]⟩], [⟨0, 7, u5 6
    [0x8045bd28bee90e67582778788e437f9e4e674f337b]⟩], [⟨0, 7, u5 7
    [0x8018549800e3f98f466438616e7988c38767de6f488bd5975]⟩], [⟨0, 7, u5 8
    [0x800633e8002d367fee57781086918606f52848df3d8185ba98f838f5]⟩], []]⟩

/-- block 17 of the certificate -/
private noncomputable def bl5_17 : Blk := ⟨7,
    [(0, 0), (1, 24), (1, 1), (0, 25)], 0, 256,
    [[], [], [], [], [], [⟨0, 7, u5 1 [0xb389bdb]⟩, ⟨2, 11, u5 2 [0x9d5d7cd5ae9592]⟩, ⟨6, 7, u5 3
    [0xc35a8b0c8d4ec3a2ca6a9]⟩, ⟨8, 11, u5 4 [0xab7ee9075bce673b83f51a4d35e3]⟩, ⟨14, 13, u5 5
    [0x8051968aa2fa88742332b57fe3d949c2c8a]⟩, ⟨50, 11, u5 6
    [0x8065b2a80625daeaedf44876ecae6081aea8420837]⟩], [], [], [], []]⟩

/-- block 18 of the certificate -/
private noncomputable def bl5_18 : Blk := ⟨7,
    [(0, 0), (0, 24), (0, 30), (1, 1), (0, 54), (1, 25), (0, 6), (0, 48), (1, 31), (1, 55),
    (1, 7), (1, 49)], 0, 768,
    [[], [], [], [], [], [⟨0, 7, u5 1 [0x8011ae1]⟩, ⟨2, 11, u5 2 [0x800849c8011d9a]⟩], [], [], [],
    []]⟩

/-- the tables for 5 generators -/
private noncomputable def d5 : Dat where
  m := 5
  N := 120
  R := 10
  NC := 2702
  NL := 15014
  β := 72
  βg := 88
  O := 134217728
  ks := 8
  A := gt 256 oAT5
  A' := gt 256 oBT5
  l := gt 8 lnT5
  kc := gt 32 kcT5
  ρ := gt 8 rdT5
  pc := gt 64 pcT5
  inv := gt 8 ivT5
  mt a b := gt 8 (gt 960 mtT5 a) b
  can l q := gt 8 (gt 960 cnT5 l) q
  sm := gt 64 smT5
  cell := gt2 26 128 ceT5
  D := cW 5 (gt 256 oAT5) (gt 256 oBT5) (gt 64 pcT5) (gt 64 smT5)
    clT5
  off o o2 q := gt 16 (gt 1920 ofT5 (Nat.sub
    (Nat.add (Nat.mul 3 (gt 8 lnT5 o)) (gt 8 lnT5 o2)) 8)) q
  msk o o2 q := gt 8 (gt 960 mkT5 (Nat.sub
    (Nat.add (Nat.mul 3 (gt 8 lnT5 o)) (gt 8 lnT5 o2)) 8)) q
  prs := prs5
  bl := [bl5_0, bl5_1, bl5_2, bl5_3, bl5_4, bl5_5, bl5_6, bl5_7,
    bl5_8, bl5_9, bl5_10, bl5_11, bl5_12, bl5_13, bl5_14, bl5_15,
    bl5_16, bl5_17, bl5_18]

/-- links between the orbits -/
private def lk5 : OrbitPairs := [
  (0, 1, 38, 150), (0, 2, 416, 150), (0, 3, 1022, 150), (0, 4, 1856, 150), (0, 5, 2918, 384),
  (0, 6, 7142, 150), (0, 7, 8768, 150), (0, 8, 10622, 150), (0, 9, 12704, 150)]

/-- the transvections -/
private def ts5 : List TD := [
  ⟨(0, 4, true, true), 0xf000e000d000c000b000a000900080007000600050004003b00a200000000, 5767176⟩,
  ⟨(0, 4, true, false), 0xf000e000d000c000b000a00090008000700060005000400b3002a00000000, 3670024⟩,
  ⟨(0, 4, false, true), 0xf000e000d000c000b000a000900080007000600050004003a00b200000000, 7864328⟩,
  ⟨(0, 4, false, false), 0xf000e000d000c000b000a00090008000700060005000400a3002b00000000, 1572872⟩,
  ⟨(4, 0, true, true), 0xf000e000d000c00b3002a0009000800070006000500040003000200000000, 4489224⟩,
  ⟨(4, 0, true, false), 0xf000e000d000c003b00a20009000800070006000500040003000200000000, 2392072⟩,
  ⟨(4, 0, false, true), 0xf000e000d000c00b2003a0009000800070006000500040003000200000000, 6586376⟩,
  ⟨(4, 0, false, false), 0xf000e000d000c002b00a30009000800070006000500040003000200000000, 294920⟩,
  ⟨(1, 4, true, true), 0xf000e000d000c000b000a0009000800070006005b00a40003000200000000, 5865480⟩,
  ⟨(1, 4, true, false), 0xf000e000d000c000b000a000900080007000600b5004a0003000200000000, 3768328⟩,
  ⟨(1, 4, false, true), 0xf000e000d000c000b000a0009000800070006005a00b40003000200000000, 7962632⟩,
  ⟨(1, 4, false, false), 0xf000e000d000c000b000a000900080007000600a5004b0003000200000000, 1671176⟩,
  ⟨(4, 1, true, true), 0xf000e000d000c00b5004a0009000800070006000500040003000200000000, 4882440⟩,
  ⟨(4, 1, true, false), 0xf000e000d000c005b00a40009000800070006000500040003000200000000, 2785288⟩,
  ⟨(4, 1, false, true), 0xf000e000d000c00b4005a0009000800070006000500040003000200000000, 6979592⟩,
  ⟨(4, 1, false, false), 0xf000e000d000c004b00a50009000800070006000500040003000200000000, 688136⟩,
  ⟨(2, 4, true, true), 0xf000e000d000c000b000a00090008007b00a6000500040003000200000000, 5963784⟩,
  ⟨(2, 4, true, false), 0xf000e000d000c000b000a0009000800b7006a000500040003000200000000, 3866632⟩,
  ⟨(2, 4, false, true), 0xf000e000d000c000b000a00090008007a00b6000500040003000200000000, 8060936⟩,
  ⟨(2, 4, false, false), 0xf000e000d000c000b000a0009000800a7006b000500040003000200000000, 1769480⟩,
  ⟨(4, 2, true, true), 0xf000e000d000c00b7006a0009000800070006000500040003000200000000, 5275656⟩,
  ⟨(4, 2, true, false), 0xf000e000d000c007b00a60009000800070006000500040003000200000000, 3178504⟩,
  ⟨(4, 2, false, true), 0xf000e000d000c00b6007a0009000800070006000500040003000200000000, 7372808⟩,
  ⟨(4, 2, false, false), 0xf000e000d000c006b00a70009000800070006000500040003000200000000, 1081352⟩,
  ⟨(3, 4, true, true), 0xf000e000d000c000b000a009b00a800070006000500040003000200000000, 6062088⟩,
  ⟨(3, 4, true, false), 0xf000e000d000c000b000a00b9008a00070006000500040003000200000000, 3964936⟩,
  ⟨(3, 4, false, true), 0xf000e000d000c000b000a009a00b800070006000500040003000200000000, 8159240⟩,
  ⟨(3, 4, false, false), 0xf000e000d000c000b000a00a9008b00070006000500040003000200000000, 1867784⟩,
  ⟨(4, 3, true, true), 0xf000e000d000c00b9008a0009000800070006000500040003000200000000, 5668872⟩,
  ⟨(4, 3, true, false), 0xf000e000d000c009b00a80009000800070006000500040003000200000000, 3571720⟩,
  ⟨(4, 3, false, true), 0xf000e000d000c00b8009a0009000800070006000500040003000200000000, 7766024⟩,
  ⟨(4, 3, false, false), 0xf000e000d000c008b00a90009000800070006000500040003000200000000, 1474568⟩]

/-- the multipliers -/
private def gs5 : List GD := [
  ⟨112220554777329664,
    0xf000e000d000c000b000a0082003900040005000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005000600070083002900000000,
    5373960,
    [15040516, 10747909, 10846212, 2359301, 16318473, 10027018, 12124170, 14221321, 10698765,
    19087373, 27475981, 2310157, 10747917, 19136525, 27525133, 2359309, 10731533, 19120141,
    27508749, 2342925, 10764301, 19152909, 27541517, 2375693, 9641993, 1253386, 1253385, 9641994,
    10747915, 2359308, 10747916, 2359307]⟩,
  ⟨3905465301860352,
    0xf000e000d000c000b000a0042003500840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270827063900000000,
    10518538,
    [31768597, 25477142, 27574293, 29671446, 33046558, 26755103, 28852255, 30949406, 32161827,
    25870372, 27967523, 30064676, 33144872, 18956329, 27344937, 31047720, 66093102, 59801646,
    61898798, 63995950, 66781230, 60489774, 62586926, 64684078, 32931882, 26640427, 28737578,
    30834731, 33325100, 27033645, 29130797, 31227948]⟩,
  ⟨404620279021568,
    0xf000e000d000c000b000a0424053500420035000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005008700690669087700000000,
    2097159,
    [9838722, 15835255, 1450114, 11640951, 7864433, 10551420, 2162812, 5767281, 1941553, 1450009,
    4038705, 9838617, 2162742, 2162726, 10551334, 10551350, 10502243, 18890851, 27279459, 2113635,
    10551395, 18940003, 27328611, 2162787, 10535011, 18923619, 27312227, 2146403, 10567779,
    18956387, 27344995, 2179171]⟩,
  ⟨6597069766656000,
    0xf000e000d000c000b000a0425043500420035000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006900870687069700000000,
    2097158,
    [1941632, 15835256, 4038784, 11640952, 7864431, 1941626, 4038778, 5767279, 9838643, 1450007,
    1450035, 9838615, 10551333, 10551349, 2162741, 2162725, 10502242, 18890850, 27279458, 2113634,
    10551394, 18940002, 27328610, 2162786, 10535010, 18923618, 27312226, 2146402, 10567778,
    18956386, 27344994, 2179170]⟩,
  ⟨10027546045317120,
    0xf000e000d000c000b000a0082003900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270083002900000000,
    10682380,
    [31768655, 25477200, 27574351, 29671504, 11092037, 19529773, 27918381, 27869253, 32161871,
    25870416, 27967567, 30064720, 10698821, 19136557, 27525165, 27476037, 66093139, 59801683,
    61898835, 63995987, 66781267, 60489811, 62586963, 64684115, 26042426, 843817, 17653818,
    17621033, 33325137, 10698834, 27476050, 31227985]⟩,
  ⟨13633944184422400,
    0xf000e000d000c000b000a0028009300840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270038009200000000,
    12779531,
    [6651993, 33325144, 2457689, 31227992, 11141164, 19480644, 2703428, 2752556, 1900632,
    25919577, 3997784, 30113881, 12795972, 21233708, 29622316, 29573188, 7389274, 1097818,
    3194970, 5292122, 8077402, 1785946, 3883098, 5980250, 26009640, 7528488, 9232424, 24305704,
    19480657, 12795985, 29573201, 2703441]⟩,
  ⟨11962686510202880,
    0xf000e000d000c000b000a0062003700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270085004900000000,
    27361293,
    [65339488, 60981345, 61145184, 52592737, 27852874, 53084206, 61472814, 61407306, 65765472,
    61472865, 61571168, 53084257, 27361354, 52592686, 60981294, 60915786, 51142730, 17604654,
    34365514, 51159086, 27852890, 44646483, 61423699, 61407322, 51634250, 18096174, 34857034,
    51650606, 27361370, 44154963, 60932179, 60915802]⟩,
  ⟨3254554418216960,
    0xf000e000d000c000b000a0642035700420035006400570008000900000000,
    0xf000e000d000c000b000a0002000300780096049607850085004900000000,
    2097213,
    [18113300, 1336456, 1336084, 18113672, 13271351, 29770529, 12993313, 9077047, 32891178,
    1335594, 16113962, 18112810, 23790640, 9077808, 13272112, 19596336, 32892040, 16114452,
    16114824, 32891668, 2605857, 19595575, 23789879, 19383073, 29754537, 46531753, 63308969,
    12977321, 29770921, 46548137, 63325353, 12993705]⟩,
  ⟨4855443348258816,
    0xf000e000d000c000b000a0825043900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300276383292700000000,
    10682388,
    [11092841, 1008582, 27870057, 17785798, 20275813, 1401552, 18178768, 3498597, 32162256,
    16859473, 27967952, 25248081, 1401302, 17088984, 21283288, 18178518, 37036508, 20259292,
    3482076, 53813724, 20275676, 37052892, 53830108, 3498460, 20275487, 3498140, 3498271,
    20275356, 3498388, 3498336, 20275552, 20275604]⟩,
  ⟨2603643534573568,
    0xf000e000d000c000b000a0286079300460075008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025025607430058009400000000,
    2891891,
    [63424597, 38258774, 46647381, 55035990, 63472288, 38307072, 46695680, 55083680, 41183207,
    17213957, 57960423, 50768389, 55101922, 59459904, 63654208, 63490530, 63488757, 59852102,
    55100149, 64046406, 63653496, 63489815, 55101207, 59459192, 63457347, 38291524, 46680131,
    55068740, 66365439, 41199616, 49588224, 57976831]⟩,
  ⟨5787829208612864,
    0xf000e000d000c000b000a0824053900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300272783296300000000,
    10682434,
    [2540951, 1009137, 19318167, 17786353, 17622289, 1402214, 18179430, 845073, 29442384,
    25871389, 21053776, 30065693, 29672640, 18179007, 1401791, 25478336, 34383043, 17605827,
    828611, 51160259, 17622211, 34399427, 51176643, 844995, 17622003, 1401139, 844787, 18178355,
    844897, 844855, 17622071, 17622113]⟩,
  ⟨650910883643392,
    0xf000e000d000c000b000a0442035500420035008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025007800960696078700000000,
    24485987,
    [41265254, 7710631, 7710822, 41265063, 41265143, 41265203, 7710771, 7710711, 57312385,
    52494855, 53118081, 60883463, 52494902, 52724898, 56919202, 60883510, 59156354, 25601924,
    25601922, 59156356, 60884877, 35719054, 44107662, 52496269, 41265035, 7710604, 7710603,
    41265036, 41265041, 7710610, 41265042, 7710609]⟩,
  ⟨2304576371818496,
    0xf000e000d000c000b000a0026007300460075008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025025607430258094300000000,
    29491258,
    [41960645, 34006214, 58737861, 50783430, 50767053, 17212622, 50767054, 17212621, 42353861,
    33973446, 59131077, 50750662, 50734285, 17179854, 50734286, 17179853, 63095051, 59818977,
    54706443, 64013281, 50734139, 52011392, 54108544, 17179707, 25167027, 41944244, 58721459,
    8389812, 25167051, 41960652, 58737868, 58721483]⟩,
  ⟨1231453023109120,
    0xf000e000d000c000b000a0082003900840059008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025006300270083002900000000,
    27459666,
    [18081333, 56673847, 1304117, 39896631, 1254461, 1876355, 3973507, 9643069, 17688117,
    57067063, 910901, 40289847, 861245, 1778051, 3875203, 9249853, 17294901, 57460279, 517685,
    40683063, 468029, 1679747, 3776899, 8856637, 58098747, 52691329, 53904443, 61079937, 23119385,
    23102989, 56657421, 6342169]⟩,
  ⟨2234207627640832,
    0xf000e000d000c000b000a0828093900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270383029200000000,
    12779597,
    [32695979, 1402509, 15918763, 18179725, 32695910, 1402443, 18179659, 15918694, 18179617,
    23119395, 1402401, 6342179, 18179623, 1402409, 18179625, 1402407, 23103020, 39880236,
    56657452, 6325804, 23119404, 39896620, 56673836, 6342188, 29622619, 26640778, 21234011,
    30835082, 23119368, 23119378, 6342162, 6342152]⟩,
  ⟨3025855999639552,
    0xf000e000d000c000b000a0829083900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270283029300000000,
    8585294,
    [20276878, 1402510, 3499662, 18179726, 20276812, 1402444, 18179660, 3499596, 18179618,
    21022244, 1402402, 4245028, 18179624, 1402410, 18179626, 1402408, 21005869, 37783085,
    54560301, 4228653, 21022253, 37799469, 54576685, 4245037, 24544308, 17039708, 20350004,
    25428316, 4245011, 4245001, 21022217, 21022227]⟩,
  ⟨5400801115635712,
    0xf000e000d000c000b000a0826073900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270583029400000000,
    29458512,
    [59549358, 23119513, 25994926, 6342297, 27919980, 2754126, 11142734, 19531372, 17786415,
    39880240, 1009199, 6325808, 27526643, 2360269, 10748877, 19138035, 41165154, 7611449, 7610722,
    41165881, 23119371, 39880216, 6325784, 6342155, 34940101, 1384948, 1385669, 34939380,
    39880246, 6325815, 39880247, 6325814]⟩,
  ⟨1864771720708096,
    0xf000e000d000c000b000a8482395900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270873026900000000,
    9773131,
    [17787031, 1009319, 1009815, 17786535, 23431329, 2754722, 11143330, 19237025, 17033135,
    255594, 255919, 17032810, 16369629, 10078177, 12175329, 14272477, 23103006, 39880222,
    56657438, 6325790, 23119390, 39896606, 56673822, 6342174, 24544544, 19137186, 20350240,
    27525794, 23119388, 6342173, 23119389, 6342172]⟩,
  ⟨457396837154816,
    0xf000e000d000c000b000a0644055700420035006400570008000900000000,
    0xf000e000d000c000b000a0002000304940585008500490649085700000000,
    13467687,
    [17818088, 27279851, 1040872, 10502635, 17818160, 1040947, 17818163, 1040944, 17817793,
    1040649, 1040577, 17817865, 17817978, 17818037, 1040821, 1040762, 5096387, 1041242, 21873603,
    17818458, 1041161, 1041053, 17818269, 17818377, 21856822, 38634038, 55411254, 5079606,
    21873206, 38650422, 55427638, 5095990]⟩,
  ⟨2427721674129408,
    0xf000e000d000c000b000a0692038700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270852034900000000,
    15114328,
    [61425821, 36259658, 44648605, 53036874, 61474757, 36309022, 44697630, 53086149, 65718143,
    56821455, 61523839, 23267023, 65275351, 40108958, 48497566, 56886743, 34875128, 1320728,
    1320696, 34875160, 23267002, 35071511, 39265815, 56821434, 65290737, 51823455, 56902129,
    56017759, 65390132, 23266961, 56821393, 61195828]⟩,
  ⟨4415638697148416,
    0xf000e000d000c000b000a0628093700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270385049200000000,
    2228313,
    [37963574, 829258, 54740790, 34383690, 61474539, 36308745, 44697353, 53085931, 51177167,
    54724305, 34399951, 21169873, 63178228, 38011854, 46400462, 54789620, 34874467, 1319326,
    1320035, 34873758, 21169851, 2442776, 6637080, 54724283, 66232819, 32678853, 32678387,
    66233285, 63292982, 21169837, 54724269, 59098678]⟩,
  ⟨70368744177664,
    0xf000e000d000c000b000a2884599300840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270378096200000000,
    7675990,
    [17622855, 845976, 845639, 17623192, 21235876, 25528483, 29722787, 29624484, 31713309,
    14935781, 14936093, 31712997, 24758349, 18466896, 20564048, 22661197, 21169866, 37947082,
    54724298, 4392650, 21186250, 37963466, 54740682, 4409034, 29623072, 26641245, 21234464,
    30835549, 21186170, 4408976, 21186192, 4408954]⟩,
  ⟨686095255732224,
    0xf000e000d000c000b000a0286079300420035008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025094607580058009400000000,
    3113003,
    [66052636, 49275418, 49275420, 66052634, 63603263, 63373885, 54985277, 59408959, 66052592,
    49275374, 49275376, 66052590, 54985275, 59408953, 63603257, 63373883, 66036633, 15705041,
    32482201, 49259473, 58426016, 52134675, 54231827, 56328864, 49258825, 32481483, 15704393,
    66035915, 32481720, 49275261, 66052477, 66036152]⟩,
  ⟨4626744929681408,
    0xf000e000d000c000b000a0486079500420035008600790008000900000000,
    0xf000e000d000c000b000a0002000300430025005800940694058700000000,
    3113024,
    [66331826, 32777393, 32777394, 66331825, 56919224, 60884151, 52495543, 52724920, 66348171,
    49570605, 49570955, 66347821, 58294845, 52724916, 56919220, 56197693, 66332106, 16000510,
    32777674, 49554942, 50005248, 43713884, 45811036, 47908096, 49554447, 3162417, 16000015,
    11551025, 32777309, 49570867, 66348083, 66331741]⟩,
  ⟨2269391999729664,
    0xf000e000d000c000b000a0662037700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270855044900000000,
    27361371,
    [34875539, 44140741, 1321107, 10586309, 34875328, 34875397, 1320965, 1320896, 60933970,
    44140371, 44156754, 10585939, 60983134, 35817311, 44205919, 52594526, 57705662, 52593096,
    53511358, 60981704, 52594372, 52758059, 56952363, 60982980, 34875230, 1320799, 1320798,
    34875231, 44140388, 10585957, 44140389, 10585956]⟩,
  ⟨862017116176384,
    0xf000e000d000c000b000a0626073700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270585049400000000,
    29458524,
    [41166996, 1321108, 7612564, 34875540, 41166785, 1320897, 34875329, 7612353, 63031124,
    46237525, 46253908, 12683093, 63080288, 37914465, 46303073, 54691680, 63078857, 52593097,
    54690249, 60981705, 63243820, 52758060, 56952364, 59049516, 41166688, 7612257, 7612256,
    41166689, 46237542, 12683111, 46237543, 12683110]⟩,
  ⟨2603643534573568,
    0xf000e000d000c000b000a0627063700840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270485049500000000,
    25264221,
    [36972693, 1321109, 3418261, 34875541, 36972482, 1320898, 34875330, 3418050, 58836822,
    42043223, 42059606, 8488791, 58885986, 33720163, 42108771, 50497378, 57705661, 50495946,
    53511357, 58884554, 50497221, 50660909, 54855213, 58885829, 34875234, 1320803, 1320802,
    34875235, 42043240, 8488809, 42043241, 8488808]⟩,
  ⟨3641582511194112,
    0xf000e000d000c000b000a8462375900840059000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006300270875046900000000,
    26484830,
    [51325095, 51341481, 17770663, 34564265, 56953003, 43534509, 45631661, 52758699, 50964402,
    50980788, 17409970, 34203572, 49907684, 43616230, 45713382, 47810532, 57705766, 52593321,
    53511462, 60981929, 60188408, 35022428, 43411036, 51799800, 60966362, 35799962, 44189146,
    52577178, 60172092, 35006112, 43394720, 51783484]⟩,
  ⟨2955487255461888,
    0xf000e000d000c000b000a0842035908480959000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005036302720872036900000000,
    2687023,
    [32302185, 19481704, 15524969, 2704488, 32302191, 15524974, 32302190, 15524975, 32302480,
    15525358, 15525264, 32302574, 32302306, 32302386, 15525170, 15525090, 19465330, 36242546,
    53019762, 2688114, 19481714, 36258930, 53036146, 2704498, 32302064, 2752735, 15524848,
    11141343, 19481631, 15524895, 32302111, 2704415]⟩,
  ⟨1565704557953024,
    0xf000e000d000c000b000a0849085908420359000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005028302930693028700000000,
    2687024,
    [28501099, 19481706, 11723883, 2704490, 28501105, 11723888, 28501104, 11723889, 28501393,
    11724269, 11724177, 28501485, 28501219, 28501299, 11724083, 11724003, 19465331, 36242547,
    53019763, 2688115, 19481715, 36258931, 53036147, 2704499, 28500975, 2752736, 11723759,
    11141344, 2704450, 2704416, 19481632, 19481666]⟩,
  ⟨1512927999819776,
    0xf000e000d000c000b000a8826739900040005000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005000600075833229400000000,
    2326666,
    [13847161, 3590797, 5458553, 7785101, 6670776, 10766911, 2378303, 2476472, 27478213, 2312389,
    10700997, 19089605, 27527365, 2361541, 10750149, 19138757, 15780029, 9488574, 11585725,
    13682878, 27543748, 2377923, 10766531, 19155140, 7783908, 2376641, 3589604, 10765249, 2377545,
    2475692, 6669996, 10766153]⟩,
  ⟨334251534843904,
    0xf000e000d000c000b000a8492385908490859000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005026302730087006900000000,
    11313257,
    [25773996, 608173, 8996780, 17385389, 25823162, 657339, 9045947, 17434554, 28109238, 1010045,
    11332022, 17787261, 7047433, 17533142, 21727446, 2853129, 59361218, 34195394, 42584002,
    50972610, 59393986, 34228162, 42616770, 51005378, 32965902, 17433185, 28771598, 25821793,
    17434343, 17532492, 21726796, 25822951]⟩,
  ⟨1284229581242368,
    0xf000e000d000c000b000a8425435908420359000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005006900876387692700000000,
    9773156,
    [17787240, 32614833, 1010024, 28420529, 23382225, 17787134, 1009918, 19187921, 23774471,
    18956882, 19580167, 27345490, 18957204, 19187137, 23381441, 27345812, 34989989, 60155813,
    51767205, 43378597, 60188581, 35022757, 43411365, 51799973, 27314073, 2148250, 10536857,
    18925466, 7956383, 1664928, 3762080, 5859231]⟩,
  ⟨562949953421312,
    0xf000e000d000c000b000a8422335908420359000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005696327870087006900000000,
    9773158,
    [29835860, 25478406, 21447252, 29672710, 30066146, 29836227, 21447619, 25871842, 17787311,
    1010026, 1010095, 17787242, 1009920, 25872595, 30066899, 17787136, 34989991, 60155815,
    51767207, 43378599, 60188583, 35022759, 43411367, 51799975, 29804445, 4638622, 13027229,
    21415838, 26617763, 1451940, 9840548, 18229155]⟩,
  ⟨4697113673859072,
    0xf000e000d000c000b000a8462375908460759000600070008000900000000,
    0xf000e000d000c000b000a0002000300040005056302740087006900000000,
    32383083,
    [52291508, 15837109, 54388660, 11642805, 51799550, 52290513, 54387665, 60188158, 65939897,
    993677, 32385465, 34548109, 7063827, 59443416, 63637720, 2869523, 63472231, 59835667,
    55083623, 64029971, 41608782, 35317483, 37414635, 39511630, 63456624, 38290138, 46679408,
    55067354, 7956233, 1664620, 3761772, 5859081]⟩]

end Cert

end

/-! ### Verification of the certificates -/

section

namespace Cert

open FreeGroup Nielsen

private lemma pt4 : PTab d4.m d4.N d4.pc d4.inv d4.mt d4.can :=
  ptab_of (cd := gt 32 cdT4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma cells4_0 : allL (ckP d4) ((d4.prs.drop 0).take 60) = true := by
  decide +kernel

private lemma cells4_1 : allL (ckP d4) ((d4.prs.drop 60).take 45) = true := by
  decide +kernel

private lemma cells4_2 : allL (ckP d4) ((d4.prs.drop 105).take 35) = true := by
  decide +kernel

private lemma cells4_3 : allL (ckP d4) ((d4.prs.drop 140).take 31) = true := by
  decide +kernel

private lemma tab4 : Tables d4 where
  hm := by decide +kernel
  pt := pt4
  sm := by decide +kernel
  lm := by decide +kernel
  va := by decide +kernel
  kc := by decide +kernel
  kcl := by decide +kernel
  cl i hi := by
    have h : allN (fun i => Nat.ble (Nat.succ (cCls (d4.cell i))) d4.NC) d4.NL = true := by
      decide +kernel
    exact Nat.le_of_ble_eq_true (allN_spec h i hi)
  rg := by decide +kernel
  tr := by decide +kernel
  ks := by decide +kernel
  cells p hp := by
    have e : d4.prs = (d4.prs.drop 0).take 60 ++
        (d4.prs.drop 60).take 45 ++
        (d4.prs.drop 105).take 35 ++
        (d4.prs.drop 140).take 31 := by
      decide +kernel
    rw [e] at hp
    simp only [List.mem_append, or_assoc] at hp
    rcases hp with hp | hp | hp | hp
    · exact allL_spec cells4_0 p hp
    · exact allL_spec cells4_1 p hp
    · exact allL_spec cells4_2 p hp
    · exact allL_spec cells4_3 p hp

private lemma links4 : Links d4 lk4 where
  mem := by decide +kernel
  bit := by decide +kernel
  rad := by decide +kernel
  le := by decide +kernel
  all := by decide +kernel

private lemma harm4 : Harm d4 ts4 gs4 where
  m4 := by decide +kernel
  tq := by decide +kernel
  tA := by decide +kernel
  tl := by decide +kernel
  gA := by decide +kernel
  gl := by decide +kernel
  len := by decide +kernel
  tgl := by decide +kernel

private lemma blk4_0 : BlkB d4 bl4_0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_1 : BlkB d4 bl4_1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_2 : BlkB d4 bl4_2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_3 : BlkB d4 bl4_3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_4 : BlkB d4 bl4_4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_5 : BlkB d4 bl4_5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_6 : BlkB d4 bl4_6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_7 : BlkB d4 bl4_7 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_8 : BlkB d4 bl4_8 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_9 : BlkB d4 bl4_9 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_10 : BlkB d4 bl4_10 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_11 : BlkB d4 bl4_11 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_12 : BlkB d4 bl4_12 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_13 : BlkB d4 bl4_13 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_14 : BlkB d4 bl4_14 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk4_15 : BlkB d4 bl4_15 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blks4 : ∀ b ∈ d4.bl, BlkB d4 b := by
  intro b hb
  have hb' : b ∈ [bl4_0, bl4_1, bl4_2, bl4_3, bl4_4, bl4_5, bl4_6, bl4_7, bl4_8, bl4_9, bl4_10,
    bl4_11, bl4_12, bl4_13, bl4_14, bl4_15] := hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact blk4_0
  · exact blk4_1
  · exact blk4_2
  · exact blk4_3
  · exact blk4_4
  · exact blk4_5
  · exact blk4_6
  · exact blk4_7
  · exact blk4_8
  · exact blk4_9
  · exact blk4_10
  · exact blk4_11
  · exact blk4_12
  · exact blk4_13
  · exact blk4_14
  · exact blk4_15

private lemma run4 : run d4 1 d4.prs (enc d4.βg (hP d4 ts4.length gs4))
    (enc d4.βg (hN d4 ts4.length gs4)) = true := by
  decide +kernel

private lemma pt5 : PTab d5.m d5.N d5.pc d5.inv d5.mt d5.can :=
  ptab_of (cd := gt 32 cdT5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma cells5_0 : allL (ckP d5) ((d5.prs.drop 0).take 30) = true := by
  decide +kernel

private lemma cells5_1 : allL (ckP d5) ((d5.prs.drop 30).take 15) = true := by
  decide +kernel

private lemma cells5_2 : allL (ckP d5) ((d5.prs.drop 45).take 10) = true := by
  decide +kernel

private lemma tab5 : Tables d5 where
  hm := by decide +kernel
  pt := pt5
  sm := by decide +kernel
  lm := by decide +kernel
  va := by decide +kernel
  kc := by decide +kernel
  kcl := by decide +kernel
  cl i hi := by
    have h : allN (fun i => Nat.ble (Nat.succ (cCls (d5.cell i))) d5.NC) d5.NL = true := by
      decide +kernel
    exact Nat.le_of_ble_eq_true (allN_spec h i hi)
  rg := by decide +kernel
  tr := by decide +kernel
  ks := by decide +kernel
  cells p hp := by
    have e : d5.prs = (d5.prs.drop 0).take 30 ++
        (d5.prs.drop 30).take 15 ++
        (d5.prs.drop 45).take 10 := by
      decide +kernel
    rw [e] at hp
    simp only [List.mem_append, or_assoc] at hp
    rcases hp with hp | hp | hp
    · exact allL_spec cells5_0 p hp
    · exact allL_spec cells5_1 p hp
    · exact allL_spec cells5_2 p hp

private lemma links5 : Links d5 lk5 where
  mem := by decide +kernel
  bit := by decide +kernel
  rad := by decide +kernel
  le := by decide +kernel
  all := by decide +kernel

private lemma harm5 : Harm d5 ts5 gs5 where
  m4 := by decide +kernel
  tq := by decide +kernel
  tA := by decide +kernel
  tl := by decide +kernel
  gA := by decide +kernel
  gl := by decide +kernel
  len := by decide +kernel
  tgl := by decide +kernel

private lemma blk5_0 : BlkB d5 bl5_0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_1 : BlkB d5 bl5_1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_2 : BlkB d5 bl5_2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_3 : BlkB d5 bl5_3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_4 : BlkB d5 bl5_4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_5 : BlkB d5 bl5_5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_6 : BlkB d5 bl5_6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_7 : BlkB d5 bl5_7 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_8 : BlkB d5 bl5_8 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_9 : BlkB d5 bl5_9 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_10 : BlkB d5 bl5_10 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_11 : BlkB d5 bl5_11 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_12 : BlkB d5 bl5_12 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_13 : BlkB d5 bl5_13 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_14 : BlkB d5 bl5_14 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_15 : BlkB d5 bl5_15 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_16 : BlkB d5 bl5_16 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_17 : BlkB d5 bl5_17 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blk5_18 : BlkB d5 bl5_18 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private lemma blks5 : ∀ b ∈ d5.bl, BlkB d5 b := by
  intro b hb
  have hb' : b ∈ [bl5_0, bl5_1, bl5_2, bl5_3, bl5_4, bl5_5, bl5_6, bl5_7, bl5_8, bl5_9, bl5_10,
    bl5_11, bl5_12, bl5_13, bl5_14, bl5_15, bl5_16, bl5_17, bl5_18] := hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  · exact blk5_0
  · exact blk5_1
  · exact blk5_2
  · exact blk5_3
  · exact blk5_4
  · exact blk5_5
  · exact blk5_6
  · exact blk5_7
  · exact blk5_8
  · exact blk5_9
  · exact blk5_10
  · exact blk5_11
  · exact blk5_12
  · exact blk5_13
  · exact blk5_14
  · exact blk5_15
  · exact blk5_16
  · exact blk5_17
  · exact blk5_18

private lemma run5 : run d5 0 d5.prs (enc d5.βg (hP d5 ts5.length gs5))
    (enc d5.βg (hN d5 ts5.length gs5)) = true := by
  decide +kernel

open scoped InnerProductSpace in
private theorem certGap (n : ℕ) (hn : 4 ≤ n) : CertGap n := by
  refine ⟨((1 : ℕ) : ℝ) ^ 2, 12 * (gs4.map fun g => (g.M : ℝ)).sum, by norm_num, ?_⟩
  intro E _ _ c hW
  have b4 : ∀ b ∈ d4.bl, BlkOK (tab4.P hn) b := fun b hb => tab4.blkOK hn (blks4 b hb)
  have y4 := tab4.bound c links4 hW hn
  have p4 := tab4.part_ineq c hW hn 1 b4 y4 (harm4.balP tab4) harm4.balN run4
  rw [harm4.val_eq c tab4 hW hn] at p4
  have q4 : ts4.map TD.q = tc4 := by decide +kernel
  have q5 : ts5.map TD.q = tc5 := by decide +kernel
  -- all transvections of the list have the length of the class `ks`
  have t4 : ∀ q ∈ tc4, ‖c.b (tvn n q)‖ ^ 2 = Yc c d4 d4.ks := by
    intro q hq
    rw [← q4] at hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact harm4.norm_tvn c tab4 hW hn ht
  have hs : ((0, 1, true, true) : ℕ × ℕ × Bool × Bool) ∈ tc4 := by decide
  have hs4 := t4 _ hs
  rw [← hs4] at p4
  refine ⟨?_, fun q hq => (t4 q hq).trans hs4.symm⟩
  refine gap_of_cert c hW hn (gs5 := gs5) q4 q5 (by decide +kernel) (by norm_num)
    (fun g hg => (harm4.gaut_spec hn hg).2) p4 (fun q hq => (t4 q hq).trans hs4.symm)
    (fun g hg => ?_) (fun h5 => ?_)
  · rw [harm4.norm_gaut c tab4 hW hn hg, hs4]
    exact y4 _ (harm4.gl g hg).2
  · have b5 : ∀ b ∈ d5.bl, BlkOK (tab5.P h5) b := fun b hb => tab5.blkOK h5 (blks5 b hb)
    have y5 := tab5.bound c links5 hW h5
    have p5 := tab5.part_ineq c hW h5 0 b5 y5 (harm5.balP tab5) harm5.balN run5
    rw [harm5.val_eq c tab5 hW h5] at p5
    simpa using p5

end Cert

end

/--
Resolved true: `Out(F_n)` has Kazhdan's property (T) for every `n ≥ 5`. Kaluba-Kielak-Nowak, Theorem
5.9: 'For every n ⩾ 6, the groups SAut(F_n), Aut(F_n) and Out(F_n) have Kazhdan's property (T)',
with property (T) defined by their equation (2) (the predicate `PropertyT`); Kaluba-Nowak-Ozawa,
Corollary 2: 'The groups Aut(F₅) and Out(F₅) have property (T)'. Property (T) implies property (τ).
Source: The geometry of the outer automorphism group of a free group, AIM workshop problem list (ed.
J. Mangahas), Problem 3.1, https://aimath.org/WWN/outerauto/outerauto.pdf; resolution: M. Kaluba,
D. Kielak and P. W. Nowak, On property (T) for Aut(F_n) and SL_n(Z), Ann. of Math. 193 (2021), no.
2, 539-562, arXiv:1812.03456, Theorem 5.9 and equation (2) (n ≥ 6); M. Kaluba, P. W. Nowak and N.
Ozawa, Aut(F_5) has property (T), Math. Ann. 375 (2019), 1169-1191, arXiv:1712.07167, Corollary 2
(n = 5), https://doi.org/10.4007/annals.2021.193.2.3.
-/
public theorem outFreeGroupHasPropertyT_holds : outFreeGroupHasPropertyT :=
  fun n hn => Cert.propertyT_of_cert (by omega) (Cert.certGap n (by omega)) (QuotientGroup.mk' _)
    (QuotientGroup.mk'_surjective _)

end MathlibExt.GroupTheory.OutFreeGroupPropertyTAIMGeometricGroupTheoryProblem152Wanted
